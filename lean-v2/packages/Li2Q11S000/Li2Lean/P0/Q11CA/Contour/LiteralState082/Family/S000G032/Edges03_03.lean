/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G032.Coordinates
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
def q11EdgeS000G032082P03U : Rat := ((33968317384509459 : Rat) / 19085342830205000)
def q11EdgeS000G032082P03LogArgument : Rat := ((1155032512039460526632592560472681 : Rat) / 364250310946457399460342025000000)
def q11EdgeS000G032082P03AtanArgument : Rat := ((11322772461503153 : Rat) / 363000781250000)
theorem q11EdgeS000G032082P03U_exact : q11EdgeS000G032082X - pinnedEdge 3 = q11EdgeS000G032082P03U := by
  have hBridge1 : q11EdgeS000G032082X = N3.frac (5737082081673448) (2385667853775625) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (2385667853775625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19085342830205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((5737082081673448 : Int) * 32 - (20 : Int) * 2385667853775625) * (19085342830205000 : Int) = (33968317384509459 : Int) * 2385667853775625 * 32 := rfl
  have hBridge7 : (q11EdgeS000G032082X - pinnedEdge 3) = N3.frac (33968317384509459) (19085342830205000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G032082P03U = N3.frac (33968317384509459) (19085342830205000) := rfl
  have hInt9 : (19085342830205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19085342830205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (33968317384509459 : Int) * 19085342830205000 = (33968317384509459 : Int) * 19085342830205000 := rfl
  have hBridge12 : (q11EdgeS000G032082X - pinnedEdge 3) = q11EdgeS000G032082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G032082P03LogArgument_exact : q11EdgeS000G032082P03U ^ 2 + q11EdgeS000G032082Y ^ 2 = q11EdgeS000G032082P03LogArgument := by
  have hBridge1 : q11EdgeS000G032082P03U = N3.frac (33968317384509459) (19085342830205000) := rfl
  have hInt2 : (19085342830205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (19085342830205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (364250310946457399460342025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (33968317384509459 : Int) * (33968317384509459 : Int) * (364250310946457399460342025000000 : Int) = (1153846585934767533468530060472681 : Int) * 19085342830205000 * 19085342830205000 := rfl
  have hBridge6 : (q11EdgeS000G032082P03U * q11EdgeS000G032082P03U) = N3.frac (1153846585934767533468530060472681) (364250310946457399460342025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P03U ^ 2) = (q11EdgeS000G032082P03U * q11EdgeS000G032082P03U) := pow_two q11EdgeS000G032082P03U
  have hBridge8 : (q11EdgeS000G032082P03U ^ 2) = N3.frac (1153846585934767533468530060472681) (364250310946457399460342025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082Y = N3.frac (217800468750) (3817068566041) := rfl
  have hInt10 : (3817068566041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3817068566041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14570012437858295978413681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (217800468750 : Int) * (217800468750 : Int) * (14570012437858295978413681 : Int) = (47437044187719726562500 : Int) * 3817068566041 * 3817068566041 := rfl
  have hBridge14 : (q11EdgeS000G032082Y * q11EdgeS000G032082Y) = N3.frac (47437044187719726562500) (14570012437858295978413681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G032082Y ^ 2) = (q11EdgeS000G032082Y * q11EdgeS000G032082Y) := pow_two q11EdgeS000G032082Y
  have hBridge16 : (q11EdgeS000G032082Y ^ 2) = N3.frac (47437044187719726562500) (14570012437858295978413681) := hBridge15.trans hBridge14
  have hInt17 : (364250310946457399460342025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14570012437858295978413681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (364250310946457399460342025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1153846585934767533468530060472681 : Int) * 14570012437858295978413681 + (47437044187719726562500 : Int) * 364250310946457399460342025000000) * (364250310946457399460342025000000 : Int) = (1155032512039460526632592560472681 : Int) * 364250310946457399460342025000000 * 14570012437858295978413681 := rfl
  have hBridge21 : ((q11EdgeS000G032082P03U ^ 2) + (q11EdgeS000G032082Y ^ 2)) = N3.frac (1155032512039460526632592560472681) (364250310946457399460342025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G032082P03LogArgument = N3.frac (1155032512039460526632592560472681) (364250310946457399460342025000000) := rfl
  have hInt23 : (364250310946457399460342025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (364250310946457399460342025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1155032512039460526632592560472681 : Int) * 364250310946457399460342025000000 = (1155032512039460526632592560472681 : Int) * 364250310946457399460342025000000 := rfl
  have hBridge26 : ((q11EdgeS000G032082P03U ^ 2) + (q11EdgeS000G032082Y ^ 2)) = q11EdgeS000G032082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G032082P03AtanArgument_exact : q11EdgeS000G032082P03U / q11EdgeS000G032082Y = q11EdgeS000G032082P03AtanArgument := by
  have hBridge1 : q11EdgeS000G032082P03U = N3.frac (33968317384509459) (19085342830205000) := rfl
  have hBridge2 : q11EdgeS000G032082Y = N3.frac (217800468750) (3817068566041) := rfl
  have hInt3 : (19085342830205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3817068566041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (363000781250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (217800468750 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (33968317384509459 : Int) * 3817068566041 * (363000781250000 : Int) = (11322772461503153 : Int) * 19085342830205000 * (217800468750 : Int) := rfl
  have hBridge8 : (q11EdgeS000G032082P03U / q11EdgeS000G032082Y) = N3.frac (11322772461503153) (363000781250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G032082P03AtanArgument = N3.frac (11322772461503153) (363000781250000) := rfl
  have hInt10 : (363000781250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (363000781250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (11322772461503153 : Int) * 363000781250000 = (11322772461503153 : Int) * 363000781250000 := rfl
  have hBridge13 : (q11EdgeS000G032082P03U / q11EdgeS000G032082Y) = q11EdgeS000G032082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G032082P03LogK : Int := 2
def q11EdgeS000G032082P03LogDown : Rat := ((217908475175 : Rat) / 274877906944)
def q11EdgeS000G032082P03LogUp : Rat := ((871633900701 : Rat) / 1099511627776)
def q11EdgeS000G032082P03LogY : Rat := ((-56969431769 : Rat) / 492786382119)
theorem q11EdgeS000G032082P03LogK_exact : logRed q11EdgeS000G032082P03LogArgument = q11EdgeS000G032082P03LogK := by
  have hBridge1 : q11EdgeS000G032082P03LogArgument = N3.frac (1155032512039460526632592560472681) (364250310946457399460342025000000) := rfl
  have hInt2 : (364250310946457399460342025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (56762830811426465085415860037721 : Int) * 1155032512039460526632592560472681 + (-179994122427064044056402735358170 : Int) * 364250310946457399460342025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G032082P03LogArgument.num = (1155032512039460526632592560472681 : Int) ∧ q11EdgeS000G032082P03LogArgument.den = (364250310946457399460342025000000 : Nat) := N3.canonical hInt2 (56762830811426465085415860037721) (-179994122427064044056402735358170) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 109 ≤ 1155032512039460526632592560472681 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1155032512039460526632592560472681 : Nat) < 2 ^ (109 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1155032512039460526632592560472681 = 109 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 108 ≤ 364250310946457399460342025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (364250310946457399460342025000000 : Nat) < 2 ^ (108 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 364250310946457399460342025000000 = 108 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (364250310946457399460342025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (728500621892914798920684050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1155032512039460526632592560472681 : Int) * 1 * (728500621892914798920684050000000 : Int) = (1155032512039460526632592560472681 : Int) * 364250310946457399460342025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G032082P03LogArgument / pow2z (1 : Int)) = N3.frac (1155032512039460526632592560472681) (728500621892914798920684050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (728500621892914798920684050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 728500621892914798920684049999999 rfl
  have hInt41 : (4 : Int) * 728500621892914798920684050000000 < (1155032512039460526632592560472681 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 551095048546722384215041481418042 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G032082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (109 : Int) - 108 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G032082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G032082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1155032512039460526632592560472681 : Int) - (Nat.log2 364250310946457399460342025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G032082P03LogArgument (1) he hBridge42
theorem q11EdgeS000G032082P03LogDown_exact : rdn (q11EdgeS000G032082P03LogArgument / pow2z q11EdgeS000G032082P03LogK) = q11EdgeS000G032082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G032082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G032082P03LogK]
  have hBridge8 : pow2z q11EdgeS000G032082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082P03LogArgument = N3.frac (1155032512039460526632592560472681) (364250310946457399460342025000000) := rfl
  have hInt10 : (364250310946457399460342025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1457001243785829597841368100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1155032512039460526632592560472681 : Int) * 1 * (1457001243785829597841368100000000 : Int) = (1155032512039460526632592560472681 : Int) * 364250310946457399460342025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G032082P03LogArgument / pow2z q11EdgeS000G032082P03LogK) = N3.frac (1155032512039460526632592560472681) (1457001243785829597841368100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1457001243785829597841368100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (871633900700 : Int) * 1457001243785829597841368100000000 ≤ (1155032512039460526632592560472681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 915273430716069232757532288787456 rfl
  have hInt18 : (1155032512039460526632592560472681 : Int) * 1099511627776 < ((871633900700 : Int)+1) * 1457001243785829597841368100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 541727813069760365083835811212543 rfl
  have hBridge19 : (rdn (q11EdgeS000G032082P03LogArgument / pow2z q11EdgeS000G032082P03LogK)) = N3.frac (871633900700) 1099511627776 := root129_rdn_cert (871633900700 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G032082P03LogDown = N3.frac (217908475175) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (871633900700 : Int) * 274877906944 = (217908475175 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G032082P03LogArgument / pow2z q11EdgeS000G032082P03LogK)) = q11EdgeS000G032082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G032082P03LogUp_exact : rup (q11EdgeS000G032082P03LogArgument / pow2z q11EdgeS000G032082P03LogK) = q11EdgeS000G032082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G032082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G032082P03LogK]
  have hBridge8 : pow2z q11EdgeS000G032082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082P03LogArgument = N3.frac (1155032512039460526632592560472681) (364250310946457399460342025000000) := rfl
  have hInt10 : (364250310946457399460342025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1457001243785829597841368100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1155032512039460526632592560472681 : Int) * 1 * (1457001243785829597841368100000000 : Int) = (1155032512039460526632592560472681 : Int) * 364250310946457399460342025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G032082P03LogArgument / pow2z q11EdgeS000G032082P03LogK) = N3.frac (1155032512039460526632592560472681) (1457001243785829597841368100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1457001243785829597841368100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((871633900701 : Int)-1) * 1457001243785829597841368100000000 < (1155032512039460526632592560472681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 915273430716069232757532288787455 rfl
  have hInt18 : (1155032512039460526632592560472681 : Int) * 1099511627776 ≤ (871633900701 : Int) * 1457001243785829597841368100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 541727813069760365083835811212544 rfl
  have hBridge19 : (rup (q11EdgeS000G032082P03LogArgument / pow2z q11EdgeS000G032082P03LogK)) = N3.frac (871633900701) 1099511627776 := root129_rup_cert (871633900701 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G032082P03LogUp = N3.frac (871633900701) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (871633900701 : Int) * 1099511627776 = (871633900701 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G032082P03LogArgument / pow2z q11EdgeS000G032082P03LogK)) = q11EdgeS000G032082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G032082P03LogY_exact : logCoordinate q11EdgeS000G032082P03LogDown = q11EdgeS000G032082P03LogY := by
  have hBridge1 : q11EdgeS000G032082P03LogDown = N3.frac (217908475175) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((217908475175 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-56969431769 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS000G032082P03LogDown - (1 : Rat)) = N3.frac (-56969431769) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((217908475175 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (492786382119 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS000G032082P03LogDown + (1 : Rat)) = N3.frac (492786382119) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (492786382119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (492786382119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-56969431769 : Int) * 274877906944 * (492786382119 : Int) = (-56969431769 : Int) * 274877906944 * (492786382119 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G032082P03LogDown - (1 : Rat)) / (q11EdgeS000G032082P03LogDown + (1 : Rat))) = N3.frac (-56969431769) (492786382119) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G032082P03LogDown = ((q11EdgeS000G032082P03LogDown - (1 : Rat)) / (q11EdgeS000G032082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G032082P03LogDown = N3.frac (-56969431769) (492786382119) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G032082P03LogY = N3.frac (-56969431769) (492786382119) := rfl
  have hInt23 : (492786382119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (492786382119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-56969431769 : Int) * 492786382119 = (-56969431769 : Int) * 492786382119 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G032082P03LogDown = q11EdgeS000G032082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G032082P03LogH0 : Rat := ((108861050610814155631727855649524482893481934998318093303043893783945077946958366979116611603640686912404589198982808004 : Rat) / 108374336875314441945464593651509261317354441423706270874559704151290797949097134229849247708717836783672403635137572795)
def q11EdgeS000G032082P03LogH1 : Rat := ((149964970775916425419183576272598428794208289296140460223207196324573755832940212043408731881369 : Rat) / 446281678115441648138555112093025260989563710428866692416091272037195264142442854276391803007595)
def q11EdgeS000G032082P03LogH2 : Rat := ((371100110484809887481508258860631591863762530720131347075535086546642464 : Rat) / 1837772132812939956946651089149713682682237728942205621551516772352954395)
def q11EdgeS000G032082P03LogH3 : Rat := ((218497382339420815220985952518734622160572634397 : Rat) / 1513576101266776012178441102844718449165156138639)
def q11EdgeS000G032082P03LogH4 : Rat := ((100016009178741060387260 : Rat) / 890407534140421304077257)
def q11EdgeS000G032082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G032082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G032082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G032082P03LogP1 : Rat := ((3245516156082746469361 : Rat) / 242838418401933082930161)
def q11EdgeS000G032082P03LogP2 : Rat := ((10533375119394126342333015970823710911748321 : Rat) / 58970497451952312162796406604339679837603485921)
def q11EdgeS000G032082P03LogP3 : Rat := ((34186239128073665577131855857783600295241153876265379818569692881 : Rat) / 14320302333607324339844034460906859865056397887861342505596234589763281)
def q11EdgeS000G032082P03LogP4 : Rat := ((110951991405871225377301469252329014603044693876699757837972966693505990266820846319041 : Rat) / 3477519569730714141339390483841755280438158782562597603242269652237885175135918345010845218241)
def q11EdgeS000G032082P03LogP5 : Rat := ((360096480657309100774956972807165459212089607151645495363610854518759541384596274387324151301210615737402801 : Rat) / 844475352275177469704918911570202036239125517587321591230335357023045178824133513479344787340658468444200547806266801)
def q11EdgeS000G032082P03LogP6 : Rat := ((1168698945721834898454668932098489608944477277362309265066182283300438389770621382852376441793012942666869596622475901294662080161 : Rat) / 205071058925919379210881265947080797506381753887654456570555913561834981330422542408043609466828376303218851172758693313147997988235615884961)
theorem q11EdgeS000G032082P03LogH6_exact : hsum (q11EdgeS000G032082P03LogY ^ 2) 6 0 = q11EdgeS000G032082P03LogH6 := by
  have hBridge1 : q11EdgeS000G032082P03LogY = N3.frac (-56969431769) (492786382119) := rfl
  have hInt2 : (492786382119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (492786382119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (242838418401933082930161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-56969431769 : Int) * (-56969431769 : Int) * (242838418401933082930161 : Int) = (3245516156082746469361 : Int) * 492786382119 * 492786382119 := rfl
  have hBridge6 : (q11EdgeS000G032082P03LogY * q11EdgeS000G032082P03LogY) = N3.frac (3245516156082746469361) (242838418401933082930161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P03LogY ^ 2) = (q11EdgeS000G032082P03LogY * q11EdgeS000G032082P03LogY) := pow_two q11EdgeS000G032082P03LogY
  have hBridge8 : (q11EdgeS000G032082P03LogY ^ 2) = N3.frac (3245516156082746469361) (242838418401933082930161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G032082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G032082P03LogH5_exact : hsum (q11EdgeS000G032082P03LogY ^ 2) 5 1 = q11EdgeS000G032082P03LogH5 := by
  have hBridge1 : q11EdgeS000G032082P03LogY = N3.frac (-56969431769) (492786382119) := rfl
  have hInt2 : (492786382119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (492786382119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (242838418401933082930161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-56969431769 : Int) * (-56969431769 : Int) * (242838418401933082930161 : Int) = (3245516156082746469361 : Int) * 492786382119 * 492786382119 := rfl
  have hBridge6 : (q11EdgeS000G032082P03LogY * q11EdgeS000G032082P03LogY) = N3.frac (3245516156082746469361) (242838418401933082930161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P03LogY ^ 2) = (q11EdgeS000G032082P03LogY * q11EdgeS000G032082P03LogY) := pow_two q11EdgeS000G032082P03LogY
  have hBridge8 : (q11EdgeS000G032082P03LogY ^ 2) = N3.frac (3245516156082746469361) (242838418401933082930161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G032082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (242838418401933082930161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3245516156082746469361 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 242838418401933082930161 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G032082P03LogY ^ 2) * q11EdgeS000G032082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G032082P03LogY ^ 2) * q11EdgeS000G032082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G032082P03LogY ^ 2) * q11EdgeS000G032082P03LogH6)) = q11EdgeS000G032082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G032082P03LogY ^ 2) 5 0 q11EdgeS000G032082P03LogH6 q11EdgeS000G032082P03LogH5 q11EdgeS000G032082P03LogH6_exact hBridge32
theorem q11EdgeS000G032082P03LogH4_exact : hsum (q11EdgeS000G032082P03LogY ^ 2) 4 2 = q11EdgeS000G032082P03LogH4 := by
  have hBridge1 : q11EdgeS000G032082P03LogY = N3.frac (-56969431769) (492786382119) := rfl
  have hInt2 : (492786382119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (492786382119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (242838418401933082930161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-56969431769 : Int) * (-56969431769 : Int) * (242838418401933082930161 : Int) = (3245516156082746469361 : Int) * 492786382119 * 492786382119 := rfl
  have hBridge6 : (q11EdgeS000G032082P03LogY * q11EdgeS000G032082P03LogY) = N3.frac (3245516156082746469361) (242838418401933082930161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P03LogY ^ 2) = (q11EdgeS000G032082P03LogY * q11EdgeS000G032082P03LogY) := pow_two q11EdgeS000G032082P03LogY
  have hBridge8 : (q11EdgeS000G032082P03LogY ^ 2) = N3.frac (3245516156082746469361) (242838418401933082930161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082P03LogH4 = N3.frac (100016009178741060387260) (890407534140421304077257) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G032082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (242838418401933082930161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2671222602421263912231771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3245516156082746469361 : Int) * (1 : Int) * (2671222602421263912231771 : Int) = (3245516156082746469361 : Int) * 242838418401933082930161 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G032082P03LogY ^ 2) * q11EdgeS000G032082P03LogH5) = N3.frac (3245516156082746469361) (2671222602421263912231771) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2671222602421263912231771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (890407534140421304077257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2671222602421263912231771 + (3245516156082746469361 : Int) * 9) * (890407534140421304077257 : Int) = (100016009178741060387260 : Int) * 9 * 2671222602421263912231771 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G032082P03LogY ^ 2) * q11EdgeS000G032082P03LogH5)) = N3.frac (100016009178741060387260) (890407534140421304077257) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (890407534140421304077257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (890407534140421304077257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (100016009178741060387260 : Int) * 890407534140421304077257 = (100016009178741060387260 : Int) * 890407534140421304077257 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G032082P03LogY ^ 2) * q11EdgeS000G032082P03LogH5)) = q11EdgeS000G032082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G032082P03LogY ^ 2) 4 1 q11EdgeS000G032082P03LogH5 q11EdgeS000G032082P03LogH4 q11EdgeS000G032082P03LogH5_exact hBridge32
theorem q11EdgeS000G032082P03LogH3_exact : hsum (q11EdgeS000G032082P03LogY ^ 2) 3 3 = q11EdgeS000G032082P03LogH3 := by
  have hBridge1 : q11EdgeS000G032082P03LogY = N3.frac (-56969431769) (492786382119) := rfl
  have hInt2 : (492786382119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (492786382119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (242838418401933082930161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-56969431769 : Int) * (-56969431769 : Int) * (242838418401933082930161 : Int) = (3245516156082746469361 : Int) * 492786382119 * 492786382119 := rfl
  have hBridge6 : (q11EdgeS000G032082P03LogY * q11EdgeS000G032082P03LogY) = N3.frac (3245516156082746469361) (242838418401933082930161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P03LogY ^ 2) = (q11EdgeS000G032082P03LogY * q11EdgeS000G032082P03LogY) := pow_two q11EdgeS000G032082P03LogY
  have hBridge8 : (q11EdgeS000G032082P03LogY ^ 2) = N3.frac (3245516156082746469361) (242838418401933082930161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082P03LogH3 = N3.frac (218497382339420815220985952518734622160572634397) (1513576101266776012178441102844718449165156138639) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G032082P03LogH4 = N3.frac (100016009178741060387260) (890407534140421304077257) := rfl
  have hInt19 : (242838418401933082930161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (890407534140421304077257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (216225157323825144596920157549245492737879448377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3245516156082746469361 : Int) * (100016009178741060387260 : Int) * (216225157323825144596920157549245492737879448377 : Int) = (324603573656524374866542138498447060384740860 : Int) * 242838418401933082930161 * 890407534140421304077257 := rfl
  have hBridge23 : ((q11EdgeS000G032082P03LogY ^ 2) * q11EdgeS000G032082P03LogH4) = N3.frac (324603573656524374866542138498447060384740860) (216225157323825144596920157549245492737879448377) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (216225157323825144596920157549245492737879448377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1513576101266776012178441102844718449165156138639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 216225157323825144596920157549245492737879448377 + (324603573656524374866542138498447060384740860 : Int) * 7) * (1513576101266776012178441102844718449165156138639 : Int) = (218497382339420815220985952518734622160572634397 : Int) * 7 * 216225157323825144596920157549245492737879448377 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G032082P03LogY ^ 2) * q11EdgeS000G032082P03LogH4)) = N3.frac (218497382339420815220985952518734622160572634397) (1513576101266776012178441102844718449165156138639) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1513576101266776012178441102844718449165156138639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1513576101266776012178441102844718449165156138639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (218497382339420815220985952518734622160572634397 : Int) * 1513576101266776012178441102844718449165156138639 = (218497382339420815220985952518734622160572634397 : Int) * 1513576101266776012178441102844718449165156138639 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G032082P03LogY ^ 2) * q11EdgeS000G032082P03LogH4)) = q11EdgeS000G032082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G032082P03LogY ^ 2) 3 2 q11EdgeS000G032082P03LogH4 q11EdgeS000G032082P03LogH3 q11EdgeS000G032082P03LogH4_exact hBridge32
theorem q11EdgeS000G032082P03LogH2_exact : hsum (q11EdgeS000G032082P03LogY ^ 2) 2 4 = q11EdgeS000G032082P03LogH2 := by
  have hBridge1 : q11EdgeS000G032082P03LogY = N3.frac (-56969431769) (492786382119) := rfl
  have hInt2 : (492786382119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (492786382119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (242838418401933082930161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-56969431769 : Int) * (-56969431769 : Int) * (242838418401933082930161 : Int) = (3245516156082746469361 : Int) * 492786382119 * 492786382119 := rfl
  have hBridge6 : (q11EdgeS000G032082P03LogY * q11EdgeS000G032082P03LogY) = N3.frac (3245516156082746469361) (242838418401933082930161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P03LogY ^ 2) = (q11EdgeS000G032082P03LogY * q11EdgeS000G032082P03LogY) := pow_two q11EdgeS000G032082P03LogY
  have hBridge8 : (q11EdgeS000G032082P03LogY ^ 2) = N3.frac (3245516156082746469361) (242838418401933082930161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082P03LogH2 = N3.frac (371100110484809887481508258860631591863762530720131347075535086546642464) (1837772132812939956946651089149713682682237728942205621551516772352954395) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G032082P03LogH3 = N3.frac (218497382339420815220985952518734622160572634397) (1513576101266776012178441102844718449165156138639) := rfl
  have hInt19 : (242838418401933082930161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1513576101266776012178441102844718449165156138639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (367554426562587991389330217829942736536447545788441124310303354470590879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3245516156082746469361 : Int) * (218497382339420815220985952518734622160572634397 : Int) * (367554426562587991389330217829942736536447545788441124310303354470590879 : Int) = (709136784444379218435608206137771065462996986338044553046346415210317 : Int) * 242838418401933082930161 * 1513576101266776012178441102844718449165156138639 := rfl
  have hBridge23 : ((q11EdgeS000G032082P03LogY ^ 2) * q11EdgeS000G032082P03LogH3) = N3.frac (709136784444379218435608206137771065462996986338044553046346415210317) (367554426562587991389330217829942736536447545788441124310303354470590879) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (367554426562587991389330217829942736536447545788441124310303354470590879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1837772132812939956946651089149713682682237728942205621551516772352954395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 367554426562587991389330217829942736536447545788441124310303354470590879 + (709136784444379218435608206137771065462996986338044553046346415210317 : Int) * 5) * (1837772132812939956946651089149713682682237728942205621551516772352954395 : Int) = (371100110484809887481508258860631591863762530720131347075535086546642464 : Int) * 5 * 367554426562587991389330217829942736536447545788441124310303354470590879 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G032082P03LogY ^ 2) * q11EdgeS000G032082P03LogH3)) = N3.frac (371100110484809887481508258860631591863762530720131347075535086546642464) (1837772132812939956946651089149713682682237728942205621551516772352954395) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1837772132812939956946651089149713682682237728942205621551516772352954395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1837772132812939956946651089149713682682237728942205621551516772352954395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (371100110484809887481508258860631591863762530720131347075535086546642464 : Int) * 1837772132812939956946651089149713682682237728942205621551516772352954395 = (371100110484809887481508258860631591863762530720131347075535086546642464 : Int) * 1837772132812939956946651089149713682682237728942205621551516772352954395 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G032082P03LogY ^ 2) * q11EdgeS000G032082P03LogH3)) = q11EdgeS000G032082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G032082P03LogY ^ 2) 2 3 q11EdgeS000G032082P03LogH3 q11EdgeS000G032082P03LogH2 q11EdgeS000G032082P03LogH3_exact hBridge32
theorem q11EdgeS000G032082P03LogH1_exact : hsum (q11EdgeS000G032082P03LogY ^ 2) 1 5 = q11EdgeS000G032082P03LogH1 := by
  have hBridge1 : q11EdgeS000G032082P03LogY = N3.frac (-56969431769) (492786382119) := rfl
  have hInt2 : (492786382119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (492786382119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (242838418401933082930161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-56969431769 : Int) * (-56969431769 : Int) * (242838418401933082930161 : Int) = (3245516156082746469361 : Int) * 492786382119 * 492786382119 := rfl
  have hBridge6 : (q11EdgeS000G032082P03LogY * q11EdgeS000G032082P03LogY) = N3.frac (3245516156082746469361) (242838418401933082930161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P03LogY ^ 2) = (q11EdgeS000G032082P03LogY * q11EdgeS000G032082P03LogY) := pow_two q11EdgeS000G032082P03LogY
  have hBridge8 : (q11EdgeS000G032082P03LogY ^ 2) = N3.frac (3245516156082746469361) (242838418401933082930161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082P03LogH1 = N3.frac (149964970775916425419183576272598428794208289296140460223207196324573755832940212043408731881369) (446281678115441648138555112093025260989563710428866692416091272037195264142442854276391803007595) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G032082P03LogH2 = N3.frac (371100110484809887481508258860631591863762530720131347075535086546642464) (1837772132812939956946651089149713682682237728942205621551516772352954395) := rfl
  have hInt19 : (242838418401933082930161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1837772132812939956946651089149713682682237728942205621551516772352954395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (446281678115441648138555112093025260989563710428866692416091272037195264142442854276391803007595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3245516156082746469361 : Int) * (371100110484809887481508258860631591863762530720131347075535086546642464 : Int) * (446281678115441648138555112093025260989563710428866692416091272037195264142442854276391803007595 : Int) = (1204411404102542706331872241590008464353719153184896084510105645508667785459260617944797545504 : Int) * 242838418401933082930161 * 1837772132812939956946651089149713682682237728942205621551516772352954395 := rfl
  have hBridge23 : ((q11EdgeS000G032082P03LogY ^ 2) * q11EdgeS000G032082P03LogH2) = N3.frac (1204411404102542706331872241590008464353719153184896084510105645508667785459260617944797545504) (446281678115441648138555112093025260989563710428866692416091272037195264142442854276391803007595) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (446281678115441648138555112093025260989563710428866692416091272037195264142442854276391803007595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (446281678115441648138555112093025260989563710428866692416091272037195264142442854276391803007595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 446281678115441648138555112093025260989563710428866692416091272037195264142442854276391803007595 + (1204411404102542706331872241590008464353719153184896084510105645508667785459260617944797545504 : Int) * 3) * (446281678115441648138555112093025260989563710428866692416091272037195264142442854276391803007595 : Int) = (149964970775916425419183576272598428794208289296140460223207196324573755832940212043408731881369 : Int) * 3 * 446281678115441648138555112093025260989563710428866692416091272037195264142442854276391803007595 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G032082P03LogY ^ 2) * q11EdgeS000G032082P03LogH2)) = N3.frac (149964970775916425419183576272598428794208289296140460223207196324573755832940212043408731881369) (446281678115441648138555112093025260989563710428866692416091272037195264142442854276391803007595) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (446281678115441648138555112093025260989563710428866692416091272037195264142442854276391803007595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (446281678115441648138555112093025260989563710428866692416091272037195264142442854276391803007595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (149964970775916425419183576272598428794208289296140460223207196324573755832940212043408731881369 : Int) * 446281678115441648138555112093025260989563710428866692416091272037195264142442854276391803007595 = (149964970775916425419183576272598428794208289296140460223207196324573755832940212043408731881369 : Int) * 446281678115441648138555112093025260989563710428866692416091272037195264142442854276391803007595 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G032082P03LogY ^ 2) * q11EdgeS000G032082P03LogH2)) = q11EdgeS000G032082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G032082P03LogY ^ 2) 1 4 q11EdgeS000G032082P03LogH2 q11EdgeS000G032082P03LogH1 q11EdgeS000G032082P03LogH2_exact hBridge32
theorem q11EdgeS000G032082P03LogH0_exact : hsum (q11EdgeS000G032082P03LogY ^ 2) 0 6 = q11EdgeS000G032082P03LogH0 := by
  have hBridge1 : q11EdgeS000G032082P03LogY = N3.frac (-56969431769) (492786382119) := rfl
  have hInt2 : (492786382119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (492786382119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (242838418401933082930161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-56969431769 : Int) * (-56969431769 : Int) * (242838418401933082930161 : Int) = (3245516156082746469361 : Int) * 492786382119 * 492786382119 := rfl
  have hBridge6 : (q11EdgeS000G032082P03LogY * q11EdgeS000G032082P03LogY) = N3.frac (3245516156082746469361) (242838418401933082930161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P03LogY ^ 2) = (q11EdgeS000G032082P03LogY * q11EdgeS000G032082P03LogY) := pow_two q11EdgeS000G032082P03LogY
  have hBridge8 : (q11EdgeS000G032082P03LogY ^ 2) = N3.frac (3245516156082746469361) (242838418401933082930161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082P03LogH0 = N3.frac (108861050610814155631727855649524482893481934998318093303043893783945077946958366979116611603640686912404589198982808004) (108374336875314441945464593651509261317354441423706270874559704151290797949097134229849247708717836783672403635137572795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G032082P03LogH1 = N3.frac (149964970775916425419183576272598428794208289296140460223207196324573755832940212043408731881369) (446281678115441648138555112093025260989563710428866692416091272037195264142442854276391803007595) := rfl
  have hInt19 : (242838418401933082930161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (446281678115441648138555112093025260989563710428866692416091272037195264142442854276391803007595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (108374336875314441945464593651509261317354441423706270874559704151290797949097134229849247708717836783672403635137572795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3245516156082746469361 : Int) * (149964970775916425419183576272598428794208289296140460223207196324573755832940212043408731881369 : Int) * (108374336875314441945464593651509261317354441423706270874559704151290797949097134229849247708717836783672403635137572795 : Int) = (486713735499713686263261998015221576127493574611822428484189632654279997861232749267363894922850128732185563845235209 : Int) * 242838418401933082930161 * 446281678115441648138555112093025260989563710428866692416091272037195264142442854276391803007595 := rfl
  have hBridge23 : ((q11EdgeS000G032082P03LogY ^ 2) * q11EdgeS000G032082P03LogH1) = N3.frac (486713735499713686263261998015221576127493574611822428484189632654279997861232749267363894922850128732185563845235209) (108374336875314441945464593651509261317354441423706270874559704151290797949097134229849247708717836783672403635137572795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (108374336875314441945464593651509261317354441423706270874559704151290797949097134229849247708717836783672403635137572795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (108374336875314441945464593651509261317354441423706270874559704151290797949097134229849247708717836783672403635137572795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 108374336875314441945464593651509261317354441423706270874559704151290797949097134229849247708717836783672403635137572795 + (486713735499713686263261998015221576127493574611822428484189632654279997861232749267363894922850128732185563845235209 : Int) * 1) * (108374336875314441945464593651509261317354441423706270874559704151290797949097134229849247708717836783672403635137572795 : Int) = (108861050610814155631727855649524482893481934998318093303043893783945077946958366979116611603640686912404589198982808004 : Int) * 1 * 108374336875314441945464593651509261317354441423706270874559704151290797949097134229849247708717836783672403635137572795 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G032082P03LogY ^ 2) * q11EdgeS000G032082P03LogH1)) = N3.frac (108861050610814155631727855649524482893481934998318093303043893783945077946958366979116611603640686912404589198982808004) (108374336875314441945464593651509261317354441423706270874559704151290797949097134229849247708717836783672403635137572795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (108374336875314441945464593651509261317354441423706270874559704151290797949097134229849247708717836783672403635137572795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (108374336875314441945464593651509261317354441423706270874559704151290797949097134229849247708717836783672403635137572795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (108861050610814155631727855649524482893481934998318093303043893783945077946958366979116611603640686912404589198982808004 : Int) * 108374336875314441945464593651509261317354441423706270874559704151290797949097134229849247708717836783672403635137572795 = (108861050610814155631727855649524482893481934998318093303043893783945077946958366979116611603640686912404589198982808004 : Int) * 108374336875314441945464593651509261317354441423706270874559704151290797949097134229849247708717836783672403635137572795 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G032082P03LogY ^ 2) * q11EdgeS000G032082P03LogH1)) = q11EdgeS000G032082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G032082P03LogY ^ 2) 0 5 q11EdgeS000G032082P03LogH1 q11EdgeS000G032082P03LogH0 q11EdgeS000G032082P03LogH1_exact hBridge32
theorem q11EdgeS000G032082P03LogP0_exact : (q11EdgeS000G032082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G032082P03LogP0 := by
  have hBridge1 : q11EdgeS000G032082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G032082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G032082P03LogP1_exact : (q11EdgeS000G032082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G032082P03LogP1 := by
  have hBridge1 : q11EdgeS000G032082P03LogP1 = N3.frac (3245516156082746469361) (242838418401933082930161) := rfl
  have hBridge2 : q11EdgeS000G032082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G032082P03LogY = N3.frac (-56969431769) (492786382119) := rfl
  have hInt4 : (492786382119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (492786382119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (242838418401933082930161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-56969431769 : Int) * (-56969431769 : Int) * (242838418401933082930161 : Int) = (3245516156082746469361 : Int) * 492786382119 * 492786382119 := rfl
  have hBridge8 : (q11EdgeS000G032082P03LogY * q11EdgeS000G032082P03LogY) = N3.frac (3245516156082746469361) (242838418401933082930161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082P03LogY ^ 2) = (q11EdgeS000G032082P03LogY * q11EdgeS000G032082P03LogY) := pow_two q11EdgeS000G032082P03LogY
  have hBridge10 : (q11EdgeS000G032082P03LogY ^ 2) = N3.frac (3245516156082746469361) (242838418401933082930161) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (242838418401933082930161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (242838418401933082930161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3245516156082746469361 : Int) * (242838418401933082930161 : Int) = (3245516156082746469361 : Int) * 1 * 242838418401933082930161 := rfl
  have hBridge15 : (q11EdgeS000G032082P03LogP0 * (q11EdgeS000G032082P03LogY ^ 2)) = N3.frac (3245516156082746469361) (242838418401933082930161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (242838418401933082930161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (242838418401933082930161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3245516156082746469361 : Int) * 242838418401933082930161 = (3245516156082746469361 : Int) * 242838418401933082930161 := rfl
  have hBridge19 : (q11EdgeS000G032082P03LogP0 * (q11EdgeS000G032082P03LogY ^ 2)) = q11EdgeS000G032082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082P03LogY ^ 2) 0 q11EdgeS000G032082P03LogP0 q11EdgeS000G032082P03LogP1 q11EdgeS000G032082P03LogP0_exact hBridge19
theorem q11EdgeS000G032082P03LogP2_exact : (q11EdgeS000G032082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G032082P03LogP2 := by
  have hBridge1 : q11EdgeS000G032082P03LogP2 = N3.frac (10533375119394126342333015970823710911748321) (58970497451952312162796406604339679837603485921) := rfl
  have hBridge2 : q11EdgeS000G032082P03LogP1 = N3.frac (3245516156082746469361) (242838418401933082930161) := rfl
  have hBridge3 : q11EdgeS000G032082P03LogY = N3.frac (-56969431769) (492786382119) := rfl
  have hInt4 : (492786382119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (492786382119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (242838418401933082930161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-56969431769 : Int) * (-56969431769 : Int) * (242838418401933082930161 : Int) = (3245516156082746469361 : Int) * 492786382119 * 492786382119 := rfl
  have hBridge8 : (q11EdgeS000G032082P03LogY * q11EdgeS000G032082P03LogY) = N3.frac (3245516156082746469361) (242838418401933082930161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082P03LogY ^ 2) = (q11EdgeS000G032082P03LogY * q11EdgeS000G032082P03LogY) := pow_two q11EdgeS000G032082P03LogY
  have hBridge10 : (q11EdgeS000G032082P03LogY ^ 2) = N3.frac (3245516156082746469361) (242838418401933082930161) := hBridge9.trans hBridge8
  have hInt11 : (242838418401933082930161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (242838418401933082930161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (58970497451952312162796406604339679837603485921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3245516156082746469361 : Int) * (3245516156082746469361 : Int) * (58970497451952312162796406604339679837603485921 : Int) = (10533375119394126342333015970823710911748321 : Int) * 242838418401933082930161 * 242838418401933082930161 := rfl
  have hBridge15 : (q11EdgeS000G032082P03LogP1 * (q11EdgeS000G032082P03LogY ^ 2)) = N3.frac (10533375119394126342333015970823710911748321) (58970497451952312162796406604339679837603485921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (58970497451952312162796406604339679837603485921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (58970497451952312162796406604339679837603485921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10533375119394126342333015970823710911748321 : Int) * 58970497451952312162796406604339679837603485921 = (10533375119394126342333015970823710911748321 : Int) * 58970497451952312162796406604339679837603485921 := rfl
  have hBridge19 : (q11EdgeS000G032082P03LogP1 * (q11EdgeS000G032082P03LogY ^ 2)) = q11EdgeS000G032082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082P03LogY ^ 2) 1 q11EdgeS000G032082P03LogP1 q11EdgeS000G032082P03LogP2 q11EdgeS000G032082P03LogP1_exact hBridge19
theorem q11EdgeS000G032082P03LogP3_exact : (q11EdgeS000G032082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G032082P03LogP3 := by
  have hBridge1 : q11EdgeS000G032082P03LogP3 = N3.frac (34186239128073665577131855857783600295241153876265379818569692881) (14320302333607324339844034460906859865056397887861342505596234589763281) := rfl
  have hBridge2 : q11EdgeS000G032082P03LogP2 = N3.frac (10533375119394126342333015970823710911748321) (58970497451952312162796406604339679837603485921) := rfl
  have hBridge3 : q11EdgeS000G032082P03LogY = N3.frac (-56969431769) (492786382119) := rfl
  have hInt4 : (492786382119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (492786382119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (242838418401933082930161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-56969431769 : Int) * (-56969431769 : Int) * (242838418401933082930161 : Int) = (3245516156082746469361 : Int) * 492786382119 * 492786382119 := rfl
  have hBridge8 : (q11EdgeS000G032082P03LogY * q11EdgeS000G032082P03LogY) = N3.frac (3245516156082746469361) (242838418401933082930161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082P03LogY ^ 2) = (q11EdgeS000G032082P03LogY * q11EdgeS000G032082P03LogY) := pow_two q11EdgeS000G032082P03LogY
  have hBridge10 : (q11EdgeS000G032082P03LogY ^ 2) = N3.frac (3245516156082746469361) (242838418401933082930161) := hBridge9.trans hBridge8
  have hInt11 : (58970497451952312162796406604339679837603485921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (242838418401933082930161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14320302333607324339844034460906859865056397887861342505596234589763281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10533375119394126342333015970823710911748321 : Int) * (3245516156082746469361 : Int) * (14320302333607324339844034460906859865056397887861342505596234589763281 : Int) = (34186239128073665577131855857783600295241153876265379818569692881 : Int) * 58970497451952312162796406604339679837603485921 * 242838418401933082930161 := rfl
  have hBridge15 : (q11EdgeS000G032082P03LogP2 * (q11EdgeS000G032082P03LogY ^ 2)) = N3.frac (34186239128073665577131855857783600295241153876265379818569692881) (14320302333607324339844034460906859865056397887861342505596234589763281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14320302333607324339844034460906859865056397887861342505596234589763281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14320302333607324339844034460906859865056397887861342505596234589763281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34186239128073665577131855857783600295241153876265379818569692881 : Int) * 14320302333607324339844034460906859865056397887861342505596234589763281 = (34186239128073665577131855857783600295241153876265379818569692881 : Int) * 14320302333607324339844034460906859865056397887861342505596234589763281 := rfl
  have hBridge19 : (q11EdgeS000G032082P03LogP2 * (q11EdgeS000G032082P03LogY ^ 2)) = q11EdgeS000G032082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082P03LogY ^ 2) 2 q11EdgeS000G032082P03LogP2 q11EdgeS000G032082P03LogP3 q11EdgeS000G032082P03LogP2_exact hBridge19
theorem q11EdgeS000G032082P03LogP4_exact : (q11EdgeS000G032082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G032082P03LogP4 := by
  have hBridge1 : q11EdgeS000G032082P03LogP4 = N3.frac (110951991405871225377301469252329014603044693876699757837972966693505990266820846319041) (3477519569730714141339390483841755280438158782562597603242269652237885175135918345010845218241) := rfl
  have hBridge2 : q11EdgeS000G032082P03LogP3 = N3.frac (34186239128073665577131855857783600295241153876265379818569692881) (14320302333607324339844034460906859865056397887861342505596234589763281) := rfl
  have hBridge3 : q11EdgeS000G032082P03LogY = N3.frac (-56969431769) (492786382119) := rfl
  have hInt4 : (492786382119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (492786382119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (242838418401933082930161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-56969431769 : Int) * (-56969431769 : Int) * (242838418401933082930161 : Int) = (3245516156082746469361 : Int) * 492786382119 * 492786382119 := rfl
  have hBridge8 : (q11EdgeS000G032082P03LogY * q11EdgeS000G032082P03LogY) = N3.frac (3245516156082746469361) (242838418401933082930161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082P03LogY ^ 2) = (q11EdgeS000G032082P03LogY * q11EdgeS000G032082P03LogY) := pow_two q11EdgeS000G032082P03LogY
  have hBridge10 : (q11EdgeS000G032082P03LogY ^ 2) = N3.frac (3245516156082746469361) (242838418401933082930161) := hBridge9.trans hBridge8
  have hInt11 : (14320302333607324339844034460906859865056397887861342505596234589763281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (242838418401933082930161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3477519569730714141339390483841755280438158782562597603242269652237885175135918345010845218241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34186239128073665577131855857783600295241153876265379818569692881 : Int) * (3245516156082746469361 : Int) * (3477519569730714141339390483841755280438158782562597603242269652237885175135918345010845218241 : Int) = (110951991405871225377301469252329014603044693876699757837972966693505990266820846319041 : Int) * 14320302333607324339844034460906859865056397887861342505596234589763281 * 242838418401933082930161 := rfl
  have hBridge15 : (q11EdgeS000G032082P03LogP3 * (q11EdgeS000G032082P03LogY ^ 2)) = N3.frac (110951991405871225377301469252329014603044693876699757837972966693505990266820846319041) (3477519569730714141339390483841755280438158782562597603242269652237885175135918345010845218241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3477519569730714141339390483841755280438158782562597603242269652237885175135918345010845218241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3477519569730714141339390483841755280438158782562597603242269652237885175135918345010845218241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (110951991405871225377301469252329014603044693876699757837972966693505990266820846319041 : Int) * 3477519569730714141339390483841755280438158782562597603242269652237885175135918345010845218241 = (110951991405871225377301469252329014603044693876699757837972966693505990266820846319041 : Int) * 3477519569730714141339390483841755280438158782562597603242269652237885175135918345010845218241 := rfl
  have hBridge19 : (q11EdgeS000G032082P03LogP3 * (q11EdgeS000G032082P03LogY ^ 2)) = q11EdgeS000G032082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082P03LogY ^ 2) 3 q11EdgeS000G032082P03LogP3 q11EdgeS000G032082P03LogP4 q11EdgeS000G032082P03LogP3_exact hBridge19
theorem q11EdgeS000G032082P03LogP5_exact : (q11EdgeS000G032082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G032082P03LogP5 := by
  have hBridge1 : q11EdgeS000G032082P03LogP5 = N3.frac (360096480657309100774956972807165459212089607151645495363610854518759541384596274387324151301210615737402801) (844475352275177469704918911570202036239125517587321591230335357023045178824133513479344787340658468444200547806266801) := rfl
  have hBridge2 : q11EdgeS000G032082P03LogP4 = N3.frac (110951991405871225377301469252329014603044693876699757837972966693505990266820846319041) (3477519569730714141339390483841755280438158782562597603242269652237885175135918345010845218241) := rfl
  have hBridge3 : q11EdgeS000G032082P03LogY = N3.frac (-56969431769) (492786382119) := rfl
  have hInt4 : (492786382119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (492786382119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (242838418401933082930161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-56969431769 : Int) * (-56969431769 : Int) * (242838418401933082930161 : Int) = (3245516156082746469361 : Int) * 492786382119 * 492786382119 := rfl
  have hBridge8 : (q11EdgeS000G032082P03LogY * q11EdgeS000G032082P03LogY) = N3.frac (3245516156082746469361) (242838418401933082930161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082P03LogY ^ 2) = (q11EdgeS000G032082P03LogY * q11EdgeS000G032082P03LogY) := pow_two q11EdgeS000G032082P03LogY
  have hBridge10 : (q11EdgeS000G032082P03LogY ^ 2) = N3.frac (3245516156082746469361) (242838418401933082930161) := hBridge9.trans hBridge8
  have hInt11 : (3477519569730714141339390483841755280438158782562597603242269652237885175135918345010845218241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (242838418401933082930161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (844475352275177469704918911570202036239125517587321591230335357023045178824133513479344787340658468444200547806266801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (110951991405871225377301469252329014603044693876699757837972966693505990266820846319041 : Int) * (3245516156082746469361 : Int) * (844475352275177469704918911570202036239125517587321591230335357023045178824133513479344787340658468444200547806266801 : Int) = (360096480657309100774956972807165459212089607151645495363610854518759541384596274387324151301210615737402801 : Int) * 3477519569730714141339390483841755280438158782562597603242269652237885175135918345010845218241 * 242838418401933082930161 := rfl
  have hBridge15 : (q11EdgeS000G032082P03LogP4 * (q11EdgeS000G032082P03LogY ^ 2)) = N3.frac (360096480657309100774956972807165459212089607151645495363610854518759541384596274387324151301210615737402801) (844475352275177469704918911570202036239125517587321591230335357023045178824133513479344787340658468444200547806266801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (844475352275177469704918911570202036239125517587321591230335357023045178824133513479344787340658468444200547806266801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (844475352275177469704918911570202036239125517587321591230335357023045178824133513479344787340658468444200547806266801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (360096480657309100774956972807165459212089607151645495363610854518759541384596274387324151301210615737402801 : Int) * 844475352275177469704918911570202036239125517587321591230335357023045178824133513479344787340658468444200547806266801 = (360096480657309100774956972807165459212089607151645495363610854518759541384596274387324151301210615737402801 : Int) * 844475352275177469704918911570202036239125517587321591230335357023045178824133513479344787340658468444200547806266801 := rfl
  have hBridge19 : (q11EdgeS000G032082P03LogP4 * (q11EdgeS000G032082P03LogY ^ 2)) = q11EdgeS000G032082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082P03LogY ^ 2) 4 q11EdgeS000G032082P03LogP4 q11EdgeS000G032082P03LogP5 q11EdgeS000G032082P03LogP4_exact hBridge19
theorem q11EdgeS000G032082P03LogP6_exact : (q11EdgeS000G032082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G032082P03LogP6 := by
  have hBridge1 : q11EdgeS000G032082P03LogP6 = N3.frac (1168698945721834898454668932098489608944477277362309265066182283300438389770621382852376441793012942666869596622475901294662080161) (205071058925919379210881265947080797506381753887654456570555913561834981330422542408043609466828376303218851172758693313147997988235615884961) := rfl
  have hBridge2 : q11EdgeS000G032082P03LogP5 = N3.frac (360096480657309100774956972807165459212089607151645495363610854518759541384596274387324151301210615737402801) (844475352275177469704918911570202036239125517587321591230335357023045178824133513479344787340658468444200547806266801) := rfl
  have hBridge3 : q11EdgeS000G032082P03LogY = N3.frac (-56969431769) (492786382119) := rfl
  have hInt4 : (492786382119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (492786382119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (242838418401933082930161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-56969431769 : Int) * (-56969431769 : Int) * (242838418401933082930161 : Int) = (3245516156082746469361 : Int) * 492786382119 * 492786382119 := rfl
  have hBridge8 : (q11EdgeS000G032082P03LogY * q11EdgeS000G032082P03LogY) = N3.frac (3245516156082746469361) (242838418401933082930161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082P03LogY ^ 2) = (q11EdgeS000G032082P03LogY * q11EdgeS000G032082P03LogY) := pow_two q11EdgeS000G032082P03LogY
  have hBridge10 : (q11EdgeS000G032082P03LogY ^ 2) = N3.frac (3245516156082746469361) (242838418401933082930161) := hBridge9.trans hBridge8
  have hInt11 : (844475352275177469704918911570202036239125517587321591230335357023045178824133513479344787340658468444200547806266801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (242838418401933082930161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (205071058925919379210881265947080797506381753887654456570555913561834981330422542408043609466828376303218851172758693313147997988235615884961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (360096480657309100774956972807165459212089607151645495363610854518759541384596274387324151301210615737402801 : Int) * (3245516156082746469361 : Int) * (205071058925919379210881265947080797506381753887654456570555913561834981330422542408043609466828376303218851172758693313147997988235615884961 : Int) = (1168698945721834898454668932098489608944477277362309265066182283300438389770621382852376441793012942666869596622475901294662080161 : Int) * 844475352275177469704918911570202036239125517587321591230335357023045178824133513479344787340658468444200547806266801 * 242838418401933082930161 := rfl
  have hBridge15 : (q11EdgeS000G032082P03LogP5 * (q11EdgeS000G032082P03LogY ^ 2)) = N3.frac (1168698945721834898454668932098489608944477277362309265066182283300438389770621382852376441793012942666869596622475901294662080161) (205071058925919379210881265947080797506381753887654456570555913561834981330422542408043609466828376303218851172758693313147997988235615884961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (205071058925919379210881265947080797506381753887654456570555913561834981330422542408043609466828376303218851172758693313147997988235615884961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (205071058925919379210881265947080797506381753887654456570555913561834981330422542408043609466828376303218851172758693313147997988235615884961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1168698945721834898454668932098489608944477277362309265066182283300438389770621382852376441793012942666869596622475901294662080161 : Int) * 205071058925919379210881265947080797506381753887654456570555913561834981330422542408043609466828376303218851172758693313147997988235615884961 = (1168698945721834898454668932098489608944477277362309265066182283300438389770621382852376441793012942666869596622475901294662080161 : Int) * 205071058925919379210881265947080797506381753887654456570555913561834981330422542408043609466828376303218851172758693313147997988235615884961 := rfl
  have hBridge19 : (q11EdgeS000G032082P03LogP5 * (q11EdgeS000G032082P03LogY ^ 2)) = q11EdgeS000G032082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082P03LogY ^ 2) 5 q11EdgeS000G032082P03LogP5 q11EdgeS000G032082P03LogP6 q11EdgeS000G032082P03LogP5_exact hBridge19
def q11EdgeS000G032082P03LogPositive : QI := ⟨((19826298715 : Rat) / 17179869184), ((1268883117765 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G032082P03LogPositive_exact : logPos q11EdgeS000G032082P03LogArgument q11EdgeS000G032082P03LogK = q11EdgeS000G032082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G032082P03LogArgument q11EdgeS000G032082P03LogK q11EdgeS000G032082P03LogDown q11EdgeS000G032082P03LogUp q11EdgeS000G032082P03LogY q11EdgeS000G032082P03LogH0 q11EdgeS000G032082P03LogP6 q11EdgeS000G032082P03LogPositive
    q11EdgeS000G032082P03LogDown_exact q11EdgeS000G032082P03LogUp_exact q11EdgeS000G032082P03LogY_exact q11EdgeS000G032082P03LogH0_exact q11EdgeS000G032082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G032082P03LogDown = N3.frac (217908475175) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G032082P03LogUp = N3.frac (871633900701) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G032082P03LogY = N3.frac (-56969431769) (492786382119) := rfl
  have hBridge7 : q11EdgeS000G032082P03LogH0 = N3.frac (108861050610814155631727855649524482893481934998318093303043893783945077946958366979116611603640686912404589198982808004) (108374336875314441945464593651509261317354441423706270874559704151290797949097134229849247708717836783672403635137572795) := rfl
  have hBridge8 : q11EdgeS000G032082P03LogP6 = N3.frac (1168698945721834898454668932098489608944477277362309265066182283300438389770621382852376441793012942666869596622475901294662080161) (205071058925919379210881265947080797506381753887654456570555913561834981330422542408043609466828376303218851172758693313147997988235615884961) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (217908475175 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 217908475174 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G032082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (492786382119 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 492786382118 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-56969431769 : Int) * 1 < (0 : Int) * 492786382119 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56969431768 rfl
  have hBridge16 : q11EdgeS000G032082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G032082P03LogY) = N3.frac (56969431769) (492786382119) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-56969431769) (492786382119))
  have hInt18 : (492786382119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (108374336875314441945464593651509261317354441423706270874559704151290797949097134229849247708717836783672403635137572795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (53405397383331935046816957006137704368601251097584320784407298685777577745232201899638326157152913124829863037860108602491048852605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-56969431769 : Int) * (108861050610814155631727855649524482893481934998318093303043893783945077946958366979116611603640686912404589198982808004 : Int) * (53405397383331935046816957006137704368601251097584320784407298685777577745232201899638326157152913124829863037860108602491048852605 : Int) = (-6201752195074432812801067164002266205495226790720775746185934946936542345742631288700446452648081785048524524093925444787905079076 : Int) * 492786382119 * 108374336875314441945464593651509261317354441423706270874559704151290797949097134229849247708717836783672403635137572795 := rfl
  have hBridge22 : (q11EdgeS000G032082P03LogY * q11EdgeS000G032082P03LogH0) = N3.frac (-6201752195074432812801067164002266205495226790720775746185934946936542345742631288700446452648081785048524524093925444787905079076) (53405397383331935046816957006137704368601251097584320784407298685777577745232201899638326157152913124829863037860108602491048852605) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (53405397383331935046816957006137704368601251097584320784407298685777577745232201899638326157152913124829863037860108602491048852605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (53405397383331935046816957006137704368601251097584320784407298685777577745232201899638326157152913124829863037860108602491048852605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-6201752195074432812801067164002266205495226790720775746185934946936542345742631288700446452648081785048524524093925444787905079076 : Int) * (53405397383331935046816957006137704368601251097584320784407298685777577745232201899638326157152913124829863037860108602491048852605 : Int) = (-12403504390148865625602134328004532410990453581441551492371869893873084691485262577400892905296163570097049048187850889575810158152 : Int) * 1 * 53405397383331935046816957006137704368601251097584320784407298685777577745232201899638326157152913124829863037860108602491048852605 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G032082P03LogY * q11EdgeS000G032082P03LogH0)) = N3.frac (-12403504390148865625602134328004532410990453581441551492371869893873084691485262577400892905296163570097049048187850889575810158152) (53405397383331935046816957006137704368601251097584320784407298685777577745232201899638326157152913124829863037860108602491048852605) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (492786382119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (205071058925919379210881265947080797506381753887654456570555913561834981330422542408043609466828376303218851172758693313147997988235615884961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (101056225205416072917200600203736620312547101312371102832211256704737547444714833982821660553936494099950329403703256726392079463430519476091697691412359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (56969431769 : Int) * (1168698945721834898454668932098489608944477277362309265066182283300438389770621382852376441793012942666869596622475901294662080161 : Int) * (101056225205416072917200600203736620312547101312371102832211256704737547444714833982821660553936494099950329403703256726392079463430519476091697691412359 : Int) = (66580114846802307700996305266668997764717890362062965968464406857800952973825642431140886300230050858194136381604693710653030139643698034809 : Int) * 492786382119 * 205071058925919379210881265947080797506381753887654456570555913561834981330422542408043609466828376303218851172758693313147997988235615884961 := rfl
  have hBridge32 : ((-q11EdgeS000G032082P03LogY) * q11EdgeS000G032082P03LogP6) = N3.frac (66580114846802307700996305266668997764717890362062965968464406857800952973825642431140886300230050858194136381604693710653030139643698034809) (101056225205416072917200600203736620312547101312371102832211256704737547444714833982821660553936494099950329403703256726392079463430519476091697691412359) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (492786382119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (492786382119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (242838418401933082930161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-56969431769 : Int) * (-56969431769 : Int) * (242838418401933082930161 : Int) = (3245516156082746469361 : Int) * 492786382119 * 492786382119 := rfl
  have hBridge37 : (q11EdgeS000G032082P03LogY * q11EdgeS000G032082P03LogY) = N3.frac (3245516156082746469361) (242838418401933082930161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G032082P03LogY ^ 2) = (q11EdgeS000G032082P03LogY * q11EdgeS000G032082P03LogY) := pow_two q11EdgeS000G032082P03LogY
  have hBridge39 : (q11EdgeS000G032082P03LogY ^ 2) = N3.frac (3245516156082746469361) (242838418401933082930161) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (242838418401933082930161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (242838418401933082930161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 242838418401933082930161 - (3245516156082746469361 : Int) * 1) * (242838418401933082930161 : Int) = (239592902245850336460800 : Int) * 1 * 242838418401933082930161 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G032082P03LogY ^ 2)) = N3.frac (239592902245850336460800) (242838418401933082930161) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (101056225205416072917200600203736620312547101312371102832211256704737547444714833982821660553936494099950329403703256726392079463430519476091697691412359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (242838418401933082930161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (99705616789600828540186478469656452062241666761182744507906428060140848873115265412898906814002809710900116855878442301710265966630558840077109375795200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (239592902245850336460800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (66580114846802307700996305266668997764717890362062965968464406857800952973825642431140886300230050858194136381604693710653030139643698034809 : Int) * 242838418401933082930161 * (99705616789600828540186478469656452062241666761182744507906428060140848873115265412898906814002809710900116855878442301710265966630558840077109375795200 : Int) = (66580114846802307700996305266668997764717890362062965968464406857800952973825642431140886300230050858194136381604693710653030139643698034809 : Int) * 101056225205416072917200600203736620312547101312371102832211256704737547444714833982821660553936494099950329403703256726392079463430519476091697691412359 * (239592902245850336460800 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G032082P03LogY) * q11EdgeS000G032082P03LogP6) / ((1 : Rat) - (q11EdgeS000G032082P03LogY ^ 2))) = N3.frac (66580114846802307700996305266668997764717890362062965968464406857800952973825642431140886300230050858194136381604693710653030139643698034809) (99705616789600828540186478469656452062241666761182744507906428060140848873115265412898906814002809710900116855878442301710265966630558840077109375795200) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (99705616789600828540186478469656452062241666761182744507906428060140848873115265412898906814002809710900116855878442301710265966630558840077109375795200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (49852808394800414270093239234828226031120833380591372253953214030070424436557632706449453407001404855450058427939221150855132983315279420038554687897600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (66580114846802307700996305266668997764717890362062965968464406857800952973825642431140886300230050858194136381604693710653030139643698034809 : Int) * (49852808394800414270093239234828226031120833380591372253953214030070424436557632706449453407001404855450058427939221150855132983315279420038554687897600 : Int) = (66580114846802307700996305266668997764717890362062965968464406857800952973825642431140886300230050858194136381604693710653030139643698034809 : Int) * 1 * 99705616789600828540186478469656452062241666761182744507906428060140848873115265412898906814002809710900116855878442301710265966630558840077109375795200 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G032082P03LogY) * q11EdgeS000G032082P03LogP6) / ((1 : Rat) - (q11EdgeS000G032082P03LogY ^ 2)))) = N3.frac (66580114846802307700996305266668997764717890362062965968464406857800952973825642431140886300230050858194136381604693710653030139643698034809) (49852808394800414270093239234828226031120833380591372253953214030070424436557632706449453407001404855450058427939221150855132983315279420038554687897600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS000G032082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G032082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G032082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G032082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((871633900701 : Int) * 274877906944 - (217908475175 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS000G032082P03LogUp - q11EdgeS000G032082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (871633900700 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (217908475175 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (871633900700 : Int) = (1 : Int) * 1099511627776 * (217908475175 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G032082P03LogUp - q11EdgeS000G032082P03LogDown) / q11EdgeS000G032082P03LogDown) = N3.frac (1) (871633900700) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (53405397383331935046816957006137704368601251097584320784407298685777577745232201899638326157152913124829863037860108602491048852605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (49852808394800414270093239234828226031120833380591372253953214030070424436557632706449453407001404855450058427939221150855132983315279420038554687897600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (3838666246399631898797179421081773404396304170305535663554397480315422681614937718396607912339108173869654498951320028615845239715276515342968710968115200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-12403504390148865625602134328004532410990453581441551492371869893873084691485262577400892905296163570097049048187850889575810158152 : Int) * 49852808394800414270093239234828226031120833380591372253953214030070424436557632706449453407001404855450058427939221150855132983315279420038554687897600 - (66580114846802307700996305266668997764717890362062965968464406857800952973825642431140886300230050858194136381604693710653030139643698034809 : Int) * 53405397383331935046816957006137704368601251097584320784407298685777577745232201899638326157152913124829863037860108602491048852605) * (3838666246399631898797179421081773404396304170305535663554397480315422681614937718396607912339108173869654498951320028615845239715276515342968710968115200 : Int) = (-891537484461600465300354594121224114496564953522860169422083942418174847018051256680876109900126904953010268037517829496263592971057328883077262733212773 : Int) * 53405397383331935046816957006137704368601251097584320784407298685777577745232201899638326157152913124829863037860108602491048852605 * 49852808394800414270093239234828226031120833380591372253953214030070424436557632706449453407001404855450058427939221150855132983315279420038554687897600 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G032082P03LogY * q11EdgeS000G032082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G032082P03LogY) * q11EdgeS000G032082P03LogP6) / ((1 : Rat) - (q11EdgeS000G032082P03LogY ^ 2))))) = N3.frac (-891537484461600465300354594121224114496564953522860169422083942418174847018051256680876109900126904953010268037517829496263592971057328883077262733212773) (3838666246399631898797179421081773404396304170305535663554397480315422681614937718396607912339108173869654498951320028615845239715276515342968710968115200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G032082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (3838666246399631898797179421081773404396304170305535663554397480315422681614937718396607912339108173869654498951320028615845239715276515342968710968115200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (73216748168938291526740635320315807426382144361601556082809400183018163330363039367611082312376178243058290461565399715725807947450189883098005504000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-891537484461600465300354594121224114496564953522860169422083942418174847018051256680876109900126904953010268037517829496263592971057328883077262733212773 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 3838666246399631898797179421081773404396304170305535663554397480315422681614937718396607912339108173869654498951320028615845239715276515342968710968115200) * (73216748168938291526740635320315807426382144361601556082809400183018163330363039367611082312376178243058290461565399715725807947450189883098005504000000000000000000000 : Int) = (84495237105244939046019319779325164355183178065943210815586015679456666026559097948296395074090927602926174474752008171334977347695465548325497010597606545773578921711 : Int) * 3838666246399631898797179421081773404396304170305535663554397480315422681614937718396607912339108173869654498951320028615845239715276515342968710968115200 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G032082P03LogY * q11EdgeS000G032082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G032082P03LogY) * q11EdgeS000G032082P03LogP6) / ((1 : Rat) - (q11EdgeS000G032082P03LogY ^ 2))))) + ((q11EdgeS000G032082P03LogK : Rat) * L2.lo)) = N3.frac (84495237105244939046019319779325164355183178065943210815586015679456666026559097948296395074090927602926174474752008171334977347695465548325497010597606545773578921711) (73216748168938291526740635320315807426382144361601556082809400183018163330363039367611082312376178243058290461565399715725807947450189883098005504000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (53405397383331935046816957006137704368601251097584320784407298685777577745232201899638326157152913124829863037860108602491048852605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (49852808394800414270093239234828226031120833380591372253953214030070424436557632706449453407001404855450058427939221150855132983315279420038554687897600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (3838666246399631898797179421081773404396304170305535663554397480315422681614937718396607912339108173869654498951320028615845239715276515342968710968115200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-12403504390148865625602134328004532410990453581441551492371869893873084691485262577400892905296163570097049048187850889575810158152 : Int) * 49852808394800414270093239234828226031120833380591372253953214030070424436557632706449453407001404855450058427939221150855132983315279420038554687897600 + (66580114846802307700996305266668997764717890362062965968464406857800952973825642431140886300230050858194136381604693710653030139643698034809 : Int) * 53405397383331935046816957006137704368601251097584320784407298685777577745232201899638326157152913124829863037860108602491048852605) * (3838666246399631898797179421081773404396304170305535663554397480315422681614937718396607912339108173869654498951320028615845239715276515342968710968115200 : Int) = (-891537484451347127613947038735270683485497927867093614306326245659031328361949909922906960965731208462774840205355932493496470139616762241572133235852187 : Int) * 53405397383331935046816957006137704368601251097584320784407298685777577745232201899638326157152913124829863037860108602491048852605 * 49852808394800414270093239234828226031120833380591372253953214030070424436557632706449453407001404855450058427939221150855132983315279420038554687897600 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G032082P03LogY * q11EdgeS000G032082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G032082P03LogY) * q11EdgeS000G032082P03LogP6) / ((1 : Rat) - (q11EdgeS000G032082P03LogY ^ 2))))) = N3.frac (-891537484451347127613947038735270683485497927867093614306326245659031328361949909922906960965731208462774840205355932493496470139616762241572133235852187) (3838666246399631898797179421081773404396304170305535663554397480315422681614937718396607912339108173869654498951320028615845239715276515342968710968115200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (3838666246399631898797179421081773404396304170305535663554397480315422681614937718396607912339108173869654498951320028615845239715276515342968710968115200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (871633900700 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (3838666246399631898797179421081773404396304170305535663554397480315422681614937718396607912339108173869654498951320028615845239715276515342968710968115200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-891537484451347127613947038735270683485497927867093614306326245659031328361949909922906960965731208462774840205355932493496470139616762241572133235852187 : Int) * 871633900700 + (1 : Int) * 3838666246399631898797179421081773404396304170305535663554397480315422681614937718396607912339108173869654498951320028615845239715276515342968710968115200) * (3838666246399631898797179421081773404396304170305535663554397480315422681614937718396607912339108173869654498951320028615845239715276515342968710968115200 : Int) = (-891537484446943138458274181713731962348097617245608967213933117421500402001646835169386262205698907309370300333184282689110517315219181717642338687255451 : Int) * 3838666246399631898797179421081773404396304170305535663554397480315422681614937718396607912339108173869654498951320028615845239715276515342968710968115200 * 871633900700 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G032082P03LogY * q11EdgeS000G032082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G032082P03LogY) * q11EdgeS000G032082P03LogP6) / ((1 : Rat) - (q11EdgeS000G032082P03LogY ^ 2))))) + ((q11EdgeS000G032082P03LogUp - q11EdgeS000G032082P03LogDown) / q11EdgeS000G032082P03LogDown)) = N3.frac (-891537484446943138458274181713731962348097617245608967213933117421500402001646835169386262205698907309370300333184282689110517315219181717642338687255451) (3838666246399631898797179421081773404396304170305535663554397480315422681614937718396607912339108173869654498951320028615845239715276515342968710968115200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G032082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (3838666246399631898797179421081773404396304170305535663554397480315422681614937718396607912339108173869654498951320028615845239715276515342968710968115200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (73216748168938291526740635320315807426382144361601556082809400183018163330363039367611082312376178243058290461565399715725807947450189883098005504000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-891537484446943138458274181713731962348097617245608967213933117421500402001646835169386262205698907309370300333184282689110517315219181717642338687255451 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 3838666246399631898797179421081773404396304170305535663554397480315422681614937718396607912339108173869654498951320028615845239715276515342968710968115200) * (73216748168938291526740635320315807426382144361601556082809400183018163330363039367611082312376178243058290461565399715725807947450189883098005504000000000000000000000 : Int) = (84495237105524505369295033602649204118558683420241130070212164539191878664336678523707632658351064647459583279245182975162117863094269015554703372852471715884013213969 : Int) * 3838666246399631898797179421081773404396304170305535663554397480315422681614937718396607912339108173869654498951320028615845239715276515342968710968115200 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G032082P03LogY * q11EdgeS000G032082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G032082P03LogY) * q11EdgeS000G032082P03LogP6) / ((1 : Rat) - (q11EdgeS000G032082P03LogY ^ 2))))) + ((q11EdgeS000G032082P03LogUp - q11EdgeS000G032082P03LogDown) / q11EdgeS000G032082P03LogDown)) + ((q11EdgeS000G032082P03LogK : Rat) * L2.hi)) = N3.frac (84495237105524505369295033602649204118558683420241130070212164539191878664336678523707632658351064647459583279245182975162117863094269015554703372852471715884013213969) (73216748168938291526740635320315807426382144361601556082809400183018163330363039367611082312376178243058290461565399715725807947450189883098005504000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (73216748168938291526740635320315807426382144361601556082809400183018163330363039367611082312376178243058290461565399715725807947450189883098005504000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1268883117760 : Int) * 73216748168938291526740635320315807426382144361601556082809400183018163330363039367611082312376178243058290461565399715725807947450189883098005504000000000000000000000 ≤ (84495237105244939046019319779325164355183178065943210815586015679456666026559097948296395074090927602926174474752008171334977347695465548325497010597606545773578921711 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 55746616176155107584586575966652523194691883398224206998055812776033567949622346370628649121845199204388476958593156873145266204088457653236144633100413343664477044736 rfl
  have hInt115 : (84495237105244939046019319779325164355183178065943210815586015679456666026559097948296395074090927602926174474752008171334977347695465548325497010597606545773578921711 : Int) * 1099511627776 < ((1268883117760 : Int)+1) * 73216748168938291526740635320315807426382144361601556082809400183018163330363039367611082312376178243058290461565399715725807947450189883098005504000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17470131992783183942154059353663284231690260963377349084753587406984595380740692996982433190530979038669813502972242842580541743361732229861860870899586656335522955263 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G032082P03LogY * q11EdgeS000G032082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G032082P03LogY) * q11EdgeS000G032082P03LogP6) / ((1 : Rat) - (q11EdgeS000G032082P03LogY ^ 2))))) + ((q11EdgeS000G032082P03LogK : Rat) * L2.lo))) = N3.frac (1268883117760) 1099511627776 := root129_rdn_cert (1268883117760 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (73216748168938291526740635320315807426382144361601556082809400183018163330363039367611082312376178243058290461565399715725807947450189883098005504000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1268883117765 : Int)-1) * 73216748168938291526740635320315807426382144361601556082809400183018163330363039367611082312376178243058290461565399715725807947450189883098005504000000000000000000000 < (84495237105524505369295033602649204118558683420241130070212164539191878664336678523707632658351064647459583279245182975162117863094269015554703372852471715884013213969 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70266046676633483808983470026541053919872103255627533768368163752275204137578745772717558336106603274496086350420300623860028470185057972306451580631163706548571602943 rfl
  have hInt119 : (84495237105524505369295033602649204118558683420241130070212164539191878664336678523707632658351064647459583279245182975162117863094269015554703372852471715884013213969 : Int) * 1099511627776 ≤ (1268883117765 : Int) * 73216748168938291526740635320315807426382144361601556082809400183018163330363039367611082312376178243058290461565399715725807947450189883098005504000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2950701492304807717757165293774753506510041105974022314441236430742959192784293594893523976269574968562204111145099091865779477265131910791553923368836293451428397056 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G032082P03LogY * q11EdgeS000G032082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G032082P03LogY) * q11EdgeS000G032082P03LogP6) / ((1 : Rat) - (q11EdgeS000G032082P03LogY ^ 2))))) + ((q11EdgeS000G032082P03LogUp - q11EdgeS000G032082P03LogDown) / q11EdgeS000G032082P03LogDown)) + ((q11EdgeS000G032082P03LogK : Rat) * L2.hi))) = N3.frac (1268883117765) 1099511627776 := root129_rup_cert (1268883117765 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G032082P03LogPositive.lo = N3.frac (19826298715) (17179869184) := rfl
  have hBridge122 : q11EdgeS000G032082P03LogPositive.hi = N3.frac (1268883117765) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1268883117760 : Int) * 17179869184 = (19826298715 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G032082P03LogY * q11EdgeS000G032082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G032082P03LogY) * q11EdgeS000G032082P03LogP6) / ((1 : Rat) - (q11EdgeS000G032082P03LogY ^ 2))))) + ((q11EdgeS000G032082P03LogK : Rat) * L2.lo))) = q11EdgeS000G032082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1268883117765 : Int) * 1099511627776 = (1268883117765 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G032082P03LogY * q11EdgeS000G032082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G032082P03LogY) * q11EdgeS000G032082P03LogP6) / ((1 : Rat) - (q11EdgeS000G032082P03LogY ^ 2))))) + ((q11EdgeS000G032082P03LogUp - q11EdgeS000G032082P03LogDown) / q11EdgeS000G032082P03LogDown)) + ((q11EdgeS000G032082P03LogK : Rat) * L2.hi))) = q11EdgeS000G032082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G032082P03LogValue : QI := ⟨((19826298715 : Rat) / 17179869184), ((1268883117765 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G032082P03LogValue_exact : logI q11EdgeS000G032082P03LogArgument = q11EdgeS000G032082P03LogValue := by
  refine q11LogI082_exact q11EdgeS000G032082P03LogArgument q11EdgeS000G032082P03LogK q11EdgeS000G032082P03LogPositive q11EdgeS000G032082P03LogValue q11EdgeS000G032082P03LogK_exact q11EdgeS000G032082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G032082P03LogArgument = N3.frac (1155032512039460526632592560472681) (364250310946457399460342025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (364250310946457399460342025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 364250310946457399460342024999999 rfl
  have hInt7 : (0 : Int) * 364250310946457399460342025000000 < (1155032512039460526632592560472681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1155032512039460526632592560472680 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G032082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G032082P03LogPositive.lo = N3.frac (19826298715) (17179869184) := rfl
  have hBridge10 : q11EdgeS000G032082P03LogPositive.hi = N3.frac (1268883117765) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G032082P03LogValue.lo = N3.frac (19826298715) (17179869184) := rfl
  have hBridge12 : q11EdgeS000G032082P03LogValue.hi = N3.frac (1268883117765) (1099511627776) := rfl
  have hInt13 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (19826298715 : Int) * 17179869184 = (19826298715 : Int) * 17179869184 := rfl
  have hBridge16 : q11EdgeS000G032082P03LogPositive.lo = q11EdgeS000G032082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1268883117765 : Int) * 1099511627776 = (1268883117765 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G032082P03LogPositive.hi = q11EdgeS000G032082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G032082P03AtanMagnitude : Rat := ((11322772461503153 : Rat) / 363000781250000)
def q11EdgeS000G032082P03AtanReduced : Rat := ((363000781250000 : Rat) / 11322772461503153)
def q11EdgeS000G032082P03AtanRatio : Rat := ((363000781250000 : Rat) / 11322772461503153)
def q11EdgeS000G032082P03AtanDown : Rat := ((35249633535 : Rat) / 1099511627776)
def q11EdgeS000G032082P03AtanUp : Rat := ((137693881 : Rat) / 4294967296)
def q11EdgeS000G032082P03AtanIndex : Nat := 0
theorem q11EdgeS000G032082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G032082P03AtanArgument = q11EdgeS000G032082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS000G032082P03AtanArgument = N3.frac (11322772461503153) (363000781250000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (363000781250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 363000781249999 rfl
  have hInt5 : (0 : Int) * 363000781250000 ≤ (11322772461503153 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11322772461503153 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G032082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G032082P03AtanMagnitude = N3.frac (11322772461503153) (363000781250000) := rfl
  have hInt8 : (363000781250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (363000781250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (11322772461503153 : Int) * 363000781250000 = (11322772461503153 : Int) * 363000781250000 := rfl
  have hBridge11 : q11EdgeS000G032082P03AtanArgument = q11EdgeS000G032082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G032082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS000G032082P03AtanMagnitude = q11EdgeS000G032082P03AtanReduced := by
  have hBridge1 : q11EdgeS000G032082P03AtanMagnitude = N3.frac (11322772461503153) (363000781250000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (363000781250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 363000781249999 rfl
  have hInt5 : (1 : Int) * 363000781250000 < (11322772461503153 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10959771680253152 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G032082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (363000781250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (11322772461503153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (11322772461503153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 363000781250000 * (11322772461503153 : Int) = (363000781250000 : Int) * 1 * (11322772461503153 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G032082P03AtanMagnitude) = N3.frac (363000781250000) (11322772461503153) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G032082P03AtanReduced = N3.frac (363000781250000) (11322772461503153) := rfl
  have hInt14 : (11322772461503153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11322772461503153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (363000781250000 : Int) * 11322772461503153 = (363000781250000 : Int) * 11322772461503153 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G032082P03AtanMagnitude) = q11EdgeS000G032082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G032082P03AtanIndex_exact : atIdx q11EdgeS000G032082P03AtanReduced = q11EdgeS000G032082P03AtanIndex := by
  have hBridge1 : q11EdgeS000G032082P03AtanReduced = N3.frac (363000781250000) (11322772461503153) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (11322772461503153 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11322772461503152 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (363000781250000 : Int) * 8 < (1 : Int) * 11322772461503153 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8418766211503152 rfl
  have hBridge13 : q11EdgeS000G032082P03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G032082P03AtanIndex]
theorem q11EdgeS000G032082P03AtanRatio_exact : (q11EdgeS000G032082P03AtanReduced - (q11EdgeS000G032082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS000G032082P03AtanReduced * ((q11EdgeS000G032082P03AtanIndex : Rat) / 4)) = q11EdgeS000G032082P03AtanRatio := by
  have hBridge1 : q11EdgeS000G032082P03AtanReduced = N3.frac (363000781250000) (11322772461503153) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G032082P03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G032082P03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G032082P03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G032082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (11322772461503153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11322772461503153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((363000781250000 : Int) * 1 - (0 : Int) * 11322772461503153) * (11322772461503153 : Int) = (363000781250000 : Int) * 11322772461503153 * 1 := rfl
  have hBridge16 : (q11EdgeS000G032082P03AtanReduced - ((q11EdgeS000G032082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (363000781250000) (11322772461503153) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (11322772461503153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (363000781250000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 11322772461503153 * 1 := rfl
  have hBridge22 : (q11EdgeS000G032082P03AtanReduced * ((q11EdgeS000G032082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G032082P03AtanReduced * ((q11EdgeS000G032082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (11322772461503153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11322772461503153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (363000781250000 : Int) * 1 * (11322772461503153 : Int) = (363000781250000 : Int) * 11322772461503153 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G032082P03AtanReduced - ((q11EdgeS000G032082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G032082P03AtanReduced * ((q11EdgeS000G032082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (363000781250000) (11322772461503153) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G032082P03AtanRatio = N3.frac (363000781250000) (11322772461503153) := rfl
  have hInt35 : (11322772461503153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (11322772461503153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (363000781250000 : Int) * 11322772461503153 = (363000781250000 : Int) * 11322772461503153 := rfl
  have hBridge38 : ((q11EdgeS000G032082P03AtanReduced - ((q11EdgeS000G032082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G032082P03AtanReduced * ((q11EdgeS000G032082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G032082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G032082P03AtanDown_exact : rdn q11EdgeS000G032082P03AtanRatio = q11EdgeS000G032082P03AtanDown := by
  have hBridge1 : q11EdgeS000G032082P03AtanRatio = N3.frac (363000781250000) (11322772461503153) := rfl
  have hInt2 : 0 < (11322772461503153 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (35249633535 : Int) * 11322772461503153 ≤ (363000781250000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7971161502964145 rfl
  have hInt4 : (363000781250000 : Int) * 1099511627776 < ((35249633535 : Int)+1) * 11322772461503153 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3351610958539007 rfl
  have hBridge5 : (rdn q11EdgeS000G032082P03AtanRatio) = N3.frac (35249633535) 1099511627776 := root129_rdn_cert (35249633535 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G032082P03AtanDown = N3.frac (35249633535) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (35249633535 : Int) * 1099511627776 = (35249633535 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G032082P03AtanRatio) = q11EdgeS000G032082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G032082P03AtanUp_exact : rup q11EdgeS000G032082P03AtanRatio = q11EdgeS000G032082P03AtanUp := by
  have hBridge1 : q11EdgeS000G032082P03AtanRatio = N3.frac (363000781250000) (11322772461503153) := rfl
  have hInt2 : 0 < (11322772461503153 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((35249633536 : Int)-1) * 11322772461503153 < (363000781250000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7971161502964144 rfl
  have hInt4 : (363000781250000 : Int) * 1099511627776 ≤ (35249633536 : Int) * 11322772461503153 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3351610958539008 rfl
  have hBridge5 : (rup q11EdgeS000G032082P03AtanRatio) = N3.frac (35249633536) 1099511627776 := root129_rup_cert (35249633536 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G032082P03AtanUp = N3.frac (137693881) (4294967296) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (35249633536 : Int) * 4294967296 = (137693881 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G032082P03AtanRatio) = q11EdgeS000G032082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G032082P03AtanH0 : Rat := ((198765162173827335068284406532693414792710794457399758451696171599200532251166442185950353083445645347000750866585329309177 : Rat) / (77 * 2 ^ 400))
def q11EdgeS000G032082P03AtanH1 : Rat := ((164369649969583772605775509440252918792027242358459360732889745012131005164056505174091491549812757 : Rat) / (231 * 2 ^ 320))
def q11EdgeS000G032082P03AtanH2 : Rat := ((135947425448375922421590582571463791351367856880339199932363824911818342877 : Rat) / (385 * 2 ^ 240))
def q11EdgeS000G032082P03AtanH3 : Rat := ((16063677221425672389905735578025627294267380450311 : Rat) / (77 * 2 ^ 160))
def q11EdgeS000G032082P03AtanH4 : Rat := ((13287001185781754752401911 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G032082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G032082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G032082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G032082P03AtanP1 : Rat := ((1242536664351796596225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G032082P03AtanP2 : Rat := ((1543897362258489234283693831915495684250625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G032082P03AtanP3 : Rat := ((1918349078602200555810067654737466803503067580968047214828890625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G032082P03AtanP4 : Rat := ((2383619065188720737898806417660580746359054423273897358238684688670270067667812890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G032082P03AtanP5 : Rat := ((2961734082344940669926809638636639141106787663215077789601595700326624700454243320450421373912053212890625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G032082P03AtanP6 : Rat := ((3680063187373911846381307166584437957308545110222593650354946617041026031885916470399562562827379401744847317170997168212890625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G032082P03AtanH6_exact : hsum (-q11EdgeS000G032082P03AtanDown ^ 2) 6 0 = q11EdgeS000G032082P03AtanH6 := by
  have hBridge1 : q11EdgeS000G032082P03AtanDown = N3.frac (35249633535) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35249633535 : Int) * (35249633535 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1242536664351796596225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G032082P03AtanDown * q11EdgeS000G032082P03AtanDown) = N3.frac (1242536664351796596225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P03AtanDown ^ 2) = (q11EdgeS000G032082P03AtanDown * q11EdgeS000G032082P03AtanDown) := pow_two q11EdgeS000G032082P03AtanDown
  have hBridge8 : (q11EdgeS000G032082P03AtanDown ^ 2) = N3.frac (1242536664351796596225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G032082P03AtanDown ^ 2)) = N3.frac (-1242536664351796596225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1242536664351796596225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G032082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G032082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G032082P03AtanH5_exact : hsum (-q11EdgeS000G032082P03AtanDown ^ 2) 5 1 = q11EdgeS000G032082P03AtanH5 := by
  have hBridge1 : q11EdgeS000G032082P03AtanDown = N3.frac (35249633535) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35249633535 : Int) * (35249633535 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1242536664351796596225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G032082P03AtanDown * q11EdgeS000G032082P03AtanDown) = N3.frac (1242536664351796596225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P03AtanDown ^ 2) = (q11EdgeS000G032082P03AtanDown * q11EdgeS000G032082P03AtanDown) := pow_two q11EdgeS000G032082P03AtanDown
  have hBridge8 : (q11EdgeS000G032082P03AtanDown ^ 2) = N3.frac (1242536664351796596225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G032082P03AtanDown ^ 2)) = N3.frac (-1242536664351796596225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1242536664351796596225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G032082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G032082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1242536664351796596225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G032082P03AtanDown ^ 2)) * q11EdgeS000G032082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G032082P03AtanDown ^ 2)) * q11EdgeS000G032082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G032082P03AtanDown ^ 2)) * q11EdgeS000G032082P03AtanH6)) = q11EdgeS000G032082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G032082P03AtanDown ^ 2) 5 0 q11EdgeS000G032082P03AtanH6 q11EdgeS000G032082P03AtanH5 q11EdgeS000G032082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ffe521d06cc7d271 : q11EdgeS000G032082P03AtanH4 = N3.frac (13287001185781754752401911) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G032082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082P03AtanH4_exact : hsum (-q11EdgeS000G032082P03AtanDown ^ 2) 4 2 = q11EdgeS000G032082P03AtanH4 := by
  have hBridge1 : q11EdgeS000G032082P03AtanDown = N3.frac (35249633535) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35249633535 : Int) * (35249633535 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1242536664351796596225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G032082P03AtanDown * q11EdgeS000G032082P03AtanDown) = N3.frac (1242536664351796596225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P03AtanDown ^ 2) = (q11EdgeS000G032082P03AtanDown * q11EdgeS000G032082P03AtanDown) := pow_two q11EdgeS000G032082P03AtanDown
  have hBridge8 : (q11EdgeS000G032082P03AtanDown ^ 2) = N3.frac (1242536664351796596225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G032082P03AtanDown ^ 2)) = N3.frac (-1242536664351796596225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1242536664351796596225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G032082P03AtanH4 = N3.frac (13287001185781754752401911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ffe521d06cc7d271
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G032082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1242536664351796596225 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1242536664351796596225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G032082P03AtanDown ^ 2)) * q11EdgeS000G032082P03AtanH5) = N3.frac (-1242536664351796596225) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1242536664351796596225 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13287001185781754752401911 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G032082P03AtanDown ^ 2)) * q11EdgeS000G032082P03AtanH5)) = N3.frac (13287001185781754752401911) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13287001185781754752401911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13287001185781754752401911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G032082P03AtanDown ^ 2)) * q11EdgeS000G032082P03AtanH5)) = q11EdgeS000G032082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G032082P03AtanDown ^ 2) 4 1 q11EdgeS000G032082P03AtanH5 q11EdgeS000G032082P03AtanH4 q11EdgeS000G032082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_7637e79e5ac8db93 : q11EdgeS000G032082P03AtanH3 = N3.frac (16063677221425672389905735578025627294267380450311) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G032082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082P03AtanH3_exact : hsum (-q11EdgeS000G032082P03AtanDown ^ 2) 3 3 = q11EdgeS000G032082P03AtanH3 := by
  have hBridge1 : q11EdgeS000G032082P03AtanDown = N3.frac (35249633535) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35249633535 : Int) * (35249633535 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1242536664351796596225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G032082P03AtanDown * q11EdgeS000G032082P03AtanDown) = N3.frac (1242536664351796596225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P03AtanDown ^ 2) = (q11EdgeS000G032082P03AtanDown * q11EdgeS000G032082P03AtanDown) := pow_two q11EdgeS000G032082P03AtanDown
  have hBridge8 : (q11EdgeS000G032082P03AtanDown ^ 2) = N3.frac (1242536664351796596225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G032082P03AtanDown ^ 2)) = N3.frac (-1242536664351796596225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1242536664351796596225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G032082P03AtanH3 = N3.frac (16063677221425672389905735578025627294267380450311) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7637e79e5ac8db93
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G032082P03AtanH4 = N3.frac (13287001185781754752401911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ffe521d06cc7d271
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1242536664351796596225 : Int) * (13287001185781754752401911 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-1834398459179958619256797407640845992553931775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G032082P03AtanDown ^ 2)) * q11EdgeS000G032082P03AtanH4) = N3.frac (-1834398459179958619256797407640845992553931775) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-1834398459179958619256797407640845992553931775 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16063677221425672389905735578025627294267380450311 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G032082P03AtanDown ^ 2)) * q11EdgeS000G032082P03AtanH4)) = N3.frac (16063677221425672389905735578025627294267380450311) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16063677221425672389905735578025627294267380450311 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16063677221425672389905735578025627294267380450311 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G032082P03AtanDown ^ 2)) * q11EdgeS000G032082P03AtanH4)) = q11EdgeS000G032082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G032082P03AtanDown ^ 2) 3 2 q11EdgeS000G032082P03AtanH4 q11EdgeS000G032082P03AtanH3 q11EdgeS000G032082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_3299a45cdc8d4b45 : q11EdgeS000G032082P03AtanH2 = N3.frac (135947425448375922421590582571463791351367856880339199932363824911818342877) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G032082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082P03AtanH2_exact : hsum (-q11EdgeS000G032082P03AtanDown ^ 2) 2 4 = q11EdgeS000G032082P03AtanH2 := by
  have hBridge1 : q11EdgeS000G032082P03AtanDown = N3.frac (35249633535) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35249633535 : Int) * (35249633535 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1242536664351796596225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G032082P03AtanDown * q11EdgeS000G032082P03AtanDown) = N3.frac (1242536664351796596225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P03AtanDown ^ 2) = (q11EdgeS000G032082P03AtanDown * q11EdgeS000G032082P03AtanDown) := pow_two q11EdgeS000G032082P03AtanDown
  have hBridge8 : (q11EdgeS000G032082P03AtanDown ^ 2) = N3.frac (1242536664351796596225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G032082P03AtanDown ^ 2)) = N3.frac (-1242536664351796596225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1242536664351796596225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G032082P03AtanH2 = N3.frac (135947425448375922421590582571463791351367856880339199932363824911818342877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3299a45cdc8d4b45
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G032082P03AtanH3 = N3.frac (16063677221425672389905735578025627294267380450311) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7637e79e5ac8db93
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1242536664351796596225 : Int) * (16063677221425672389905735578025627294267380450311 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-19959707911934191264664997148186873469680635816691968599970517542675975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G032082P03AtanDown ^ 2)) * q11EdgeS000G032082P03AtanH3) = N3.frac (-19959707911934191264664997148186873469680635816691968599970517542675975) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-19959707911934191264664997148186873469680635816691968599970517542675975 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135947425448375922421590582571463791351367856880339199932363824911818342877 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G032082P03AtanDown ^ 2)) * q11EdgeS000G032082P03AtanH3)) = N3.frac (135947425448375922421590582571463791351367856880339199932363824911818342877) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135947425448375922421590582571463791351367856880339199932363824911818342877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135947425448375922421590582571463791351367856880339199932363824911818342877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G032082P03AtanDown ^ 2)) * q11EdgeS000G032082P03AtanH3)) = q11EdgeS000G032082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G032082P03AtanDown ^ 2) 2 3 q11EdgeS000G032082P03AtanH3 q11EdgeS000G032082P03AtanH2 q11EdgeS000G032082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d9dd8bffcc5d8aa8 : q11EdgeS000G032082P03AtanH1 = N3.frac (164369649969583772605775509440252918792027242358459360732889745012131005164056505174091491549812757) (((231 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G032082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082P03AtanH1_exact : hsum (-q11EdgeS000G032082P03AtanDown ^ 2) 1 5 = q11EdgeS000G032082P03AtanH1 := by
  have hBridge1 : q11EdgeS000G032082P03AtanDown = N3.frac (35249633535) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35249633535 : Int) * (35249633535 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1242536664351796596225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G032082P03AtanDown * q11EdgeS000G032082P03AtanDown) = N3.frac (1242536664351796596225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P03AtanDown ^ 2) = (q11EdgeS000G032082P03AtanDown * q11EdgeS000G032082P03AtanDown) := pow_two q11EdgeS000G032082P03AtanDown
  have hBridge8 : (q11EdgeS000G032082P03AtanDown ^ 2) = N3.frac (1242536664351796596225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G032082P03AtanDown ^ 2)) = N3.frac (-1242536664351796596225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1242536664351796596225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G032082P03AtanH1 = N3.frac (164369649969583772605775509440252918792027242358459360732889745012131005164056505174091491549812757) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d9dd8bffcc5d8aa8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G032082P03AtanH2 = N3.frac (135947425448375922421590582571463791351367856880339199932363824911818342877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3299a45cdc8d4b45
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1242536664351796596225 : Int) * (135947425448375922421590582571463791351367856880339199932363824911818342877 : Int) * (((77 * 2 ^ 320 : Nat) : Int) : Int) = (-33783932108767912880387311600864677460335287667634184344152930059971240350939059225529714767865 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G032082P03AtanDown ^ 2)) * q11EdgeS000G032082P03AtanH2) = N3.frac (-33783932108767912880387311600864677460335287667634184344152930059971240350939059225529714767865) (((77 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 320 : Nat) : Int) + (-33783932108767912880387311600864677460335287667634184344152930059971240350939059225529714767865 : Int) * 3) * (((231 * 2 ^ 320 : Nat) : Int) : Int) = (164369649969583772605775509440252918792027242358459360732889745012131005164056505174091491549812757 : Int) * 3 * ((77 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G032082P03AtanDown ^ 2)) * q11EdgeS000G032082P03AtanH2)) = N3.frac (164369649969583772605775509440252918792027242358459360732889745012131005164056505174091491549812757) (((231 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (164369649969583772605775509440252918792027242358459360732889745012131005164056505174091491549812757 : Int) * ((231 * 2 ^ 320 : Nat) : Int) = (164369649969583772605775509440252918792027242358459360732889745012131005164056505174091491549812757 : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G032082P03AtanDown ^ 2)) * q11EdgeS000G032082P03AtanH2)) = q11EdgeS000G032082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G032082P03AtanDown ^ 2) 1 4 q11EdgeS000G032082P03AtanH2 q11EdgeS000G032082P03AtanH1 q11EdgeS000G032082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_fca14cc720fb05ad : q11EdgeS000G032082P03AtanH0 = N3.frac (198765162173827335068284406532693414792710794457399758451696171599200532251166442185950353083445645347000750866585329309177) (((77 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G032082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082P03AtanH0_exact : hsum (-q11EdgeS000G032082P03AtanDown ^ 2) 0 6 = q11EdgeS000G032082P03AtanH0 := by
  have hBridge1 : q11EdgeS000G032082P03AtanDown = N3.frac (35249633535) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35249633535 : Int) * (35249633535 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1242536664351796596225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G032082P03AtanDown * q11EdgeS000G032082P03AtanDown) = N3.frac (1242536664351796596225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P03AtanDown ^ 2) = (q11EdgeS000G032082P03AtanDown * q11EdgeS000G032082P03AtanDown) := pow_two q11EdgeS000G032082P03AtanDown
  have hBridge8 : (q11EdgeS000G032082P03AtanDown ^ 2) = N3.frac (1242536664351796596225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G032082P03AtanDown ^ 2)) = N3.frac (-1242536664351796596225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1242536664351796596225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G032082P03AtanH0 = N3.frac (198765162173827335068284406532693414792710794457399758451696171599200532251166442185950353083445645347000750866585329309177) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_fca14cc720fb05ad
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G032082P03AtanH1 = N3.frac (164369649969583772605775509440252918792027242358459360732889745012131005164056505174091491549812757) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d9dd8bffcc5d8aa8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1242536664351796596225 : Int) * (164369649969583772605775509440252918792027242358459360732889745012131005164056505174091491549812757 : Int) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (-68078438864626335221369711538499530676551590450452036264598854429334644130329800532339119124967673563793375316227680775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G032082P03AtanDown ^ 2)) * q11EdgeS000G032082P03AtanH1) = N3.frac (-68078438864626335221369711538499530676551590450452036264598854429334644130329800532339119124967673563793375316227680775) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 400 : Nat) : Int) + (-68078438864626335221369711538499530676551590450452036264598854429334644130329800532339119124967673563793375316227680775 : Int) * 1) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (198765162173827335068284406532693414792710794457399758451696171599200532251166442185950353083445645347000750866585329309177 : Int) * 1 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G032082P03AtanDown ^ 2)) * q11EdgeS000G032082P03AtanH1)) = N3.frac (198765162173827335068284406532693414792710794457399758451696171599200532251166442185950353083445645347000750866585329309177) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (198765162173827335068284406532693414792710794457399758451696171599200532251166442185950353083445645347000750866585329309177 : Int) * ((77 * 2 ^ 400 : Nat) : Int) = (198765162173827335068284406532693414792710794457399758451696171599200532251166442185950353083445645347000750866585329309177 : Int) * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G032082P03AtanDown ^ 2)) * q11EdgeS000G032082P03AtanH1)) = q11EdgeS000G032082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G032082P03AtanDown ^ 2) 0 5 q11EdgeS000G032082P03AtanH1 q11EdgeS000G032082P03AtanH0 q11EdgeS000G032082P03AtanH1_exact hBridge33
theorem q11EdgeS000G032082P03AtanP0_exact : (q11EdgeS000G032082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G032082P03AtanP0 := by
  have hBridge1 : q11EdgeS000G032082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G032082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_8bde169bc7b54dae : q11EdgeS000G032082P03AtanP1 = N3.frac (1242536664351796596225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G032082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082P03AtanP1_exact : (q11EdgeS000G032082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G032082P03AtanP1 := by
  have hBridge1 : q11EdgeS000G032082P03AtanP1 = N3.frac (1242536664351796596225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8bde169bc7b54dae
  have hBridge2 : q11EdgeS000G032082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G032082P03AtanDown = N3.frac (35249633535) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (35249633535 : Int) * (35249633535 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1242536664351796596225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G032082P03AtanDown * q11EdgeS000G032082P03AtanDown) = N3.frac (1242536664351796596225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082P03AtanDown ^ 2) = (q11EdgeS000G032082P03AtanDown * q11EdgeS000G032082P03AtanDown) := pow_two q11EdgeS000G032082P03AtanDown
  have hBridge10 : (q11EdgeS000G032082P03AtanDown ^ 2) = N3.frac (1242536664351796596225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1242536664351796596225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1242536664351796596225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G032082P03AtanP0 * (q11EdgeS000G032082P03AtanDown ^ 2)) = N3.frac (1242536664351796596225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1242536664351796596225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1242536664351796596225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G032082P03AtanP0 * (q11EdgeS000G032082P03AtanDown ^ 2)) = q11EdgeS000G032082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082P03AtanDown ^ 2) 0 q11EdgeS000G032082P03AtanP0 q11EdgeS000G032082P03AtanP1 q11EdgeS000G032082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_58157aa52267fa56 : q11EdgeS000G032082P03AtanP2 = N3.frac (1543897362258489234283693831915495684250625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G032082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082P03AtanP2_exact : (q11EdgeS000G032082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G032082P03AtanP2 := by
  have hBridge1 : q11EdgeS000G032082P03AtanP2 = N3.frac (1543897362258489234283693831915495684250625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_58157aa52267fa56
  have hBridge2 : q11EdgeS000G032082P03AtanP1 = N3.frac (1242536664351796596225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8bde169bc7b54dae
  have hBridge3 : q11EdgeS000G032082P03AtanDown = N3.frac (35249633535) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (35249633535 : Int) * (35249633535 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1242536664351796596225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G032082P03AtanDown * q11EdgeS000G032082P03AtanDown) = N3.frac (1242536664351796596225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082P03AtanDown ^ 2) = (q11EdgeS000G032082P03AtanDown * q11EdgeS000G032082P03AtanDown) := pow_two q11EdgeS000G032082P03AtanDown
  have hBridge10 : (q11EdgeS000G032082P03AtanDown ^ 2) = N3.frac (1242536664351796596225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1242536664351796596225 : Int) * (1242536664351796596225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (1543897362258489234283693831915495684250625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G032082P03AtanP1 * (q11EdgeS000G032082P03AtanDown ^ 2)) = N3.frac (1543897362258489234283693831915495684250625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1543897362258489234283693831915495684250625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (1543897362258489234283693831915495684250625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G032082P03AtanP1 * (q11EdgeS000G032082P03AtanDown ^ 2)) = q11EdgeS000G032082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082P03AtanDown ^ 2) 1 q11EdgeS000G032082P03AtanP1 q11EdgeS000G032082P03AtanP2 q11EdgeS000G032082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a554da02fc79eaba : q11EdgeS000G032082P03AtanP3 = N3.frac (1918349078602200555810067654737466803503067580968047214828890625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G032082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082P03AtanP3_exact : (q11EdgeS000G032082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G032082P03AtanP3 := by
  have hBridge1 : q11EdgeS000G032082P03AtanP3 = N3.frac (1918349078602200555810067654737466803503067580968047214828890625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a554da02fc79eaba
  have hBridge2 : q11EdgeS000G032082P03AtanP2 = N3.frac (1543897362258489234283693831915495684250625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_58157aa52267fa56
  have hBridge3 : q11EdgeS000G032082P03AtanDown = N3.frac (35249633535) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (35249633535 : Int) * (35249633535 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1242536664351796596225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G032082P03AtanDown * q11EdgeS000G032082P03AtanDown) = N3.frac (1242536664351796596225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082P03AtanDown ^ 2) = (q11EdgeS000G032082P03AtanDown * q11EdgeS000G032082P03AtanDown) := pow_two q11EdgeS000G032082P03AtanDown
  have hBridge10 : (q11EdgeS000G032082P03AtanDown ^ 2) = N3.frac (1242536664351796596225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1543897362258489234283693831915495684250625 : Int) * (1242536664351796596225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1918349078602200555810067654737466803503067580968047214828890625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G032082P03AtanP2 * (q11EdgeS000G032082P03AtanDown ^ 2)) = N3.frac (1918349078602200555810067654737466803503067580968047214828890625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1918349078602200555810067654737466803503067580968047214828890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1918349078602200555810067654737466803503067580968047214828890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G032082P03AtanP2 * (q11EdgeS000G032082P03AtanDown ^ 2)) = q11EdgeS000G032082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082P03AtanDown ^ 2) 2 q11EdgeS000G032082P03AtanP2 q11EdgeS000G032082P03AtanP3 q11EdgeS000G032082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_2f0651d5dc255b41 : q11EdgeS000G032082P03AtanP4 = N3.frac (2383619065188720737898806417660580746359054423273897358238684688670270067667812890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G032082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082P03AtanP4_exact : (q11EdgeS000G032082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G032082P03AtanP4 := by
  have hBridge1 : q11EdgeS000G032082P03AtanP4 = N3.frac (2383619065188720737898806417660580746359054423273897358238684688670270067667812890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2f0651d5dc255b41
  have hBridge2 : q11EdgeS000G032082P03AtanP3 = N3.frac (1918349078602200555810067654737466803503067580968047214828890625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a554da02fc79eaba
  have hBridge3 : q11EdgeS000G032082P03AtanDown = N3.frac (35249633535) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (35249633535 : Int) * (35249633535 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1242536664351796596225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G032082P03AtanDown * q11EdgeS000G032082P03AtanDown) = N3.frac (1242536664351796596225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082P03AtanDown ^ 2) = (q11EdgeS000G032082P03AtanDown * q11EdgeS000G032082P03AtanDown) := pow_two q11EdgeS000G032082P03AtanDown
  have hBridge10 : (q11EdgeS000G032082P03AtanDown ^ 2) = N3.frac (1242536664351796596225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1918349078602200555810067654737466803503067580968047214828890625 : Int) * (1242536664351796596225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (2383619065188720737898806417660580746359054423273897358238684688670270067667812890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G032082P03AtanP3 * (q11EdgeS000G032082P03AtanDown ^ 2)) = N3.frac (2383619065188720737898806417660580746359054423273897358238684688670270067667812890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2383619065188720737898806417660580746359054423273897358238684688670270067667812890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (2383619065188720737898806417660580746359054423273897358238684688670270067667812890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G032082P03AtanP3 * (q11EdgeS000G032082P03AtanDown ^ 2)) = q11EdgeS000G032082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082P03AtanDown ^ 2) 3 q11EdgeS000G032082P03AtanP3 q11EdgeS000G032082P03AtanP4 q11EdgeS000G032082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_5ef1912ac621f622 : q11EdgeS000G032082P03AtanP5 = N3.frac (2961734082344940669926809638636639141106787663215077789601595700326624700454243320450421373912053212890625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G032082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082P03AtanP5_exact : (q11EdgeS000G032082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G032082P03AtanP5 := by
  have hBridge1 : q11EdgeS000G032082P03AtanP5 = N3.frac (2961734082344940669926809638636639141106787663215077789601595700326624700454243320450421373912053212890625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5ef1912ac621f622
  have hBridge2 : q11EdgeS000G032082P03AtanP4 = N3.frac (2383619065188720737898806417660580746359054423273897358238684688670270067667812890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2f0651d5dc255b41
  have hBridge3 : q11EdgeS000G032082P03AtanDown = N3.frac (35249633535) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (35249633535 : Int) * (35249633535 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1242536664351796596225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G032082P03AtanDown * q11EdgeS000G032082P03AtanDown) = N3.frac (1242536664351796596225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082P03AtanDown ^ 2) = (q11EdgeS000G032082P03AtanDown * q11EdgeS000G032082P03AtanDown) := pow_two q11EdgeS000G032082P03AtanDown
  have hBridge10 : (q11EdgeS000G032082P03AtanDown ^ 2) = N3.frac (1242536664351796596225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2383619065188720737898806417660580746359054423273897358238684688670270067667812890625 : Int) * (1242536664351796596225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (2961734082344940669926809638636639141106787663215077789601595700326624700454243320450421373912053212890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G032082P03AtanP4 * (q11EdgeS000G032082P03AtanDown ^ 2)) = N3.frac (2961734082344940669926809638636639141106787663215077789601595700326624700454243320450421373912053212890625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2961734082344940669926809638636639141106787663215077789601595700326624700454243320450421373912053212890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (2961734082344940669926809638636639141106787663215077789601595700326624700454243320450421373912053212890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G032082P03AtanP4 * (q11EdgeS000G032082P03AtanDown ^ 2)) = q11EdgeS000G032082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082P03AtanDown ^ 2) 4 q11EdgeS000G032082P03AtanP4 q11EdgeS000G032082P03AtanP5 q11EdgeS000G032082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_bbe1cbc03a6aa57b : q11EdgeS000G032082P03AtanP6 = N3.frac (3680063187373911846381307166584437957308545110222593650354946617041026031885916470399562562827379401744847317170997168212890625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G032082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082P03AtanP6_exact : (q11EdgeS000G032082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G032082P03AtanP6 := by
  have hBridge1 : q11EdgeS000G032082P03AtanP6 = N3.frac (3680063187373911846381307166584437957308545110222593650354946617041026031885916470399562562827379401744847317170997168212890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_bbe1cbc03a6aa57b
  have hBridge2 : q11EdgeS000G032082P03AtanP5 = N3.frac (2961734082344940669926809638636639141106787663215077789601595700326624700454243320450421373912053212890625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5ef1912ac621f622
  have hBridge3 : q11EdgeS000G032082P03AtanDown = N3.frac (35249633535) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (35249633535 : Int) * (35249633535 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1242536664351796596225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G032082P03AtanDown * q11EdgeS000G032082P03AtanDown) = N3.frac (1242536664351796596225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082P03AtanDown ^ 2) = (q11EdgeS000G032082P03AtanDown * q11EdgeS000G032082P03AtanDown) := pow_two q11EdgeS000G032082P03AtanDown
  have hBridge10 : (q11EdgeS000G032082P03AtanDown ^ 2) = N3.frac (1242536664351796596225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2961734082344940669926809638636639141106787663215077789601595700326624700454243320450421373912053212890625 : Int) * (1242536664351796596225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (3680063187373911846381307166584437957308545110222593650354946617041026031885916470399562562827379401744847317170997168212890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G032082P03AtanP5 * (q11EdgeS000G032082P03AtanDown ^ 2)) = N3.frac (3680063187373911846381307166584437957308545110222593650354946617041026031885916470399562562827379401744847317170997168212890625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3680063187373911846381307166584437957308545110222593650354946617041026031885916470399562562827379401744847317170997168212890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (3680063187373911846381307166584437957308545110222593650354946617041026031885916470399562562827379401744847317170997168212890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G032082P03AtanP5 * (q11EdgeS000G032082P03AtanDown ^ 2)) = q11EdgeS000G032082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082P03AtanDown ^ 2) 5 q11EdgeS000G032082P03AtanP5 q11EdgeS000G032082P03AtanP6 q11EdgeS000G032082P03AtanP5_exact hBridge19
def q11EdgeS000G032082P03AtanSeries : QI := ⟨((110112818479700914336911530535826191931955730133191940214651039800067717777023498730604504847293783197783906593401121802710347932496731721434468732205548478285 : Rat) / (1001 * 2 ^ 520)), ((110112818482825784655754854085487633226046478803687364842335485191219575595251883643641449900427771805368071382583571316653540717755131864033616696517359788211 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS000G032082P03AtanShifted : QI := ⟨((110112818479700914336911530535826191931955730133191940214651039800067717777023498730604504847293783197783906593401121802710347932496731721434468732205548478285 : Rat) / (1001 * 2 ^ 520)), ((110112818482825784655754854085487633226046478803687364842335485191219575595251883643641449900427771805368071382583571316653540717755131864033616696517359788211 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS000G032082P03AtanPositive : QI := ⟨((504196000609704716955660474746447535681322474748503169601720800561111834099827750390144667427559579347999092065512312473707402051290002362684630704920451368188844112672906173 : Rat) / (95462799072265625 * 2 ^ 520)), ((504196000610002727813816915452141571412240687202364082988437758342880678666672502675114833335379958879670699110680019872863388532433532349050620937319543299633676581258732611 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS000G032082P03AtanValue : QI := ⟨((1691871261751 : Rat) / 1099511627776), ((1691871261753 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_c2f1e418bd939a8a : q11EdgeS000G032082P03AtanSeries.lo = N3.frac (110112818479700914336911530535826191931955730133191940214651039800067717777023498730604504847293783197783906593401121802710347932496731721434468732205548478285) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G032082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0f3544aa22bc3621 : q11EdgeS000G032082P03AtanSeries.hi = N3.frac (110112818482825784655754854085487633226046478803687364842335485191219575595251883643641449900427771805368071382583571316653540717755131864033616696517359788211) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G032082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082P03AtanSeries_exact : atser q11EdgeS000G032082P03AtanRatio = q11EdgeS000G032082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G032082P03AtanRatio q11EdgeS000G032082P03AtanDown q11EdgeS000G032082P03AtanUp q11EdgeS000G032082P03AtanH0 q11EdgeS000G032082P03AtanP6 q11EdgeS000G032082P03AtanSeries
    q11EdgeS000G032082P03AtanDown_exact q11EdgeS000G032082P03AtanUp_exact q11EdgeS000G032082P03AtanH0_exact q11EdgeS000G032082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G032082P03AtanDown = N3.frac (35249633535) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G032082P03AtanUp = N3.frac (137693881) (4294967296) := rfl
  have hBridge6 : q11EdgeS000G032082P03AtanH0 = N3.frac (198765162173827335068284406532693414792710794457399758451696171599200532251166442185950353083445645347000750866585329309177) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_fca14cc720fb05ad
  have hBridge7 : q11EdgeS000G032082P03AtanP6 = N3.frac (3680063187373911846381307166584437957308545110222593650354946617041026031885916470399562562827379401744847317170997168212890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_bbe1cbc03a6aa57b
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (35249633535 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35249633535 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G032082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (35249633535 : Int) * (198765162173827335068284406532693414792710794457399758451696171599200532251166442185950353083445645347000750866585329309177 : Int) * (((77 * 2 ^ 440 : Nat) : Int) : Int) = (7006399126152257529522679531432402867950803493862050654419809048034293660830565663344514271895316273573354379416966534955783962450695 : Int) * 1099511627776 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G032082P03AtanDown * q11EdgeS000G032082P03AtanH0) = N3.frac (7006399126152257529522679531432402867950803493862050654419809048034293660830565663344514271895316273573354379416966534955783962450695) (((77 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (35249633535 : Int) * (3680063187373911846381307166584437957308545110222593650354946617041026031885916470399562562827379401744847317170997168212890625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (129720878740574431604336293496370635629070190059362608452229790925184153684373780509205255363970537375913407504805563110027145394287109375 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G032082P03AtanDown * q11EdgeS000G032082P03AtanP6) = N3.frac (129720878740574431604336293496370635629070190059362608452229790925184153684373780509205255363970537375913407504805563110027145394287109375) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (129720878740574431604336293496370635629070190059362608452229790925184153684373780509205255363970537375913407504805563110027145394287109375 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (129720878740574431604336293496370635629070190059362608452229790925184153684373780509205255363970537375913407504805563110027145394287109375 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G032082P03AtanDown * q11EdgeS000G032082P03AtanP6) / (13 : Rat)) = N3.frac (129720878740574431604336293496370635629070190059362608452229790925184153684373780509205255363970537375913407504805563110027145394287109375) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : ((7006399126152257529522679531432402867950803493862050654419809048034293660830565663344514271895316273573354379416966534955783962450695 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (129720878740574431604336293496370635629070190059362608452229790925184153684373780509205255363970537375913407504805563110027145394287109375 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (110112818479700914336911530535826191931955730133191940214651039800067717777023498730604504847293783197783906593401121802710347932496731721434468732205548478285 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G032082P03AtanDown * q11EdgeS000G032082P03AtanH0) - ((q11EdgeS000G032082P03AtanDown * q11EdgeS000G032082P03AtanP6) / (13 : Rat))) = N3.frac (110112818479700914336911530535826191931955730133191940214651039800067717777023498730604504847293783197783906593401121802710347932496731721434468732205548478285) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt37 : ((7006399126152257529522679531432402867950803493862050654419809048034293660830565663344514271895316273573354379416966534955783962450695 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (129720878740574431604336293496370635629070190059362608452229790925184153684373780509205255363970537375913407504805563110027145394287109375 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (110112818479700914356888545861874654399023519331633018101527849069209559478666886533082864514687345396201515919452584558601012688236788440378649122925763322035 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G032082P03AtanDown * q11EdgeS000G032082P03AtanH0) + ((q11EdgeS000G032082P03AtanDown * q11EdgeS000G032082P03AtanP6) / (13 : Rat))) = N3.frac (110112818479700914356888545861874654399023519331633018101527849069209559478666886533082864514687345396201515919452584558601012688236788440378649122925763322035) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((137693881 : Int) * 1099511627776 - (35249633535 : Int) * 4294967296) * (1099511627776 : Int) = (1 : Int) * 4294967296 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G032082P03AtanUp - q11EdgeS000G032082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt47 : ((110112818479700914356888545861874654399023519331633018101527849069209559478666886533082864514687345396201515919452584558601012688236788440378649122925763322035 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 520 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (110112818482825784655754854085487633226046478803687364842335485191219575595251883643641449900427771805368071382583571316653540717755131864033616696517359788211 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G032082P03AtanDown * q11EdgeS000G032082P03AtanH0) + ((q11EdgeS000G032082P03AtanDown * q11EdgeS000G032082P03AtanP6) / (13 : Rat))) + (q11EdgeS000G032082P03AtanUp - q11EdgeS000G032082P03AtanDown)) = N3.frac (110112818482825784655754854085487633226046478803687364842335485191219575595251883643641449900427771805368071382583571316653540717755131864033616696517359788211) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G032082P03AtanSeries.lo = N3.frac (110112818479700914336911530535826191931955730133191940214651039800067717777023498730604504847293783197783906593401121802710347932496731721434468732205548478285) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c2f1e418bd939a8a
  have hBridge52 : q11EdgeS000G032082P03AtanSeries.hi = N3.frac (110112818482825784655754854085487633226046478803687364842335485191219575595251883643641449900427771805368071382583571316653540717755131864033616696517359788211) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0f3544aa22bc3621
  have hInt53 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt54 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (110112818479700914336911530535826191931955730133191940214651039800067717777023498730604504847293783197783906593401121802710347932496731721434468732205548478285 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (110112818479700914336911530535826191931955730133191940214651039800067717777023498730604504847293783197783906593401121802710347932496731721434468732205548478285 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G032082P03AtanDown * q11EdgeS000G032082P03AtanH0) - ((q11EdgeS000G032082P03AtanDown * q11EdgeS000G032082P03AtanP6) / (13 : Rat))) = q11EdgeS000G032082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt58 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (110112818482825784655754854085487633226046478803687364842335485191219575595251883643641449900427771805368071382583571316653540717755131864033616696517359788211 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (110112818482825784655754854085487633226046478803687364842335485191219575595251883643641449900427771805368071382583571316653540717755131864033616696517359788211 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G032082P03AtanDown * q11EdgeS000G032082P03AtanH0) + ((q11EdgeS000G032082P03AtanDown * q11EdgeS000G032082P03AtanP6) / (13 : Rat))) + (q11EdgeS000G032082P03AtanUp - q11EdgeS000G032082P03AtanDown)) = q11EdgeS000G032082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_49b9ea711c5fcd1c : q11EdgeS000G032082P03AtanShifted.lo = N3.frac (110112818479700914336911530535826191931955730133191940214651039800067717777023498730604504847293783197783906593401121802710347932496731721434468732205548478285) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G032082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_add4194210ab4f72 : q11EdgeS000G032082P03AtanShifted.hi = N3.frac (110112818482825784655754854085487633226046478803687364842335485191219575595251883643641449900427771805368071382583571316653540717755131864033616696517359788211) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G032082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082P03AtanShifted_exact : atanS q11EdgeS000G032082P03AtanReduced = q11EdgeS000G032082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G032082P03AtanReduced q11EdgeS000G032082P03AtanRatio q11EdgeS000G032082P03AtanIndex q11EdgeS000G032082P03AtanSeries q11EdgeS000G032082P03AtanShifted
    q11EdgeS000G032082P03AtanIndex_exact q11EdgeS000G032082P03AtanRatio_exact q11EdgeS000G032082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G032082P03AtanSeries.lo = N3.frac (110112818479700914336911530535826191931955730133191940214651039800067717777023498730604504847293783197783906593401121802710347932496731721434468732205548478285) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c2f1e418bd939a8a
  have hBridge5 : q11EdgeS000G032082P03AtanSeries.hi = N3.frac (110112818482825784655754854085487633226046478803687364842335485191219575595251883643641449900427771805368071382583571316653540717755131864033616696517359788211) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0f3544aa22bc3621
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt8 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt9 : ((0 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (110112818479700914336911530535826191931955730133191940214651039800067717777023498730604504847293783197783906593401121802710347932496731721434468732205548478285 : Int) * 1) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (110112818479700914336911530535826191931955730133191940214651039800067717777023498730604504847293783197783906593401121802710347932496731721434468732205548478285 : Int) * 1 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G032082P03AtanSeries.lo) = N3.frac (110112818479700914336911530535826191931955730133191940214651039800067717777023498730604504847293783197783906593401121802710347932496731721434468732205548478285) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt13 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt14 : ((0 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (110112818482825784655754854085487633226046478803687364842335485191219575595251883643641449900427771805368071382583571316653540717755131864033616696517359788211 : Int) * 1) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (110112818482825784655754854085487633226046478803687364842335485191219575595251883643641449900427771805368071382583571316653540717755131864033616696517359788211 : Int) * 1 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G032082P03AtanSeries.hi) = N3.frac (110112818482825784655754854085487633226046478803687364842335485191219575595251883643641449900427771805368071382583571316653540717755131864033616696517359788211) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G032082P03AtanShifted.lo = N3.frac (110112818479700914336911530535826191931955730133191940214651039800067717777023498730604504847293783197783906593401121802710347932496731721434468732205548478285) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_49b9ea711c5fcd1c
  have hBridge17 : q11EdgeS000G032082P03AtanShifted.hi = N3.frac (110112818482825784655754854085487633226046478803687364842335485191219575595251883643641449900427771805368071382583571316653540717755131864033616696517359788211) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_add4194210ab4f72
  have hInt18 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt19 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt20 : (110112818479700914336911530535826191931955730133191940214651039800067717777023498730604504847293783197783906593401121802710347932496731721434468732205548478285 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (110112818479700914336911530535826191931955730133191940214651039800067717777023498730604504847293783197783906593401121802710347932496731721434468732205548478285 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G032082P03AtanSeries.lo) = q11EdgeS000G032082P03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt23 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt24 : (110112818482825784655754854085487633226046478803687364842335485191219575595251883643641449900427771805368071382583571316653540717755131864033616696517359788211 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (110112818482825784655754854085487633226046478803687364842335485191219575595251883643641449900427771805368071382583571316653540717755131864033616696517359788211 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G032082P03AtanSeries.hi) = q11EdgeS000G032082P03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G032082P03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_7fc9938b9fcbc959 : q11EdgeS000G032082P03AtanPositive.lo = N3.frac (504196000609704716955660474746447535681322474748503169601720800561111834099827750390144667427559579347999092065512312473707402051290002362684630704920451368188844112672906173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G032082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8c07cbaab5d88ba5 : q11EdgeS000G032082P03AtanPositive.hi = N3.frac (504196000610002727813816915452141571412240687202364082988437758342880678666672502675114833335379958879670699110680019872863388532433532349050620937319543299633676581258732611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G032082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082P03AtanPositive_exact : atanP q11EdgeS000G032082P03AtanMagnitude = q11EdgeS000G032082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G032082P03AtanMagnitude q11EdgeS000G032082P03AtanReduced q11EdgeS000G032082P03AtanShifted q11EdgeS000G032082P03AtanPositive
    q11EdgeS000G032082P03AtanReduced_exact q11EdgeS000G032082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G032082P03AtanMagnitude = N3.frac (11322772461503153) (363000781250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (363000781250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 363000781249999 rfl
  have hInt7 : (1 : Int) * 363000781250000 < (11322772461503153 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10959771680253152 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G032082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G032082P03AtanShifted.lo = N3.frac (110112818479700914336911530535826191931955730133191940214651039800067717777023498730604504847293783197783906593401121802710347932496731721434468732205548478285) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_49b9ea711c5fcd1c
  have hBridge24 : q11EdgeS000G032082P03AtanShifted.hi = N3.frac (110112818482825784655754854085487633226046478803687364842335485191219575595251883643641449900427771805368071382583571316653540717755131864033616696517359788211) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_add4194210ab4f72
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) - (110112818482825784655754854085487633226046478803687364842335485191219575595251883643641449900427771805368071382583571316653540717755131864033616696517359788211 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (504196000609704716955660474746447535681322474748503169601720800561111834099827750390144667427559579347999092065512312473707402051290002362684630704920451368188844112672906173 : Int) * 100000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G032082P03AtanShifted.hi) = N3.frac (504196000609704716955660474746447535681322474748503169601720800561111834099827750390144667427559579347999092065512312473707402051290002362684630704920451368188844112672906173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) - (110112818479700914336911530535826191931955730133191940214651039800067717777023498730604504847293783197783906593401121802710347932496731721434468732205548478285 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (504196000610002727813816915452141571412240687202364082988437758342880678666672502675114833335379958879670699110680019872863388532433532349050620937319543299633676581258732611 : Int) * 200000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G032082P03AtanShifted.lo) = N3.frac (504196000610002727813816915452141571412240687202364082988437758342880678666672502675114833335379958879670699110680019872863388532433532349050620937319543299633676581258732611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G032082P03AtanPositive.lo = N3.frac (504196000609704716955660474746447535681322474748503169601720800561111834099827750390144667427559579347999092065512312473707402051290002362684630704920451368188844112672906173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7fc9938b9fcbc959
  have hBridge46 : q11EdgeS000G032082P03AtanPositive.hi = N3.frac (504196000610002727813816915452141571412240687202364082988437758342880678666672502675114833335379958879670699110680019872863388532433532349050620937319543299633676581258732611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8c07cbaab5d88ba5
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (504196000609704716955660474746447535681322474748503169601720800561111834099827750390144667427559579347999092065512312473707402051290002362684630704920451368188844112672906173 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (504196000609704716955660474746447535681322474748503169601720800561111834099827750390144667427559579347999092065512312473707402051290002362684630704920451368188844112672906173 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G032082P03AtanShifted.hi) = q11EdgeS000G032082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (504196000610002727813816915452141571412240687202364082988437758342880678666672502675114833335379958879670699110680019872863388532433532349050620937319543299633676581258732611 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (504196000610002727813816915452141571412240687202364082988437758342880678666672502675114833335379958879670699110680019872863388532433532349050620937319543299633676581258732611 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G032082P03AtanShifted.lo) = q11EdgeS000G032082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G032082P03AtanValue_exact : atanI q11EdgeS000G032082P03AtanArgument = q11EdgeS000G032082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G032082P03AtanArgument q11EdgeS000G032082P03AtanMagnitude q11EdgeS000G032082P03AtanPositive q11EdgeS000G032082P03AtanValue
    q11EdgeS000G032082P03AtanMagnitude_exact q11EdgeS000G032082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G032082P03AtanArgument = N3.frac (11322772461503153) (363000781250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (363000781250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 363000781249999 rfl
  have hInt7 : (0 : Int) * 363000781250000 ≤ (11322772461503153 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11322772461503153 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G032082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G032082P03AtanPositive.lo = N3.frac (504196000609704716955660474746447535681322474748503169601720800561111834099827750390144667427559579347999092065512312473707402051290002362684630704920451368188844112672906173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7fc9938b9fcbc959
  have hBridge10 : q11EdgeS000G032082P03AtanPositive.hi = N3.frac (504196000610002727813816915452141571412240687202364082988437758342880678666672502675114833335379958879670699110680019872863388532433532349050620937319543299633676581258732611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8c07cbaab5d88ba5
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1691871261751 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (504196000609704716955660474746447535681322474748503169601720800561111834099827750390144667427559579347999092065512312473707402051290002362684630704920451368188844112672906173 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 215165039293595878930754538313823908485630175443089072081322309390615807539447142004791813197553444833232557997678097058656562775456036768161003399948957688901416527748661248 rfl
  have hInt13 : (504196000609704716955660474746447535681322474748503169601720800561111834099827750390144667427559579347999092065512312473707402051290002362684630704920451368188844112672906173 : Int) * 1099511627776 < ((1691871261751 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 112501360556807922257565750338618766651255693365821713345955156555807185480660780939023523044269561297571199083490666049366084604787091076477182211747579911098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS000G032082P03AtanPositive.lo) = N3.frac (1691871261751) 1099511627776 := root129_rdn_cert (1691871261751 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1691871261753 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (504196000610002727813816915452141571412240687202364082988437758342880678666672502675114833335379958879670699110680019872863388532433532349050620937319543299633676581258732611 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 215165043189702844518509627977970939617552480365489513869377309698400039650381755965342744050091647216604318272587398367806900595149916234764920995427967167319828135344603135 rfl
  have hInt17 : (504196000610002727813816915452141571412240687202364082988437758342880678666672502675114833335379958879670699110680019872863388532433532349050620937319543299633676581258732611 : Int) * 1099511627776 ≤ (1691871261753 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 112501356660700956669810660674471735519333388443421271557900156248022953369726166978472592191731358914199438808581364740215746785093211609873264616268570432680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS000G032082P03AtanPositive.hi) = N3.frac (1691871261753) 1099511627776 := root129_rup_cert (1691871261753 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G032082P03AtanValue.lo = N3.frac (1691871261751) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G032082P03AtanValue.hi = N3.frac (1691871261753) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1691871261751 : Int) * 1099511627776 = (1691871261751 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G032082P03AtanPositive.lo) = q11EdgeS000G032082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1691871261753 : Int) * 1099511627776 = (1691871261753 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G032082P03AtanPositive.hi) = q11EdgeS000G032082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G032082P03 : EV := ⟨⟨((-731199646823 : Rat) / 1099511627776), ((-731199646817 : Rat) / 1099511627776)⟩, ⟨((19826298715 : Rat) / 34359738368), ((1268883117765 : Rat) / 2199023255552)⟩, ⟨((1691871261751 : Rat) / 1099511627776), ((1691871261753 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G032082P03AtU_exact : edge q11EdgeS000G032082P03U q11EdgeS000G032082Y = q11EdgeS000G032082P03 := by
  refine q11Edge082_exact q11EdgeS000G032082P03U q11EdgeS000G032082Y q11EdgeS000G032082P03LogArgument q11EdgeS000G032082P03AtanArgument q11EdgeS000G032082P03LogValue q11EdgeS000G032082P03AtanValue q11EdgeS000G032082P03
    q11EdgeS000G032082P03LogArgument_exact q11EdgeS000G032082P03AtanArgument_exact q11EdgeS000G032082P03LogValue_exact q11EdgeS000G032082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G032082P03U = N3.frac (33968317384509459) (19085342830205000) := rfl
  have hBridge5 : q11EdgeS000G032082Y = N3.frac (217800468750) (3817068566041) := rfl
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
  have hInt17 : 0 < (19085342830205000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19085342830204999 rfl
  have hInt18 : (0 : Int) * 19085342830205000 ≤ (33968317384509459 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33968317384509459 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G032082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (3817068566041 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3817068566040 rfl
  have hInt22 : (0 : Int) * 3817068566041 ≤ (217800468750 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 217800468750 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G032082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G032082P03LogValue.lo = N3.frac (19826298715) (17179869184) := rfl
  have hBridge25 : q11EdgeS000G032082P03LogValue.hi = N3.frac (1268883117765) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (19826298715 : Int) * (34359738368 : Int) = (19826298715 : Int) * 2 * 17179869184 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082P03LogValue.lo) = N3.frac (19826298715) (34359738368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1268883117765 : Int) * (2199023255552 : Int) = (1268883117765 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082P03LogValue.hi) = N3.frac (1268883117765) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G032082P03AtanValue.lo = N3.frac (1691871261751) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G032082P03AtanValue.hi = N3.frac (1691871261753) (1099511627776) := rfl
  have hInt38 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((19826298715 : Int) * 1 - (1 : Int) * 34359738368) * (34359738368 : Int) = (-14533439653 : Int) * 34359738368 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082P03LogValue.lo) - (1 : Rat)) = N3.frac (-14533439653) (34359738368) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (19085342830205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (655767386309428447805440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (33968317384509459 : Int) * (-14533439653 : Int) * (655767386309428447805440000 : Int) = (-493676490821719019384177727 : Int) * 19085342830205000 * 34359738368 := rfl
  have hBridge47 : (q11EdgeS000G032082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082P03LogValue.lo) - (1 : Rat))) = N3.frac (-493676490821719019384177727) (655767386309428447805440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (3817068566041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2098455636190171032977408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (217800468750 : Int) * (1691871261751 : Int) * (2098455636190171032977408 : Int) = (184245176937010872890625 : Int) * 3817068566041 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G032082Y * q11EdgeS000G032082P03AtanValue.lo) = N3.frac (184245176937010872890625) (2098455636190171032977408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (655767386309428447805440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2098455636190171032977408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1311534772618856895610880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-493676490821719019384177727 : Int) * 2098455636190171032977408 + (184245176937010872890625 : Int) * 655767386309428447805440000) * (1311534772618856895610880000 : Int) = (-872199746057806243211714829 : Int) * 655767386309428447805440000 * 2098455636190171032977408 := rfl
  have hBridge57 : ((q11EdgeS000G032082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G032082Y * q11EdgeS000G032082P03AtanValue.lo)) = N3.frac (-872199746057806243211714829) (1311534772618856895610880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1268883117765 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-930140137787 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082P03LogValue.hi) - (1 : Rat)) = N3.frac (-930140137787) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (19085342830205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (41969112723803420659548160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (33968317384509459 : Int) * (-930140137787 : Int) * (41969112723803420659548160000 : Int) = (-31595295412420175653664827233 : Int) * 19085342830205000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G032082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082P03LogValue.hi) - (1 : Rat))) = N3.frac (-31595295412420175653664827233) (41969112723803420659548160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (3817068566041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2098455636190171032977408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (217800468750 : Int) * (1691871261753 : Int) * (2098455636190171032977408 : Int) = (184245176937228673359375 : Int) * 3817068566041 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G032082Y * q11EdgeS000G032082P03AtanValue.hi) = N3.frac (184245176937228673359375) (2098455636190171032977408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (41969112723803420659548160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2098455636190171032977408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (41969112723803420659548160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-31595295412420175653664827233 : Int) * 2098455636190171032977408 + (184245176937228673359375 : Int) * 41969112723803420659548160000) * (41969112723803420659548160000 : Int) = (-27910391873675602186477327233 : Int) * 41969112723803420659548160000 * 2098455636190171032977408 := rfl
  have hBridge77 : ((q11EdgeS000G032082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G032082Y * q11EdgeS000G032082P03AtanValue.hi)) = N3.frac (-27910391873675602186477327233) (41969112723803420659548160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1311534772618856895610880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-731199646823 : Int) * 1311534772618856895610880000 ≤ (-872199746057806243211714829 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1159391395325713010126749696 rfl
  have hInt80 : (-872199746057806243211714829 : Int) * 1099511627776 < ((-731199646823 : Int)+1) * 1311534772618856895610880000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 152143377293143885484130303 rfl
  have hBridge81 : (rdn ((q11EdgeS000G032082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G032082Y * q11EdgeS000G032082P03AtanValue.lo))) = N3.frac (-731199646823) 1099511627776 := root129_rdn_cert (-731199646823 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (41969112723803420659548160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-731199646817 : Int)-1) * 41969112723803420659548160000 < (-27910391873675602186477327233 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18787243691188450188110856191 rfl
  have hInt84 : (-27910391873675602186477327233 : Int) * 1099511627776 ≤ (-731199646817 : Int) * 41969112723803420659548160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23181869032614970471437303808 rfl
  have hBridge85 : (rup ((q11EdgeS000G032082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G032082Y * q11EdgeS000G032082P03AtanValue.hi))) = N3.frac (-731199646817) 1099511627776 := root129_rup_cert (-731199646817 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G032082P03.g.lo = N3.frac (-731199646823) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-731199646823 : Int) * 1099511627776 = (-731199646823 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G032082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G032082Y * q11EdgeS000G032082P03AtanValue.lo))) = q11EdgeS000G032082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G032082P03.g.hi = N3.frac (-731199646817) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-731199646817 : Int) * 1099511627776 = (-731199646817 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G032082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G032082Y * q11EdgeS000G032082P03AtanValue.hi))) = q11EdgeS000G032082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G032082P03.l.lo = N3.frac (19826298715) (34359738368) := rfl
  have hInt97 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (19826298715 : Int) * 34359738368 = (19826298715 : Int) * 34359738368 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082P03LogValue.lo) = q11EdgeS000G032082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G032082P03.l.hi = N3.frac (1268883117765) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1268883117765 : Int) * 2199023255552 = (1268883117765 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082P03LogValue.hi) = q11EdgeS000G032082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G032082P03.a.lo = N3.frac (1691871261751) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1691871261751 : Int) * 1099511627776 = (1691871261751 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G032082P03AtanValue.lo = q11EdgeS000G032082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G032082P03.a.hi = N3.frac (1691871261753) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1691871261753 : Int) * 1099511627776 = (1691871261753 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G032082P03AtanValue.hi = q11EdgeS000G032082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G032082P03_exact : edge (q11EdgeS000G032082X - pinnedEdge 3) q11EdgeS000G032082Y = q11EdgeS000G032082P03 := by
  rw [q11EdgeS000G032082P03U_exact]
  exact q11EdgeS000G032082P03AtU_exact

end Li2Lean.P0.Q11Data
end
