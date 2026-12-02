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
def q11EdgeS000G032082P05U : Rat := ((29196981676958209 : Rat) / 19085342830205000)
def q11EdgeS000G032082P05LogArgument : Rat := ((853649665149326383370537232487681 : Rat) / 364250310946457399460342025000000)
def q11EdgeS000G032082P05AtanArgument : Rat := ((29196981676958209 : Rat) / 1089002343750000)
theorem q11EdgeS000G032082P05U_exact : q11EdgeS000G032082X - pinnedEdge 5 = q11EdgeS000G032082P05U := by
  have hBridge1 : q11EdgeS000G032082X = N3.frac (5737082081673448) (2385667853775625) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (2385667853775625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19085342830205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((5737082081673448 : Int) * 32 - (28 : Int) * 2385667853775625) * (19085342830205000 : Int) = (29196981676958209 : Int) * 2385667853775625 * 32 := rfl
  have hBridge7 : (q11EdgeS000G032082X - pinnedEdge 5) = N3.frac (29196981676958209) (19085342830205000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G032082P05U = N3.frac (29196981676958209) (19085342830205000) := rfl
  have hInt9 : (19085342830205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19085342830205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (29196981676958209 : Int) * 19085342830205000 = (29196981676958209 : Int) * 19085342830205000 := rfl
  have hBridge12 : (q11EdgeS000G032082X - pinnedEdge 5) = q11EdgeS000G032082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G032082P05LogArgument_exact : q11EdgeS000G032082P05U ^ 2 + q11EdgeS000G032082Y ^ 2 = q11EdgeS000G032082P05LogArgument := by
  have hBridge1 : q11EdgeS000G032082P05U = N3.frac (29196981676958209) (19085342830205000) := rfl
  have hInt2 : (19085342830205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (19085342830205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (364250310946457399460342025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29196981676958209 : Int) * (29196981676958209 : Int) * (364250310946457399460342025000000 : Int) = (852463739044633390206474732487681 : Int) * 19085342830205000 * 19085342830205000 := rfl
  have hBridge6 : (q11EdgeS000G032082P05U * q11EdgeS000G032082P05U) = N3.frac (852463739044633390206474732487681) (364250310946457399460342025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P05U ^ 2) = (q11EdgeS000G032082P05U * q11EdgeS000G032082P05U) := pow_two q11EdgeS000G032082P05U
  have hBridge8 : (q11EdgeS000G032082P05U ^ 2) = N3.frac (852463739044633390206474732487681) (364250310946457399460342025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((852463739044633390206474732487681 : Int) * 14570012437858295978413681 + (47437044187719726562500 : Int) * 364250310946457399460342025000000) * (364250310946457399460342025000000 : Int) = (853649665149326383370537232487681 : Int) * 364250310946457399460342025000000 * 14570012437858295978413681 := rfl
  have hBridge21 : ((q11EdgeS000G032082P05U ^ 2) + (q11EdgeS000G032082Y ^ 2)) = N3.frac (853649665149326383370537232487681) (364250310946457399460342025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G032082P05LogArgument = N3.frac (853649665149326383370537232487681) (364250310946457399460342025000000) := rfl
  have hInt23 : (364250310946457399460342025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (364250310946457399460342025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (853649665149326383370537232487681 : Int) * 364250310946457399460342025000000 = (853649665149326383370537232487681 : Int) * 364250310946457399460342025000000 := rfl
  have hBridge26 : ((q11EdgeS000G032082P05U ^ 2) + (q11EdgeS000G032082Y ^ 2)) = q11EdgeS000G032082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G032082P05AtanArgument_exact : q11EdgeS000G032082P05U / q11EdgeS000G032082Y = q11EdgeS000G032082P05AtanArgument := by
  have hBridge1 : q11EdgeS000G032082P05U = N3.frac (29196981676958209) (19085342830205000) := rfl
  have hBridge2 : q11EdgeS000G032082Y = N3.frac (217800468750) (3817068566041) := rfl
  have hInt3 : (19085342830205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3817068566041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1089002343750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (217800468750 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29196981676958209 : Int) * 3817068566041 * (1089002343750000 : Int) = (29196981676958209 : Int) * 19085342830205000 * (217800468750 : Int) := rfl
  have hBridge8 : (q11EdgeS000G032082P05U / q11EdgeS000G032082Y) = N3.frac (29196981676958209) (1089002343750000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G032082P05AtanArgument = N3.frac (29196981676958209) (1089002343750000) := rfl
  have hInt10 : (1089002343750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1089002343750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (29196981676958209 : Int) * 1089002343750000 = (29196981676958209 : Int) * 1089002343750000 := rfl
  have hBridge13 : (q11EdgeS000G032082P05U / q11EdgeS000G032082Y) = q11EdgeS000G032082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G032082P05LogK : Int := 1
def q11EdgeS000G032082P05LogDown : Rat := ((644198305857 : Rat) / 549755813888)
def q11EdgeS000G032082P05LogUp : Rat := ((1288396611715 : Rat) / 1099511627776)
def q11EdgeS000G032082P05LogY : Rat := ((94442491969 : Rat) / 1193954119745)
theorem q11EdgeS000G032082P05LogK_exact : logRed q11EdgeS000G032082P05LogArgument = q11EdgeS000G032082P05LogK := by
  have hBridge1 : q11EdgeS000G032082P05LogArgument = N3.frac (853649665149326383370537232487681) (364250310946457399460342025000000) := rfl
  have hInt2 : (364250310946457399460342025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-2611705554297414354276424577279 : Int) * 853649665149326383370537232487681 + (6120740339525321568640783171440 : Int) * 364250310946457399460342025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G032082P05LogArgument.num = (853649665149326383370537232487681 : Int) ∧ q11EdgeS000G032082P05LogArgument.den = (364250310946457399460342025000000 : Nat) := N3.canonical hInt2 (-2611705554297414354276424577279) (6120740339525321568640783171440) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 109 ≤ 853649665149326383370537232487681 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (853649665149326383370537232487681 : Nat) < 2 ^ (109 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 853649665149326383370537232487681 = 109 := N3.log2 hInt5 hInt6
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
  have hInt21 : (853649665149326383370537232487681 : Int) * 1 * (728500621892914798920684050000000 : Int) = (853649665149326383370537232487681 : Int) * 364250310946457399460342025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G032082P05LogArgument / pow2z (1 : Int)) = N3.frac (853649665149326383370537232487681) (728500621892914798920684050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (728500621892914798920684050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 728500621892914798920684049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (853649665149326383370537232487681 : Int) * 3 ≤ (4 : Int) * 728500621892914798920684050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 353053492123680045571124502536957 rfl
  have hBridge42 : (q11EdgeS000G032082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (728500621892914798920684050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 728500621892914798920684049999999 rfl
  have hInt45 : (2 : Int) * 728500621892914798920684050000000 ≤ (853649665149326383370537232487681 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1103947751662149552270243597463043 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G032082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (109 : Int) - 108 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G032082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G032082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 853649665149326383370537232487681 : Int) - (Nat.log2 364250310946457399460342025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G032082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS000G032082P05LogDown_exact : rdn (q11EdgeS000G032082P05LogArgument / pow2z q11EdgeS000G032082P05LogK) = q11EdgeS000G032082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G032082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G032082P05LogK]
  have hBridge8 : pow2z q11EdgeS000G032082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082P05LogArgument = N3.frac (853649665149326383370537232487681) (364250310946457399460342025000000) := rfl
  have hInt10 : (364250310946457399460342025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (728500621892914798920684050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (853649665149326383370537232487681 : Int) * 1 * (728500621892914798920684050000000 : Int) = (853649665149326383370537232487681 : Int) * 364250310946457399460342025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G032082P05LogArgument / pow2z q11EdgeS000G032082P05LogK) = N3.frac (853649665149326383370537232487681) (728500621892914798920684050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (728500621892914798920684050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1288396611714 : Int) * 728500621892914798920684050000000 ≤ (853649665149326383370537232487681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 399914016945455601021324477427456 rfl
  have hInt18 : (853649665149326383370537232487681 : Int) * 1099511627776 < ((1288396611714 : Int)+1) * 728500621892914798920684050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 328586604947459197899359572572543 rfl
  have hBridge19 : (rdn (q11EdgeS000G032082P05LogArgument / pow2z q11EdgeS000G032082P05LogK)) = N3.frac (1288396611714) 1099511627776 := root129_rdn_cert (1288396611714 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G032082P05LogDown = N3.frac (644198305857) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1288396611714 : Int) * 549755813888 = (644198305857 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G032082P05LogArgument / pow2z q11EdgeS000G032082P05LogK)) = q11EdgeS000G032082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G032082P05LogUp_exact : rup (q11EdgeS000G032082P05LogArgument / pow2z q11EdgeS000G032082P05LogK) = q11EdgeS000G032082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G032082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G032082P05LogK]
  have hBridge8 : pow2z q11EdgeS000G032082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082P05LogArgument = N3.frac (853649665149326383370537232487681) (364250310946457399460342025000000) := rfl
  have hInt10 : (364250310946457399460342025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (728500621892914798920684050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (853649665149326383370537232487681 : Int) * 1 * (728500621892914798920684050000000 : Int) = (853649665149326383370537232487681 : Int) * 364250310946457399460342025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G032082P05LogArgument / pow2z q11EdgeS000G032082P05LogK) = N3.frac (853649665149326383370537232487681) (728500621892914798920684050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (728500621892914798920684050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1288396611715 : Int)-1) * 728500621892914798920684050000000 < (853649665149326383370537232487681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399914016945455601021324477427455 rfl
  have hInt18 : (853649665149326383370537232487681 : Int) * 1099511627776 ≤ (1288396611715 : Int) * 728500621892914798920684050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 328586604947459197899359572572544 rfl
  have hBridge19 : (rup (q11EdgeS000G032082P05LogArgument / pow2z q11EdgeS000G032082P05LogK)) = N3.frac (1288396611715) 1099511627776 := root129_rup_cert (1288396611715 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G032082P05LogUp = N3.frac (1288396611715) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1288396611715 : Int) * 1099511627776 = (1288396611715 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G032082P05LogArgument / pow2z q11EdgeS000G032082P05LogK)) = q11EdgeS000G032082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G032082P05LogY_exact : logCoordinate q11EdgeS000G032082P05LogDown = q11EdgeS000G032082P05LogY := by
  have hBridge1 : q11EdgeS000G032082P05LogDown = N3.frac (644198305857) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((644198305857 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (94442491969 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G032082P05LogDown - (1 : Rat)) = N3.frac (94442491969) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((644198305857 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1193954119745 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G032082P05LogDown + (1 : Rat)) = N3.frac (1193954119745) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1193954119745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1193954119745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (94442491969 : Int) * 549755813888 * (1193954119745 : Int) = (94442491969 : Int) * 549755813888 * (1193954119745 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G032082P05LogDown - (1 : Rat)) / (q11EdgeS000G032082P05LogDown + (1 : Rat))) = N3.frac (94442491969) (1193954119745) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G032082P05LogDown = ((q11EdgeS000G032082P05LogDown - (1 : Rat)) / (q11EdgeS000G032082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G032082P05LogDown = N3.frac (94442491969) (1193954119745) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G032082P05LogY = N3.frac (94442491969) (1193954119745) := rfl
  have hInt23 : (1193954119745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1193954119745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (94442491969 : Int) * 1193954119745 = (94442491969 : Int) * 1193954119745 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G032082P05LogDown = q11EdgeS000G032082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G032082P05LogH0 : Rat := ((584009381852852469492869977319892823829370605997462798494588468951849385729749157068786325430846708747436400901776517528484 : Rat) / 582789312357692497674070053499537438232511132594859863531781596367689791524953789305668484130879550627924761776631826171875)
def q11EdgeS000G032082P05LogH1 : Rat := ((136788533332015751134280870245378687651214911508594477667361033918444485804712334202410813176898369 : Rat) / 408823923556812266769399181014366043817218037187400830550841806796376971683784081880046508476171875)
def q11EdgeS000G032082P05LogH2 : Rat := ((57615204115299978018438727472695992398027561710565444605151682924329455904 : Rat) / 286788032876286434157983165124168339348218175518855509030744341859942171875)
def q11EdgeS000G032082P05LogH3 : Rat := ((202164490486079940663228097507591032515750350704623 : Rat) / 1408263062490135862790286784894564977537470597683125)
def q11EdgeS000G032082P05LogH4 : Rat := ((15761065299220467452987924 : Rat) / 141127117565549722087637475)
def q11EdgeS000G032082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G032082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G032082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G032082P05LogP1 : Rat := ((8919384289314629496961 : Rat) / 1425526440056057798865025)
def q11EdgeS000G032082P05LogP2 : Rat := ((79555416100472638305198825011815931908235521 : Rat) / 2032125631298897348903732734335591598178168250625)
def q11EdgeS000G032082P05LogP3 : Rat := ((709585328496443776121984733255960468326765607256543139785341751681 : Rat) / 2896848816932186203615991566910791306547658338574298071017619614746890625)
def q11EdgeS000G032082P05LogP4 : Rat := ((6329064230919341084070006021059748976796079885354107509835389911785708320661863606141441 : Rat) / 4129534581381942088579789707215818624416343809973745763139816230266434057411960423030772812890625)
def q11EdgeS000G032082P05LogP5 : Rat := ((56451356067325149186694250508222254558833050478910632800648423152545163817908431904237766996197524012045660801 : Rat) / 5886760730885782804788586398985226648813243763584443065977591882501917086110644336420893779099793440686108704814462890625)
def q11EdgeS000G032082P05LogP6 : Rat := ((503511338417406023672610632767101732944127023161770355688512387016777384491486875026146559599517570367891868678766200251381466325761 : Rat) / 8391733068161406857342011296755016037047981797400318203739174327965561538361478887791398983812061571797336183232677829194797595583283105712890625)
theorem q11EdgeS000G032082P05LogH6_exact : hsum (q11EdgeS000G032082P05LogY ^ 2) 6 0 = q11EdgeS000G032082P05LogH6 := by
  have hBridge1 : q11EdgeS000G032082P05LogY = N3.frac (94442491969) (1193954119745) := rfl
  have hInt2 : (1193954119745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1193954119745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1425526440056057798865025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (94442491969 : Int) * (94442491969 : Int) * (1425526440056057798865025 : Int) = (8919384289314629496961 : Int) * 1193954119745 * 1193954119745 := rfl
  have hBridge6 : (q11EdgeS000G032082P05LogY * q11EdgeS000G032082P05LogY) = N3.frac (8919384289314629496961) (1425526440056057798865025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P05LogY ^ 2) = (q11EdgeS000G032082P05LogY * q11EdgeS000G032082P05LogY) := pow_two q11EdgeS000G032082P05LogY
  have hBridge8 : (q11EdgeS000G032082P05LogY ^ 2) = N3.frac (8919384289314629496961) (1425526440056057798865025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G032082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G032082P05LogH5_exact : hsum (q11EdgeS000G032082P05LogY ^ 2) 5 1 = q11EdgeS000G032082P05LogH5 := by
  have hBridge1 : q11EdgeS000G032082P05LogY = N3.frac (94442491969) (1193954119745) := rfl
  have hInt2 : (1193954119745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1193954119745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1425526440056057798865025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (94442491969 : Int) * (94442491969 : Int) * (1425526440056057798865025 : Int) = (8919384289314629496961 : Int) * 1193954119745 * 1193954119745 := rfl
  have hBridge6 : (q11EdgeS000G032082P05LogY * q11EdgeS000G032082P05LogY) = N3.frac (8919384289314629496961) (1425526440056057798865025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P05LogY ^ 2) = (q11EdgeS000G032082P05LogY * q11EdgeS000G032082P05LogY) := pow_two q11EdgeS000G032082P05LogY
  have hBridge8 : (q11EdgeS000G032082P05LogY ^ 2) = N3.frac (8919384289314629496961) (1425526440056057798865025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G032082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1425526440056057798865025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8919384289314629496961 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1425526440056057798865025 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G032082P05LogY ^ 2) * q11EdgeS000G032082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G032082P05LogY ^ 2) * q11EdgeS000G032082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G032082P05LogY ^ 2) * q11EdgeS000G032082P05LogH6)) = q11EdgeS000G032082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G032082P05LogY ^ 2) 5 0 q11EdgeS000G032082P05LogH6 q11EdgeS000G032082P05LogH5 q11EdgeS000G032082P05LogH6_exact hBridge32
theorem q11EdgeS000G032082P05LogH4_exact : hsum (q11EdgeS000G032082P05LogY ^ 2) 4 2 = q11EdgeS000G032082P05LogH4 := by
  have hBridge1 : q11EdgeS000G032082P05LogY = N3.frac (94442491969) (1193954119745) := rfl
  have hInt2 : (1193954119745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1193954119745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1425526440056057798865025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (94442491969 : Int) * (94442491969 : Int) * (1425526440056057798865025 : Int) = (8919384289314629496961 : Int) * 1193954119745 * 1193954119745 := rfl
  have hBridge6 : (q11EdgeS000G032082P05LogY * q11EdgeS000G032082P05LogY) = N3.frac (8919384289314629496961) (1425526440056057798865025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P05LogY ^ 2) = (q11EdgeS000G032082P05LogY * q11EdgeS000G032082P05LogY) := pow_two q11EdgeS000G032082P05LogY
  have hBridge8 : (q11EdgeS000G032082P05LogY ^ 2) = N3.frac (8919384289314629496961) (1425526440056057798865025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082P05LogH4 = N3.frac (15761065299220467452987924) (141127117565549722087637475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G032082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1425526440056057798865025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15680790840616635787515275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8919384289314629496961 : Int) * (1 : Int) * (15680790840616635787515275 : Int) = (8919384289314629496961 : Int) * 1425526440056057798865025 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G032082P05LogY ^ 2) * q11EdgeS000G032082P05LogH5) = N3.frac (8919384289314629496961) (15680790840616635787515275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15680790840616635787515275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (141127117565549722087637475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15680790840616635787515275 + (8919384289314629496961 : Int) * 9) * (141127117565549722087637475 : Int) = (15761065299220467452987924 : Int) * 9 * 15680790840616635787515275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G032082P05LogY ^ 2) * q11EdgeS000G032082P05LogH5)) = N3.frac (15761065299220467452987924) (141127117565549722087637475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (141127117565549722087637475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (141127117565549722087637475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15761065299220467452987924 : Int) * 141127117565549722087637475 = (15761065299220467452987924 : Int) * 141127117565549722087637475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G032082P05LogY ^ 2) * q11EdgeS000G032082P05LogH5)) = q11EdgeS000G032082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G032082P05LogY ^ 2) 4 1 q11EdgeS000G032082P05LogH5 q11EdgeS000G032082P05LogH4 q11EdgeS000G032082P05LogH5_exact hBridge32
theorem q11EdgeS000G032082P05LogH3_exact : hsum (q11EdgeS000G032082P05LogY ^ 2) 3 3 = q11EdgeS000G032082P05LogH3 := by
  have hBridge1 : q11EdgeS000G032082P05LogY = N3.frac (94442491969) (1193954119745) := rfl
  have hInt2 : (1193954119745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1193954119745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1425526440056057798865025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (94442491969 : Int) * (94442491969 : Int) * (1425526440056057798865025 : Int) = (8919384289314629496961 : Int) * 1193954119745 * 1193954119745 := rfl
  have hBridge6 : (q11EdgeS000G032082P05LogY * q11EdgeS000G032082P05LogY) = N3.frac (8919384289314629496961) (1425526440056057798865025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P05LogY ^ 2) = (q11EdgeS000G032082P05LogY * q11EdgeS000G032082P05LogY) := pow_two q11EdgeS000G032082P05LogY
  have hBridge8 : (q11EdgeS000G032082P05LogY ^ 2) = N3.frac (8919384289314629496961) (1425526440056057798865025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082P05LogH3 = N3.frac (202164490486079940663228097507591032515750350704623) (1408263062490135862790286784894564977537470597683125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G032082P05LogH4 = N3.frac (15761065299220467452987924) (141127117565549722087637475) := rfl
  have hInt19 : (1425526440056057798865025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (141127117565549722087637475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (201180437498590837541469540699223568219638656811875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8919384289314629496961 : Int) * (15761065299220467452987924 : Int) * (201180437498590837541469540699223568219638656811875 : Int) = (140578998212729017394079544052494899444527698964 : Int) * 1425526440056057798865025 * 141127117565549722087637475 := rfl
  have hBridge23 : ((q11EdgeS000G032082P05LogY ^ 2) * q11EdgeS000G032082P05LogH4) = N3.frac (140578998212729017394079544052494899444527698964) (201180437498590837541469540699223568219638656811875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (201180437498590837541469540699223568219638656811875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1408263062490135862790286784894564977537470597683125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 201180437498590837541469540699223568219638656811875 + (140578998212729017394079544052494899444527698964 : Int) * 7) * (1408263062490135862790286784894564977537470597683125 : Int) = (202164490486079940663228097507591032515750350704623 : Int) * 7 * 201180437498590837541469540699223568219638656811875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G032082P05LogY ^ 2) * q11EdgeS000G032082P05LogH4)) = N3.frac (202164490486079940663228097507591032515750350704623) (1408263062490135862790286784894564977537470597683125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1408263062490135862790286784894564977537470597683125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1408263062490135862790286784894564977537470597683125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (202164490486079940663228097507591032515750350704623 : Int) * 1408263062490135862790286784894564977537470597683125 = (202164490486079940663228097507591032515750350704623 : Int) * 1408263062490135862790286784894564977537470597683125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G032082P05LogY ^ 2) * q11EdgeS000G032082P05LogH4)) = q11EdgeS000G032082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G032082P05LogY ^ 2) 3 2 q11EdgeS000G032082P05LogH4 q11EdgeS000G032082P05LogH3 q11EdgeS000G032082P05LogH4_exact hBridge32
theorem q11EdgeS000G032082P05LogH2_exact : hsum (q11EdgeS000G032082P05LogY ^ 2) 2 4 = q11EdgeS000G032082P05LogH2 := by
  have hBridge1 : q11EdgeS000G032082P05LogY = N3.frac (94442491969) (1193954119745) := rfl
  have hInt2 : (1193954119745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1193954119745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1425526440056057798865025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (94442491969 : Int) * (94442491969 : Int) * (1425526440056057798865025 : Int) = (8919384289314629496961 : Int) * 1193954119745 * 1193954119745 := rfl
  have hBridge6 : (q11EdgeS000G032082P05LogY * q11EdgeS000G032082P05LogY) = N3.frac (8919384289314629496961) (1425526440056057798865025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P05LogY ^ 2) = (q11EdgeS000G032082P05LogY * q11EdgeS000G032082P05LogY) := pow_two q11EdgeS000G032082P05LogY
  have hBridge8 : (q11EdgeS000G032082P05LogY ^ 2) = N3.frac (8919384289314629496961) (1425526440056057798865025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082P05LogH2 = N3.frac (57615204115299978018438727472695992398027561710565444605151682924329455904) (286788032876286434157983165124168339348218175518855509030744341859942171875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G032082P05LogH3 = N3.frac (202164490486079940663228097507591032515750350704623) (1408263062490135862790286784894564977537470597683125) := rfl
  have hInt19 : (1425526440056057798865025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1408263062490135862790286784894564977537470597683125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (286788032876286434157983165124168339348218175518855509030744341859942171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8919384289314629496961 : Int) * (202164490486079940663228097507591032515750350704623 : Int) * (286788032876286434157983165124168339348218175518855509030744341859942171875 : Int) = (257597540042691186842094447862324528383926606794342799002814552341021529 : Int) * 1425526440056057798865025 * 1408263062490135862790286784894564977537470597683125 := rfl
  have hBridge23 : ((q11EdgeS000G032082P05LogY ^ 2) * q11EdgeS000G032082P05LogH3) = N3.frac (257597540042691186842094447862324528383926606794342799002814552341021529) (286788032876286434157983165124168339348218175518855509030744341859942171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (286788032876286434157983165124168339348218175518855509030744341859942171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (286788032876286434157983165124168339348218175518855509030744341859942171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 286788032876286434157983165124168339348218175518855509030744341859942171875 + (257597540042691186842094447862324528383926606794342799002814552341021529 : Int) * 5) * (286788032876286434157983165124168339348218175518855509030744341859942171875 : Int) = (57615204115299978018438727472695992398027561710565444605151682924329455904 : Int) * 5 * 286788032876286434157983165124168339348218175518855509030744341859942171875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G032082P05LogY ^ 2) * q11EdgeS000G032082P05LogH3)) = N3.frac (57615204115299978018438727472695992398027561710565444605151682924329455904) (286788032876286434157983165124168339348218175518855509030744341859942171875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (286788032876286434157983165124168339348218175518855509030744341859942171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (286788032876286434157983165124168339348218175518855509030744341859942171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (57615204115299978018438727472695992398027561710565444605151682924329455904 : Int) * 286788032876286434157983165124168339348218175518855509030744341859942171875 = (57615204115299978018438727472695992398027561710565444605151682924329455904 : Int) * 286788032876286434157983165124168339348218175518855509030744341859942171875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G032082P05LogY ^ 2) * q11EdgeS000G032082P05LogH3)) = q11EdgeS000G032082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G032082P05LogY ^ 2) 2 3 q11EdgeS000G032082P05LogH3 q11EdgeS000G032082P05LogH2 q11EdgeS000G032082P05LogH3_exact hBridge32
theorem q11EdgeS000G032082P05LogH1_exact : hsum (q11EdgeS000G032082P05LogY ^ 2) 1 5 = q11EdgeS000G032082P05LogH1 := by
  have hBridge1 : q11EdgeS000G032082P05LogY = N3.frac (94442491969) (1193954119745) := rfl
  have hInt2 : (1193954119745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1193954119745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1425526440056057798865025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (94442491969 : Int) * (94442491969 : Int) * (1425526440056057798865025 : Int) = (8919384289314629496961 : Int) * 1193954119745 * 1193954119745 := rfl
  have hBridge6 : (q11EdgeS000G032082P05LogY * q11EdgeS000G032082P05LogY) = N3.frac (8919384289314629496961) (1425526440056057798865025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P05LogY ^ 2) = (q11EdgeS000G032082P05LogY * q11EdgeS000G032082P05LogY) := pow_two q11EdgeS000G032082P05LogY
  have hBridge8 : (q11EdgeS000G032082P05LogY ^ 2) = N3.frac (8919384289314629496961) (1425526440056057798865025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082P05LogH1 = N3.frac (136788533332015751134280870245378687651214911508594477667361033918444485804712334202410813176898369) (408823923556812266769399181014366043817218037187400830550841806796376971683784081880046508476171875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G032082P05LogH2 = N3.frac (57615204115299978018438727472695992398027561710565444605151682924329455904) (286788032876286434157983165124168339348218175518855509030744341859942171875) := rfl
  have hInt19 : (1425526440056057798865025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (286788032876286434157983165124168339348218175518855509030744341859942171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (408823923556812266769399181014366043817218037187400830550841806796376971683784081880046508476171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8919384289314629496961 : Int) * (57615204115299978018438727472695992398027561710565444605151682924329455904 : Int) * (408823923556812266769399181014366043817218037187400830550841806796376971683784081880046508476171875 : Int) = (513892146411662211147809907256673045475565779460867483747098319652161910117640242395310351507744 : Int) * 1425526440056057798865025 * 286788032876286434157983165124168339348218175518855509030744341859942171875 := rfl
  have hBridge23 : ((q11EdgeS000G032082P05LogY ^ 2) * q11EdgeS000G032082P05LogH2) = N3.frac (513892146411662211147809907256673045475565779460867483747098319652161910117640242395310351507744) (408823923556812266769399181014366043817218037187400830550841806796376971683784081880046508476171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (408823923556812266769399181014366043817218037187400830550841806796376971683784081880046508476171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (408823923556812266769399181014366043817218037187400830550841806796376971683784081880046508476171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 408823923556812266769399181014366043817218037187400830550841806796376971683784081880046508476171875 + (513892146411662211147809907256673045475565779460867483747098319652161910117640242395310351507744 : Int) * 3) * (408823923556812266769399181014366043817218037187400830550841806796376971683784081880046508476171875 : Int) = (136788533332015751134280870245378687651214911508594477667361033918444485804712334202410813176898369 : Int) * 3 * 408823923556812266769399181014366043817218037187400830550841806796376971683784081880046508476171875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G032082P05LogY ^ 2) * q11EdgeS000G032082P05LogH2)) = N3.frac (136788533332015751134280870245378687651214911508594477667361033918444485804712334202410813176898369) (408823923556812266769399181014366043817218037187400830550841806796376971683784081880046508476171875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (408823923556812266769399181014366043817218037187400830550841806796376971683784081880046508476171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (408823923556812266769399181014366043817218037187400830550841806796376971683784081880046508476171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (136788533332015751134280870245378687651214911508594477667361033918444485804712334202410813176898369 : Int) * 408823923556812266769399181014366043817218037187400830550841806796376971683784081880046508476171875 = (136788533332015751134280870245378687651214911508594477667361033918444485804712334202410813176898369 : Int) * 408823923556812266769399181014366043817218037187400830550841806796376971683784081880046508476171875 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G032082P05LogY ^ 2) * q11EdgeS000G032082P05LogH2)) = q11EdgeS000G032082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G032082P05LogY ^ 2) 1 4 q11EdgeS000G032082P05LogH2 q11EdgeS000G032082P05LogH1 q11EdgeS000G032082P05LogH2_exact hBridge32
theorem q11EdgeS000G032082P05LogH0_exact : hsum (q11EdgeS000G032082P05LogY ^ 2) 0 6 = q11EdgeS000G032082P05LogH0 := by
  have hBridge1 : q11EdgeS000G032082P05LogY = N3.frac (94442491969) (1193954119745) := rfl
  have hInt2 : (1193954119745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1193954119745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1425526440056057798865025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (94442491969 : Int) * (94442491969 : Int) * (1425526440056057798865025 : Int) = (8919384289314629496961 : Int) * 1193954119745 * 1193954119745 := rfl
  have hBridge6 : (q11EdgeS000G032082P05LogY * q11EdgeS000G032082P05LogY) = N3.frac (8919384289314629496961) (1425526440056057798865025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P05LogY ^ 2) = (q11EdgeS000G032082P05LogY * q11EdgeS000G032082P05LogY) := pow_two q11EdgeS000G032082P05LogY
  have hBridge8 : (q11EdgeS000G032082P05LogY ^ 2) = N3.frac (8919384289314629496961) (1425526440056057798865025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082P05LogH0 = N3.frac (584009381852852469492869977319892823829370605997462798494588468951849385729749157068786325430846708747436400901776517528484) (582789312357692497674070053499537438232511132594859863531781596367689791524953789305668484130879550627924761776631826171875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G032082P05LogH1 = N3.frac (136788533332015751134280870245378687651214911508594477667361033918444485804712334202410813176898369) (408823923556812266769399181014366043817218037187400830550841806796376971683784081880046508476171875) := rfl
  have hInt19 : (1425526440056057798865025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (408823923556812266769399181014366043817218037187400830550841806796376971683784081880046508476171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (582789312357692497674070053499537438232511132594859863531781596367689791524953789305668484130879550627924761776631826171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8919384289314629496961 : Int) * (136788533332015751134280870245378687651214911508594477667361033918444485804712334202410813176898369 : Int) * (582789312357692497674070053499537438232511132594859863531781596367689791524953789305668484130879550627924761776631826171875 : Int) = (1220069495159971818799923820355385596859473402602934962806872584159594204795367763117841299967158119511639125144691356609 : Int) * 1425526440056057798865025 * 408823923556812266769399181014366043817218037187400830550841806796376971683784081880046508476171875 := rfl
  have hBridge23 : ((q11EdgeS000G032082P05LogY ^ 2) * q11EdgeS000G032082P05LogH1) = N3.frac (1220069495159971818799923820355385596859473402602934962806872584159594204795367763117841299967158119511639125144691356609) (582789312357692497674070053499537438232511132594859863531781596367689791524953789305668484130879550627924761776631826171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (582789312357692497674070053499537438232511132594859863531781596367689791524953789305668484130879550627924761776631826171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (582789312357692497674070053499537438232511132594859863531781596367689791524953789305668484130879550627924761776631826171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 582789312357692497674070053499537438232511132594859863531781596367689791524953789305668484130879550627924761776631826171875 + (1220069495159971818799923820355385596859473402602934962806872584159594204795367763117841299967158119511639125144691356609 : Int) * 1) * (582789312357692497674070053499537438232511132594859863531781596367689791524953789305668484130879550627924761776631826171875 : Int) = (584009381852852469492869977319892823829370605997462798494588468951849385729749157068786325430846708747436400901776517528484 : Int) * 1 * 582789312357692497674070053499537438232511132594859863531781596367689791524953789305668484130879550627924761776631826171875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G032082P05LogY ^ 2) * q11EdgeS000G032082P05LogH1)) = N3.frac (584009381852852469492869977319892823829370605997462798494588468951849385729749157068786325430846708747436400901776517528484) (582789312357692497674070053499537438232511132594859863531781596367689791524953789305668484130879550627924761776631826171875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (582789312357692497674070053499537438232511132594859863531781596367689791524953789305668484130879550627924761776631826171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (582789312357692497674070053499537438232511132594859863531781596367689791524953789305668484130879550627924761776631826171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (584009381852852469492869977319892823829370605997462798494588468951849385729749157068786325430846708747436400901776517528484 : Int) * 582789312357692497674070053499537438232511132594859863531781596367689791524953789305668484130879550627924761776631826171875 = (584009381852852469492869977319892823829370605997462798494588468951849385729749157068786325430846708747436400901776517528484 : Int) * 582789312357692497674070053499537438232511132594859863531781596367689791524953789305668484130879550627924761776631826171875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G032082P05LogY ^ 2) * q11EdgeS000G032082P05LogH1)) = q11EdgeS000G032082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G032082P05LogY ^ 2) 0 5 q11EdgeS000G032082P05LogH1 q11EdgeS000G032082P05LogH0 q11EdgeS000G032082P05LogH1_exact hBridge32
theorem q11EdgeS000G032082P05LogP0_exact : (q11EdgeS000G032082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G032082P05LogP0 := by
  have hBridge1 : q11EdgeS000G032082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G032082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G032082P05LogP1_exact : (q11EdgeS000G032082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G032082P05LogP1 := by
  have hBridge1 : q11EdgeS000G032082P05LogP1 = N3.frac (8919384289314629496961) (1425526440056057798865025) := rfl
  have hBridge2 : q11EdgeS000G032082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G032082P05LogY = N3.frac (94442491969) (1193954119745) := rfl
  have hInt4 : (1193954119745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1193954119745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1425526440056057798865025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (94442491969 : Int) * (94442491969 : Int) * (1425526440056057798865025 : Int) = (8919384289314629496961 : Int) * 1193954119745 * 1193954119745 := rfl
  have hBridge8 : (q11EdgeS000G032082P05LogY * q11EdgeS000G032082P05LogY) = N3.frac (8919384289314629496961) (1425526440056057798865025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082P05LogY ^ 2) = (q11EdgeS000G032082P05LogY * q11EdgeS000G032082P05LogY) := pow_two q11EdgeS000G032082P05LogY
  have hBridge10 : (q11EdgeS000G032082P05LogY ^ 2) = N3.frac (8919384289314629496961) (1425526440056057798865025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1425526440056057798865025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1425526440056057798865025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (8919384289314629496961 : Int) * (1425526440056057798865025 : Int) = (8919384289314629496961 : Int) * 1 * 1425526440056057798865025 := rfl
  have hBridge15 : (q11EdgeS000G032082P05LogP0 * (q11EdgeS000G032082P05LogY ^ 2)) = N3.frac (8919384289314629496961) (1425526440056057798865025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1425526440056057798865025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1425526440056057798865025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8919384289314629496961 : Int) * 1425526440056057798865025 = (8919384289314629496961 : Int) * 1425526440056057798865025 := rfl
  have hBridge19 : (q11EdgeS000G032082P05LogP0 * (q11EdgeS000G032082P05LogY ^ 2)) = q11EdgeS000G032082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082P05LogY ^ 2) 0 q11EdgeS000G032082P05LogP0 q11EdgeS000G032082P05LogP1 q11EdgeS000G032082P05LogP0_exact hBridge19
theorem q11EdgeS000G032082P05LogP2_exact : (q11EdgeS000G032082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G032082P05LogP2 := by
  have hBridge1 : q11EdgeS000G032082P05LogP2 = N3.frac (79555416100472638305198825011815931908235521) (2032125631298897348903732734335591598178168250625) := rfl
  have hBridge2 : q11EdgeS000G032082P05LogP1 = N3.frac (8919384289314629496961) (1425526440056057798865025) := rfl
  have hBridge3 : q11EdgeS000G032082P05LogY = N3.frac (94442491969) (1193954119745) := rfl
  have hInt4 : (1193954119745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1193954119745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1425526440056057798865025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (94442491969 : Int) * (94442491969 : Int) * (1425526440056057798865025 : Int) = (8919384289314629496961 : Int) * 1193954119745 * 1193954119745 := rfl
  have hBridge8 : (q11EdgeS000G032082P05LogY * q11EdgeS000G032082P05LogY) = N3.frac (8919384289314629496961) (1425526440056057798865025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082P05LogY ^ 2) = (q11EdgeS000G032082P05LogY * q11EdgeS000G032082P05LogY) := pow_two q11EdgeS000G032082P05LogY
  have hBridge10 : (q11EdgeS000G032082P05LogY ^ 2) = N3.frac (8919384289314629496961) (1425526440056057798865025) := hBridge9.trans hBridge8
  have hInt11 : (1425526440056057798865025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1425526440056057798865025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2032125631298897348903732734335591598178168250625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8919384289314629496961 : Int) * (8919384289314629496961 : Int) * (2032125631298897348903732734335591598178168250625 : Int) = (79555416100472638305198825011815931908235521 : Int) * 1425526440056057798865025 * 1425526440056057798865025 := rfl
  have hBridge15 : (q11EdgeS000G032082P05LogP1 * (q11EdgeS000G032082P05LogY ^ 2)) = N3.frac (79555416100472638305198825011815931908235521) (2032125631298897348903732734335591598178168250625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2032125631298897348903732734335591598178168250625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2032125631298897348903732734335591598178168250625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (79555416100472638305198825011815931908235521 : Int) * 2032125631298897348903732734335591598178168250625 = (79555416100472638305198825011815931908235521 : Int) * 2032125631298897348903732734335591598178168250625 := rfl
  have hBridge19 : (q11EdgeS000G032082P05LogP1 * (q11EdgeS000G032082P05LogY ^ 2)) = q11EdgeS000G032082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082P05LogY ^ 2) 1 q11EdgeS000G032082P05LogP1 q11EdgeS000G032082P05LogP2 q11EdgeS000G032082P05LogP1_exact hBridge19
theorem q11EdgeS000G032082P05LogP3_exact : (q11EdgeS000G032082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G032082P05LogP3 := by
  have hBridge1 : q11EdgeS000G032082P05LogP3 = N3.frac (709585328496443776121984733255960468326765607256543139785341751681) (2896848816932186203615991566910791306547658338574298071017619614746890625) := rfl
  have hBridge2 : q11EdgeS000G032082P05LogP2 = N3.frac (79555416100472638305198825011815931908235521) (2032125631298897348903732734335591598178168250625) := rfl
  have hBridge3 : q11EdgeS000G032082P05LogY = N3.frac (94442491969) (1193954119745) := rfl
  have hInt4 : (1193954119745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1193954119745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1425526440056057798865025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (94442491969 : Int) * (94442491969 : Int) * (1425526440056057798865025 : Int) = (8919384289314629496961 : Int) * 1193954119745 * 1193954119745 := rfl
  have hBridge8 : (q11EdgeS000G032082P05LogY * q11EdgeS000G032082P05LogY) = N3.frac (8919384289314629496961) (1425526440056057798865025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082P05LogY ^ 2) = (q11EdgeS000G032082P05LogY * q11EdgeS000G032082P05LogY) := pow_two q11EdgeS000G032082P05LogY
  have hBridge10 : (q11EdgeS000G032082P05LogY ^ 2) = N3.frac (8919384289314629496961) (1425526440056057798865025) := hBridge9.trans hBridge8
  have hInt11 : (2032125631298897348903732734335591598178168250625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1425526440056057798865025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2896848816932186203615991566910791306547658338574298071017619614746890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (79555416100472638305198825011815931908235521 : Int) * (8919384289314629496961 : Int) * (2896848816932186203615991566910791306547658338574298071017619614746890625 : Int) = (709585328496443776121984733255960468326765607256543139785341751681 : Int) * 2032125631298897348903732734335591598178168250625 * 1425526440056057798865025 := rfl
  have hBridge15 : (q11EdgeS000G032082P05LogP2 * (q11EdgeS000G032082P05LogY ^ 2)) = N3.frac (709585328496443776121984733255960468326765607256543139785341751681) (2896848816932186203615991566910791306547658338574298071017619614746890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2896848816932186203615991566910791306547658338574298071017619614746890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2896848816932186203615991566910791306547658338574298071017619614746890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (709585328496443776121984733255960468326765607256543139785341751681 : Int) * 2896848816932186203615991566910791306547658338574298071017619614746890625 = (709585328496443776121984733255960468326765607256543139785341751681 : Int) * 2896848816932186203615991566910791306547658338574298071017619614746890625 := rfl
  have hBridge19 : (q11EdgeS000G032082P05LogP2 * (q11EdgeS000G032082P05LogY ^ 2)) = q11EdgeS000G032082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082P05LogY ^ 2) 2 q11EdgeS000G032082P05LogP2 q11EdgeS000G032082P05LogP3 q11EdgeS000G032082P05LogP2_exact hBridge19
theorem q11EdgeS000G032082P05LogP4_exact : (q11EdgeS000G032082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G032082P05LogP4 := by
  have hBridge1 : q11EdgeS000G032082P05LogP4 = N3.frac (6329064230919341084070006021059748976796079885354107509835389911785708320661863606141441) (4129534581381942088579789707215818624416343809973745763139816230266434057411960423030772812890625) := rfl
  have hBridge2 : q11EdgeS000G032082P05LogP3 = N3.frac (709585328496443776121984733255960468326765607256543139785341751681) (2896848816932186203615991566910791306547658338574298071017619614746890625) := rfl
  have hBridge3 : q11EdgeS000G032082P05LogY = N3.frac (94442491969) (1193954119745) := rfl
  have hInt4 : (1193954119745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1193954119745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1425526440056057798865025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (94442491969 : Int) * (94442491969 : Int) * (1425526440056057798865025 : Int) = (8919384289314629496961 : Int) * 1193954119745 * 1193954119745 := rfl
  have hBridge8 : (q11EdgeS000G032082P05LogY * q11EdgeS000G032082P05LogY) = N3.frac (8919384289314629496961) (1425526440056057798865025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082P05LogY ^ 2) = (q11EdgeS000G032082P05LogY * q11EdgeS000G032082P05LogY) := pow_two q11EdgeS000G032082P05LogY
  have hBridge10 : (q11EdgeS000G032082P05LogY ^ 2) = N3.frac (8919384289314629496961) (1425526440056057798865025) := hBridge9.trans hBridge8
  have hInt11 : (2896848816932186203615991566910791306547658338574298071017619614746890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1425526440056057798865025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4129534581381942088579789707215818624416343809973745763139816230266434057411960423030772812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (709585328496443776121984733255960468326765607256543139785341751681 : Int) * (8919384289314629496961 : Int) * (4129534581381942088579789707215818624416343809973745763139816230266434057411960423030772812890625 : Int) = (6329064230919341084070006021059748976796079885354107509835389911785708320661863606141441 : Int) * 2896848816932186203615991566910791306547658338574298071017619614746890625 * 1425526440056057798865025 := rfl
  have hBridge15 : (q11EdgeS000G032082P05LogP3 * (q11EdgeS000G032082P05LogY ^ 2)) = N3.frac (6329064230919341084070006021059748976796079885354107509835389911785708320661863606141441) (4129534581381942088579789707215818624416343809973745763139816230266434057411960423030772812890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4129534581381942088579789707215818624416343809973745763139816230266434057411960423030772812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4129534581381942088579789707215818624416343809973745763139816230266434057411960423030772812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6329064230919341084070006021059748976796079885354107509835389911785708320661863606141441 : Int) * 4129534581381942088579789707215818624416343809973745763139816230266434057411960423030772812890625 = (6329064230919341084070006021059748976796079885354107509835389911785708320661863606141441 : Int) * 4129534581381942088579789707215818624416343809973745763139816230266434057411960423030772812890625 := rfl
  have hBridge19 : (q11EdgeS000G032082P05LogP3 * (q11EdgeS000G032082P05LogY ^ 2)) = q11EdgeS000G032082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082P05LogY ^ 2) 3 q11EdgeS000G032082P05LogP3 q11EdgeS000G032082P05LogP4 q11EdgeS000G032082P05LogP3_exact hBridge19
theorem q11EdgeS000G032082P05LogP5_exact : (q11EdgeS000G032082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G032082P05LogP5 := by
  have hBridge1 : q11EdgeS000G032082P05LogP5 = N3.frac (56451356067325149186694250508222254558833050478910632800648423152545163817908431904237766996197524012045660801) (5886760730885782804788586398985226648813243763584443065977591882501917086110644336420893779099793440686108704814462890625) := rfl
  have hBridge2 : q11EdgeS000G032082P05LogP4 = N3.frac (6329064230919341084070006021059748976796079885354107509835389911785708320661863606141441) (4129534581381942088579789707215818624416343809973745763139816230266434057411960423030772812890625) := rfl
  have hBridge3 : q11EdgeS000G032082P05LogY = N3.frac (94442491969) (1193954119745) := rfl
  have hInt4 : (1193954119745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1193954119745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1425526440056057798865025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (94442491969 : Int) * (94442491969 : Int) * (1425526440056057798865025 : Int) = (8919384289314629496961 : Int) * 1193954119745 * 1193954119745 := rfl
  have hBridge8 : (q11EdgeS000G032082P05LogY * q11EdgeS000G032082P05LogY) = N3.frac (8919384289314629496961) (1425526440056057798865025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082P05LogY ^ 2) = (q11EdgeS000G032082P05LogY * q11EdgeS000G032082P05LogY) := pow_two q11EdgeS000G032082P05LogY
  have hBridge10 : (q11EdgeS000G032082P05LogY ^ 2) = N3.frac (8919384289314629496961) (1425526440056057798865025) := hBridge9.trans hBridge8
  have hInt11 : (4129534581381942088579789707215818624416343809973745763139816230266434057411960423030772812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1425526440056057798865025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5886760730885782804788586398985226648813243763584443065977591882501917086110644336420893779099793440686108704814462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6329064230919341084070006021059748976796079885354107509835389911785708320661863606141441 : Int) * (8919384289314629496961 : Int) * (5886760730885782804788586398985226648813243763584443065977591882501917086110644336420893779099793440686108704814462890625 : Int) = (56451356067325149186694250508222254558833050478910632800648423152545163817908431904237766996197524012045660801 : Int) * 4129534581381942088579789707215818624416343809973745763139816230266434057411960423030772812890625 * 1425526440056057798865025 := rfl
  have hBridge15 : (q11EdgeS000G032082P05LogP4 * (q11EdgeS000G032082P05LogY ^ 2)) = N3.frac (56451356067325149186694250508222254558833050478910632800648423152545163817908431904237766996197524012045660801) (5886760730885782804788586398985226648813243763584443065977591882501917086110644336420893779099793440686108704814462890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5886760730885782804788586398985226648813243763584443065977591882501917086110644336420893779099793440686108704814462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5886760730885782804788586398985226648813243763584443065977591882501917086110644336420893779099793440686108704814462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (56451356067325149186694250508222254558833050478910632800648423152545163817908431904237766996197524012045660801 : Int) * 5886760730885782804788586398985226648813243763584443065977591882501917086110644336420893779099793440686108704814462890625 = (56451356067325149186694250508222254558833050478910632800648423152545163817908431904237766996197524012045660801 : Int) * 5886760730885782804788586398985226648813243763584443065977591882501917086110644336420893779099793440686108704814462890625 := rfl
  have hBridge19 : (q11EdgeS000G032082P05LogP4 * (q11EdgeS000G032082P05LogY ^ 2)) = q11EdgeS000G032082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082P05LogY ^ 2) 4 q11EdgeS000G032082P05LogP4 q11EdgeS000G032082P05LogP5 q11EdgeS000G032082P05LogP4_exact hBridge19
theorem q11EdgeS000G032082P05LogP6_exact : (q11EdgeS000G032082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G032082P05LogP6 := by
  have hBridge1 : q11EdgeS000G032082P05LogP6 = N3.frac (503511338417406023672610632767101732944127023161770355688512387016777384491486875026146559599517570367891868678766200251381466325761) (8391733068161406857342011296755016037047981797400318203739174327965561538361478887791398983812061571797336183232677829194797595583283105712890625) := rfl
  have hBridge2 : q11EdgeS000G032082P05LogP5 = N3.frac (56451356067325149186694250508222254558833050478910632800648423152545163817908431904237766996197524012045660801) (5886760730885782804788586398985226648813243763584443065977591882501917086110644336420893779099793440686108704814462890625) := rfl
  have hBridge3 : q11EdgeS000G032082P05LogY = N3.frac (94442491969) (1193954119745) := rfl
  have hInt4 : (1193954119745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1193954119745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1425526440056057798865025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (94442491969 : Int) * (94442491969 : Int) * (1425526440056057798865025 : Int) = (8919384289314629496961 : Int) * 1193954119745 * 1193954119745 := rfl
  have hBridge8 : (q11EdgeS000G032082P05LogY * q11EdgeS000G032082P05LogY) = N3.frac (8919384289314629496961) (1425526440056057798865025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082P05LogY ^ 2) = (q11EdgeS000G032082P05LogY * q11EdgeS000G032082P05LogY) := pow_two q11EdgeS000G032082P05LogY
  have hBridge10 : (q11EdgeS000G032082P05LogY ^ 2) = N3.frac (8919384289314629496961) (1425526440056057798865025) := hBridge9.trans hBridge8
  have hInt11 : (5886760730885782804788586398985226648813243763584443065977591882501917086110644336420893779099793440686108704814462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1425526440056057798865025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8391733068161406857342011296755016037047981797400318203739174327965561538361478887791398983812061571797336183232677829194797595583283105712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (56451356067325149186694250508222254558833050478910632800648423152545163817908431904237766996197524012045660801 : Int) * (8919384289314629496961 : Int) * (8391733068161406857342011296755016037047981797400318203739174327965561538361478887791398983812061571797336183232677829194797595583283105712890625 : Int) = (503511338417406023672610632767101732944127023161770355688512387016777384491486875026146559599517570367891868678766200251381466325761 : Int) * 5886760730885782804788586398985226648813243763584443065977591882501917086110644336420893779099793440686108704814462890625 * 1425526440056057798865025 := rfl
  have hBridge15 : (q11EdgeS000G032082P05LogP5 * (q11EdgeS000G032082P05LogY ^ 2)) = N3.frac (503511338417406023672610632767101732944127023161770355688512387016777384491486875026146559599517570367891868678766200251381466325761) (8391733068161406857342011296755016037047981797400318203739174327965561538361478887791398983812061571797336183232677829194797595583283105712890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8391733068161406857342011296755016037047981797400318203739174327965561538361478887791398983812061571797336183232677829194797595583283105712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (8391733068161406857342011296755016037047981797400318203739174327965561538361478887791398983812061571797336183232677829194797595583283105712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (503511338417406023672610632767101732944127023161770355688512387016777384491486875026146559599517570367891868678766200251381466325761 : Int) * 8391733068161406857342011296755016037047981797400318203739174327965561538361478887791398983812061571797336183232677829194797595583283105712890625 = (503511338417406023672610632767101732944127023161770355688512387016777384491486875026146559599517570367891868678766200251381466325761 : Int) * 8391733068161406857342011296755016037047981797400318203739174327965561538361478887791398983812061571797336183232677829194797595583283105712890625 := rfl
  have hBridge19 : (q11EdgeS000G032082P05LogP5 * (q11EdgeS000G032082P05LogY ^ 2)) = q11EdgeS000G032082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082P05LogY ^ 2) 5 q11EdgeS000G032082P05LogP5 q11EdgeS000G032082P05LogP6 q11EdgeS000G032082P05LogP5_exact hBridge19
def q11EdgeS000G032082P05LogPositive : QI := ⟨((468215802171 : Rat) / 549755813888), ((117053950543 : Rat) / 137438953472)⟩
theorem q11EdgeS000G032082P05LogPositive_exact : logPos q11EdgeS000G032082P05LogArgument q11EdgeS000G032082P05LogK = q11EdgeS000G032082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G032082P05LogArgument q11EdgeS000G032082P05LogK q11EdgeS000G032082P05LogDown q11EdgeS000G032082P05LogUp q11EdgeS000G032082P05LogY q11EdgeS000G032082P05LogH0 q11EdgeS000G032082P05LogP6 q11EdgeS000G032082P05LogPositive
    q11EdgeS000G032082P05LogDown_exact q11EdgeS000G032082P05LogUp_exact q11EdgeS000G032082P05LogY_exact q11EdgeS000G032082P05LogH0_exact q11EdgeS000G032082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G032082P05LogDown = N3.frac (644198305857) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G032082P05LogUp = N3.frac (1288396611715) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G032082P05LogY = N3.frac (94442491969) (1193954119745) := rfl
  have hBridge7 : q11EdgeS000G032082P05LogH0 = N3.frac (584009381852852469492869977319892823829370605997462798494588468951849385729749157068786325430846708747436400901776517528484) (582789312357692497674070053499537438232511132594859863531781596367689791524953789305668484130879550627924761776631826171875) := rfl
  have hBridge8 : q11EdgeS000G032082P05LogP6 = N3.frac (503511338417406023672610632767101732944127023161770355688512387016777384491486875026146559599517570367891868678766200251381466325761) (8391733068161406857342011296755016037047981797400318203739174327965561538361478887791398983812061571797336183232677829194797595583283105712890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (644198305857 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 644198305856 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G032082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1193954119745 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1193954119744 rfl
  have hInt15 : (0 : Int) * 1193954119745 ≤ (94442491969 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 94442491969 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G032082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1193954119745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (582789312357692497674070053499537438232511132594859863531781596367689791524953789305668484130879550627924761776631826171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (695823700432822596639834770637505278829570137958208886074719122722775954399398762712251609709272795242585070963107274327992868701171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (94442491969 : Int) * (584009381852852469492869977319892823829370605997462798494588468951849385729749157068786325430846708747436400901776517528484 : Int) * (695823700432822596639834770637505278829570137958208886074719122722775954399398762712251609709272795242585070963107274327992868701171875 : Int) = (55155301355458673689822190335795190158446065283240043581201436768945041459479417970853372120079760755749844341504293114516637898744996 : Int) * 1193954119745 * 582789312357692497674070053499537438232511132594859863531781596367689791524953789305668484130879550627924761776631826171875 := rfl
  have hBridge21 : (q11EdgeS000G032082P05LogY * q11EdgeS000G032082P05LogH0) = N3.frac (55155301355458673689822190335795190158446065283240043581201436768945041459479417970853372120079760755749844341504293114516637898744996) (695823700432822596639834770637505278829570137958208886074719122722775954399398762712251609709272795242585070963107274327992868701171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (695823700432822596639834770637505278829570137958208886074719122722775954399398762712251609709272795242585070963107274327992868701171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (695823700432822596639834770637505278829570137958208886074719122722775954399398762712251609709272795242585070963107274327992868701171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (55155301355458673689822190335795190158446065283240043581201436768945041459479417970853372120079760755749844341504293114516637898744996 : Int) * (695823700432822596639834770637505278829570137958208886074719122722775954399398762712251609709272795242585070963107274327992868701171875 : Int) = (110310602710917347379644380671590380316892130566480087162402873537890082918958835941706744240159521511499688683008586229033275797489992 : Int) * 1 * 695823700432822596639834770637505278829570137958208886074719122722775954399398762712251609709272795242585070963107274327992868701171875 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G032082P05LogY * q11EdgeS000G032082P05LogH0)) = N3.frac (110310602710917347379644380671590380316892130566480087162402873537890082918958835941706744240159521511499688683008586229033275797489992) (695823700432822596639834770637505278829570137958208886074719122722775954399398762712251609709272795242585070963107274327992868701171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1193954119745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (8391733068161406857342011296755016037047981797400318203739174327965561538361478887791398983812061571797336183232677829194797595583283105712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (10019344268531660609938587888224981147426981415243879850328305452319223963209007575089381400899417478469029640187409886075452025368081280318564106871337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (94442491969 : Int) * (503511338417406023672610632767101732944127023161770355688512387016777384491486875026146559599517570367891868678766200251381466325761 : Int) * (10019344268531660609938587888224981147426981415243879850328305452319223963209007575089381400899417478469029640187409886075452025368081280318564106871337890625 : Int) = (47552865534786309560512753570371013660981699110671373804934604576389018003098074343525753119994417995744020183154779508069739914626127180313409 : Int) * 1193954119745 * 8391733068161406857342011296755016037047981797400318203739174327965561538361478887791398983812061571797336183232677829194797595583283105712890625 := rfl
  have hBridge31 : (q11EdgeS000G032082P05LogY * q11EdgeS000G032082P05LogP6) = N3.frac (47552865534786309560512753570371013660981699110671373804934604576389018003098074343525753119994417995744020183154779508069739914626127180313409) (10019344268531660609938587888224981147426981415243879850328305452319223963209007575089381400899417478469029640187409886075452025368081280318564106871337890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1193954119745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1193954119745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1425526440056057798865025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (94442491969 : Int) * (94442491969 : Int) * (1425526440056057798865025 : Int) = (8919384289314629496961 : Int) * 1193954119745 * 1193954119745 := rfl
  have hBridge36 : (q11EdgeS000G032082P05LogY * q11EdgeS000G032082P05LogY) = N3.frac (8919384289314629496961) (1425526440056057798865025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G032082P05LogY ^ 2) = (q11EdgeS000G032082P05LogY * q11EdgeS000G032082P05LogY) := pow_two q11EdgeS000G032082P05LogY
  have hBridge38 : (q11EdgeS000G032082P05LogY ^ 2) = N3.frac (8919384289314629496961) (1425526440056057798865025) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1425526440056057798865025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1425526440056057798865025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1425526440056057798865025 - (8919384289314629496961 : Int) * 1) * (1425526440056057798865025 : Int) = (1416607055766743169368064 : Int) * 1 * 1425526440056057798865025 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G032082P05LogY ^ 2)) = N3.frac (1416607055766743169368064) (1425526440056057798865025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (10019344268531660609938587888224981147426981415243879850328305452319223963209007575089381400899417478469029640187409886075452025368081280318564106871337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1425526440056057798865025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9956654177806677912673595494524635408831760533463211763738480207301369015879930686418958314605994759727046627776111037427925928847792709779534643200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1416607055766743169368064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (47552865534786309560512753570371013660981699110671373804934604576389018003098074343525753119994417995744020183154779508069739914626127180313409 : Int) * 1425526440056057798865025 * (9956654177806677912673595494524635408831760533463211763738480207301369015879930686418958314605994759727046627776111037427925928847792709779534643200000000000 : Int) = (47552865534786309560512753570371013660981699110671373804934604576389018003098074343525753119994417995744020183154779508069739914626127180313409 : Int) * 10019344268531660609938587888224981147426981415243879850328305452319223963209007575089381400899417478469029640187409886075452025368081280318564106871337890625 * (1416607055766743169368064 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G032082P05LogY * q11EdgeS000G032082P05LogP6) / ((1 : Rat) - (q11EdgeS000G032082P05LogY ^ 2))) = N3.frac (47552865534786309560512753570371013660981699110671373804934604576389018003098074343525753119994417995744020183154779508069739914626127180313409) (9956654177806677912673595494524635408831760533463211763738480207301369015879930686418958314605994759727046627776111037427925928847792709779534643200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (9956654177806677912673595494524635408831760533463211763738480207301369015879930686418958314605994759727046627776111037427925928847792709779534643200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4978327088903338956336797747262317704415880266731605881869240103650684507939965343209479157302997379863523313888055518713962964423896354889767321600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (47552865534786309560512753570371013660981699110671373804934604576389018003098074343525753119994417995744020183154779508069739914626127180313409 : Int) * (4978327088903338956336797747262317704415880266731605881869240103650684507939965343209479157302997379863523313888055518713962964423896354889767321600000000000 : Int) = (47552865534786309560512753570371013660981699110671373804934604576389018003098074343525753119994417995744020183154779508069739914626127180313409 : Int) * 1 * 9956654177806677912673595494524635408831760533463211763738480207301369015879930686418958314605994759727046627776111037427925928847792709779534643200000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G032082P05LogY * q11EdgeS000G032082P05LogP6) / ((1 : Rat) - (q11EdgeS000G032082P05LogY ^ 2)))) = N3.frac (47552865534786309560512753570371013660981699110671373804934604576389018003098074343525753119994417995744020183154779508069739914626127180313409) (4978327088903338956336797747262317704415880266731605881869240103650684507939965343209479157302997379863523313888055518713962964423896354889767321600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS000G032082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G032082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS000G032082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G032082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1288396611715 : Int) * 549755813888 - (644198305857 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS000G032082P05LogUp - q11EdgeS000G032082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1288396611714 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (644198305857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1288396611714 : Int) = (1 : Int) * 1099511627776 * (644198305857 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G032082P05LogUp - q11EdgeS000G032082P05LogDown) / q11EdgeS000G032082P05LogDown) = N3.frac (1) (1288396611714) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (695823700432822596639834770637505278829570137958208886074719122722775954399398762712251609709272795242585070963107274327992868701171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (4978327088903338956336797747262317704415880266731605881869240103650684507939965343209479157302997379863523313888055518713962964423896354889767321600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (164284793933810185559114325659656484245724048802142994101684923420472588762018856325912812190998913535496269358305832117560777825988579711362321612800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((110310602710917347379644380671590380316892130566480087162402873537890082918958835941706744240159521511499688683008586229033275797489992 : Int) * 4978327088903338956336797747262317704415880266731605881869240103650684507939965343209479157302997379863523313888055518713962964423896354889767321600000000000 - (47552865534786309560512753570371013660981699110671373804934604576389018003098074343525753119994417995744020183154779508069739914626127180313409 : Int) * 695823700432822596639834770637505278829570137958208886074719122722775954399398762712251609709272795242585070963107274327992868701171875) * (164284793933810185559114325659656484245724048802142994101684923420472588762018856325912812190998913535496269358305832117560777825988579711362321612800000000000 : Int) = (26044463021026354248330704144053508396159096695891550296252036804192074656386115036808328790491594623152953904191913321760030158837347020635307726968383726751 : Int) * 695823700432822596639834770637505278829570137958208886074719122722775954399398762712251609709272795242585070963107274327992868701171875 * 4978327088903338956336797747262317704415880266731605881869240103650684507939965343209479157302997379863523313888055518713962964423896354889767321600000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G032082P05LogY * q11EdgeS000G032082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G032082P05LogY * q11EdgeS000G032082P05LogP6) / ((1 : Rat) - (q11EdgeS000G032082P05LogY ^ 2))))) = N3.frac (26044463021026354248330704144053508396159096695891550296252036804192074656386115036808328790491594623152953904191913321760030158837347020635307726968383726751) (164284793933810185559114325659656484245724048802142994101684923420472588762018856325912812190998913535496269358305832117560777825988579711362321612800000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G032082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (164284793933810185559114325659656484245724048802142994101684923420472588762018856325912812190998913535496269358305832117560777825988579711362321612800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1604343690759865093350725836520082853962148914083427676774266830278052624629090393807742306552723764995080755452205391773054470956919723743772672000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((26044463021026354248330704144053508396159096695891550296252036804192074656386115036808328790491594623152953904191913321760030158837347020635307726968383726751 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 164284793933810185559114325659656484245724048802142994101684923420472588762018856325912812190998913535496269358305832117560777825988579711362321612800000000000) * (1604343690759865093350725836520082853962148914083427676774266830278052624629090393807742306552723764995080755452205391773054470956919723743772672000000000000000000000 : Int) = (1366386765089047761676591320735258754353230477404117997854546306314017326462887208131402353218299124419917180198889632715687958901475466980934401967977532781501586599 : Int) * 164284793933810185559114325659656484245724048802142994101684923420472588762018856325912812190998913535496269358305832117560777825988579711362321612800000000000 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G032082P05LogY * q11EdgeS000G032082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G032082P05LogY * q11EdgeS000G032082P05LogP6) / ((1 : Rat) - (q11EdgeS000G032082P05LogY ^ 2))))) + ((q11EdgeS000G032082P05LogK : Rat) * L2.lo)) = N3.frac (1366386765089047761676591320735258754353230477404117997854546306314017326462887208131402353218299124419917180198889632715687958901475466980934401967977532781501586599) (1604343690759865093350725836520082853962148914083427676774266830278052624629090393807742306552723764995080755452205391773054470956919723743772672000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (695823700432822596639834770637505278829570137958208886074719122722775954399398762712251609709272795242585070963107274327992868701171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (4978327088903338956336797747262317704415880266731605881869240103650684507939965343209479157302997379863523313888055518713962964423896354889767321600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (32856958786762037111822865131931296849144809760428598820336984684094517752403771265182562438199782707099253871661166423512155565197715942272464322560000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((110310602710917347379644380671590380316892130566480087162402873537890082918958835941706744240159521511499688683008586229033275797489992 : Int) * 4978327088903338956336797747262317704415880266731605881869240103650684507939965343209479157302997379863523313888055518713962964423896354889767321600000000000 + (47552865534786309560512753570371013660981699110671373804934604576389018003098074343525753119994417995744020183154779508069739914626127180313409 : Int) * 695823700432822596639834770637505278829570137958208886074719122722775954399398762712251609709272795242585070963107274327992868701171875) * (32856958786762037111822865131931296849144809760428598820336984684094517752403771265182562438199782707099253871661166423512155565197715942272464322560000000000 : Int) = (5208892604205898547491200008096900447578948236558635017678668222972640068057631342399306652679653464571774707155926485418423674856975924693934610272456882349 : Int) * 695823700432822596639834770637505278829570137958208886074719122722775954399398762712251609709272795242585070963107274327992868701171875 * 4978327088903338956336797747262317704415880266731605881869240103650684507939965343209479157302997379863523313888055518713962964423896354889767321600000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G032082P05LogY * q11EdgeS000G032082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G032082P05LogY * q11EdgeS000G032082P05LogP6) / ((1 : Rat) - (q11EdgeS000G032082P05LogY ^ 2))))) = N3.frac (5208892604205898547491200008096900447578948236558635017678668222972640068057631342399306652679653464571774707155926485418423674856975924693934610272456882349) (32856958786762037111822865131931296849144809760428598820336984684094517752403771265182562438199782707099253871661166423512155565197715942272464322560000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (32856958786762037111822865131931296849144809760428598820336984684094517752403771265182562438199782707099253871661166423512155565197715942272464322560000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1288396611714 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (32856958786762037111822865131931296849144809760428598820336984684094517752403771265182562438199782707099253871661166423512155565197715942272464322560000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((5208892604205898547491200008096900447578948236558635017678668222972640068057631342399306652679653464571774707155926485418423674856975924693934610272456882349 : Int) * 1288396611714 + (1 : Int) * 32856958786762037111822865131931296849144809760428598820336984684094517752403771265182562438199782707099253871661166423512155565197715942272464322560000000000) * (32856958786762037111822865131931296849144809760428598820336984684094517752403771265182562438199782707099253871661166423512155565197715942272464322560000000000 : Int) = (5208892604231400755808133760395890440801192471170691464827627927552288140117195145693007815413835735908091999729873427424050426564951858546886121312456882349 : Int) * 32856958786762037111822865131931296849144809760428598820336984684094517752403771265182562438199782707099253871661166423512155565197715942272464322560000000000 * 1288396611714 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G032082P05LogY * q11EdgeS000G032082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G032082P05LogY * q11EdgeS000G032082P05LogP6) / ((1 : Rat) - (q11EdgeS000G032082P05LogY ^ 2))))) + ((q11EdgeS000G032082P05LogUp - q11EdgeS000G032082P05LogDown) / q11EdgeS000G032082P05LogDown)) = N3.frac (5208892604231400755808133760395890440801192471170691464827627927552288140117195145693007815413835735908091999729873427424050426564951858546886121312456882349) (32856958786762037111822865131931296849144809760428598820336984684094517752403771265182562438199782707099253871661166423512155565197715942272464322560000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G032082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (32856958786762037111822865131931296849144809760428598820336984684094517752403771265182562438199782707099253871661166423512155565197715942272464322560000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1604343690759865093350725836520082853962148914083427676774266830278052624629090393807742306552723764995080755452205391773054470956919723743772672000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((5208892604231400755808133760395890440801192471170691464827627927552288140117195145693007815413835735908091999729873427424050426564951858546886121312456882349 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 32856958786762037111822865131931296849144809760428598820336984684094517752403771265182562438199782707099253871661166423512155565197715942272464322560000000000) * (1604343690759865093350725836520082853962148914083427676774266830278052624629090393807742306552723764995080755452205391773054470956919723743772672000000000000000000000 : Int) = (1366386765090323636001535163038576664445085750701203579027708678212176594415050739528640467235287434114384161709128428896310207371648495342425453309968638882139890521 : Int) * 32856958786762037111822865131931296849144809760428598820336984684094517752403771265182562438199782707099253871661166423512155565197715942272464322560000000000 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G032082P05LogY * q11EdgeS000G032082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G032082P05LogY * q11EdgeS000G032082P05LogP6) / ((1 : Rat) - (q11EdgeS000G032082P05LogY ^ 2))))) + ((q11EdgeS000G032082P05LogUp - q11EdgeS000G032082P05LogDown) / q11EdgeS000G032082P05LogDown)) + ((q11EdgeS000G032082P05LogK : Rat) * L2.hi)) = N3.frac (1366386765090323636001535163038576664445085750701203579027708678212176594415050739528640467235287434114384161709128428896310207371648495342425453309968638882139890521) (1604343690759865093350725836520082853962148914083427676774266830278052624629090393807742306552723764995080755452205391773054470956919723743772672000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1604343690759865093350725836520082853962148914083427676774266830278052624629090393807742306552723764995080755452205391773054470956919723743772672000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (936431604342 : Int) * 1604343690759865093350725836520082853962148914083427676774266830278052624629090393807742306552723764995080755452205391773054470956919723743772672000000000000000000000 ≤ (1366386765089047761676591320735258754353230477404117997854546306314017326462887208131402353218299124419917180198889632715687958901475466980934401967977532781501586599 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 415843600934442354046852916933369337638068990377785679221655992153694507721594262574287896724638989630996774852804899499898636452450892591933071185210422993117773824 rfl
  have hInt114 : (1366386765089047761676591320735258754353230477404117997854546306314017326462887208131402353218299124419917180198889632715687958901475466980934401967977532781501586599 : Int) * 1099511627776 < ((936431604342 : Int)+1) * 1604343690759865093350725836520082853962148914083427676774266830278052624629090393807742306552723764995080755452205391773054470956919723743772672000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1188500089825422739303872919586713516324079923705641997552610838124358116907496131233454409828084775364083980599400492273155834504468831151839600814789577006882226175 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G032082P05LogY * q11EdgeS000G032082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G032082P05LogY * q11EdgeS000G032082P05LogP6) / ((1 : Rat) - (q11EdgeS000G032082P05LogY ^ 2))))) + ((q11EdgeS000G032082P05LogK : Rat) * L2.lo))) = N3.frac (936431604342) 1099511627776 := root129_rdn_cert (936431604342 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1604343690759865093350725836520082853962148914083427676774266830278052624629090393807742306552723764995080755452205391773054470956919723743772672000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((936431604344 : Int)-1) * 1604343690759865093350725836520082853962148914083427676774266830278052624629090393807742306552723764995080755452205391773054470956919723743772672000000000000000000000 < (1366386765090323636001535163038576664445085750701203579027708678212176594415050739528640467235287434114384161709128428896310207371648495342425453309968638882139890521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 214338566031186471405051531123495706363833868777097253745564766059516390614266282253644099498107285643869618423259631727916363609971184338390728812756040887142711295 rfl
  have hInt118 : (1366386765090323636001535163038576664445085750701203579027708678212176594415050739528640467235287434114384161709128428896310207371648495342425453309968638882139890521 : Int) * 1099511627776 ≤ (936431604344 : Int) * 1604343690759865093350725836520082853962148914083427676774266830278052624629090393807742306552723764995080755452205391773054470956919723743772672000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1390005124728678621945674305396587147598315045306330423028702064218536234014824111554098207054616479351211137028945760045138107346948539405381943187243959112857288704 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G032082P05LogY * q11EdgeS000G032082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G032082P05LogY * q11EdgeS000G032082P05LogP6) / ((1 : Rat) - (q11EdgeS000G032082P05LogY ^ 2))))) + ((q11EdgeS000G032082P05LogUp - q11EdgeS000G032082P05LogDown) / q11EdgeS000G032082P05LogDown)) + ((q11EdgeS000G032082P05LogK : Rat) * L2.hi))) = N3.frac (936431604344) 1099511627776 := root129_rup_cert (936431604344 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G032082P05LogPositive.lo = N3.frac (468215802171) (549755813888) := rfl
  have hBridge121 : q11EdgeS000G032082P05LogPositive.hi = N3.frac (117053950543) (137438953472) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (936431604342 : Int) * 549755813888 = (468215802171 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G032082P05LogY * q11EdgeS000G032082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G032082P05LogY * q11EdgeS000G032082P05LogP6) / ((1 : Rat) - (q11EdgeS000G032082P05LogY ^ 2))))) + ((q11EdgeS000G032082P05LogK : Rat) * L2.lo))) = q11EdgeS000G032082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (936431604344 : Int) * 137438953472 = (117053950543 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G032082P05LogY * q11EdgeS000G032082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G032082P05LogY * q11EdgeS000G032082P05LogP6) / ((1 : Rat) - (q11EdgeS000G032082P05LogY ^ 2))))) + ((q11EdgeS000G032082P05LogUp - q11EdgeS000G032082P05LogDown) / q11EdgeS000G032082P05LogDown)) + ((q11EdgeS000G032082P05LogK : Rat) * L2.hi))) = q11EdgeS000G032082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G032082P05LogValue : QI := ⟨((468215802171 : Rat) / 549755813888), ((117053950543 : Rat) / 137438953472)⟩
theorem q11EdgeS000G032082P05LogValue_exact : logI q11EdgeS000G032082P05LogArgument = q11EdgeS000G032082P05LogValue := by
  refine q11LogI082_exact q11EdgeS000G032082P05LogArgument q11EdgeS000G032082P05LogK q11EdgeS000G032082P05LogPositive q11EdgeS000G032082P05LogValue q11EdgeS000G032082P05LogK_exact q11EdgeS000G032082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G032082P05LogArgument = N3.frac (853649665149326383370537232487681) (364250310946457399460342025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (364250310946457399460342025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 364250310946457399460342024999999 rfl
  have hInt7 : (0 : Int) * 364250310946457399460342025000000 < (853649665149326383370537232487681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 853649665149326383370537232487680 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G032082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G032082P05LogPositive.lo = N3.frac (468215802171) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G032082P05LogPositive.hi = N3.frac (117053950543) (137438953472) := rfl
  have hBridge11 : q11EdgeS000G032082P05LogValue.lo = N3.frac (468215802171) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G032082P05LogValue.hi = N3.frac (117053950543) (137438953472) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (468215802171 : Int) * 549755813888 = (468215802171 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G032082P05LogPositive.lo = q11EdgeS000G032082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (117053950543 : Int) * 137438953472 = (117053950543 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS000G032082P05LogPositive.hi = q11EdgeS000G032082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G032082P05AtanMagnitude : Rat := ((29196981676958209 : Rat) / 1089002343750000)
def q11EdgeS000G032082P05AtanReduced : Rat := ((1089002343750000 : Rat) / 29196981676958209)
def q11EdgeS000G032082P05AtanRatio : Rat := ((1089002343750000 : Rat) / 29196981676958209)
def q11EdgeS000G032082P05AtanDown : Rat := ((20505043173 : Rat) / 549755813888)
def q11EdgeS000G032082P05AtanUp : Rat := ((41010086347 : Rat) / 1099511627776)
def q11EdgeS000G032082P05AtanIndex : Nat := 0
theorem q11EdgeS000G032082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G032082P05AtanArgument = q11EdgeS000G032082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS000G032082P05AtanArgument = N3.frac (29196981676958209) (1089002343750000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1089002343750000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1089002343749999 rfl
  have hInt5 : (0 : Int) * 1089002343750000 ≤ (29196981676958209 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29196981676958209 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G032082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G032082P05AtanMagnitude = N3.frac (29196981676958209) (1089002343750000) := rfl
  have hInt8 : (1089002343750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1089002343750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (29196981676958209 : Int) * 1089002343750000 = (29196981676958209 : Int) * 1089002343750000 := rfl
  have hBridge11 : q11EdgeS000G032082P05AtanArgument = q11EdgeS000G032082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G032082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS000G032082P05AtanMagnitude = q11EdgeS000G032082P05AtanReduced := by
  have hBridge1 : q11EdgeS000G032082P05AtanMagnitude = N3.frac (29196981676958209) (1089002343750000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1089002343750000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1089002343749999 rfl
  have hInt5 : (1 : Int) * 1089002343750000 < (29196981676958209 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28107979333208208 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G032082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1089002343750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (29196981676958209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (29196981676958209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1089002343750000 * (29196981676958209 : Int) = (1089002343750000 : Int) * 1 * (29196981676958209 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G032082P05AtanMagnitude) = N3.frac (1089002343750000) (29196981676958209) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G032082P05AtanReduced = N3.frac (1089002343750000) (29196981676958209) := rfl
  have hInt14 : (29196981676958209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (29196981676958209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1089002343750000 : Int) * 29196981676958209 = (1089002343750000 : Int) * 29196981676958209 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G032082P05AtanMagnitude) = q11EdgeS000G032082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G032082P05AtanIndex_exact : atIdx q11EdgeS000G032082P05AtanReduced = q11EdgeS000G032082P05AtanIndex := by
  have hBridge1 : q11EdgeS000G032082P05AtanReduced = N3.frac (1089002343750000) (29196981676958209) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (29196981676958209 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29196981676958208 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1089002343750000 : Int) * 8 < (1 : Int) * 29196981676958209 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20484962926958208 rfl
  have hBridge13 : q11EdgeS000G032082P05AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G032082P05AtanIndex]
theorem q11EdgeS000G032082P05AtanRatio_exact : (q11EdgeS000G032082P05AtanReduced - (q11EdgeS000G032082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS000G032082P05AtanReduced * ((q11EdgeS000G032082P05AtanIndex : Rat) / 4)) = q11EdgeS000G032082P05AtanRatio := by
  have hBridge1 : q11EdgeS000G032082P05AtanReduced = N3.frac (1089002343750000) (29196981676958209) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G032082P05AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G032082P05AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G032082P05AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G032082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (29196981676958209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29196981676958209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1089002343750000 : Int) * 1 - (0 : Int) * 29196981676958209) * (29196981676958209 : Int) = (1089002343750000 : Int) * 29196981676958209 * 1 := rfl
  have hBridge16 : (q11EdgeS000G032082P05AtanReduced - ((q11EdgeS000G032082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (1089002343750000) (29196981676958209) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (29196981676958209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1089002343750000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 29196981676958209 * 1 := rfl
  have hBridge22 : (q11EdgeS000G032082P05AtanReduced * ((q11EdgeS000G032082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G032082P05AtanReduced * ((q11EdgeS000G032082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (29196981676958209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29196981676958209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1089002343750000 : Int) * 1 * (29196981676958209 : Int) = (1089002343750000 : Int) * 29196981676958209 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G032082P05AtanReduced - ((q11EdgeS000G032082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G032082P05AtanReduced * ((q11EdgeS000G032082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1089002343750000) (29196981676958209) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G032082P05AtanRatio = N3.frac (1089002343750000) (29196981676958209) := rfl
  have hInt35 : (29196981676958209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (29196981676958209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1089002343750000 : Int) * 29196981676958209 = (1089002343750000 : Int) * 29196981676958209 := rfl
  have hBridge38 : ((q11EdgeS000G032082P05AtanReduced - ((q11EdgeS000G032082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G032082P05AtanReduced * ((q11EdgeS000G032082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G032082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G032082P05AtanDown_exact : rdn q11EdgeS000G032082P05AtanRatio = q11EdgeS000G032082P05AtanDown := by
  have hBridge1 : q11EdgeS000G032082P05AtanRatio = N3.frac (1089002343750000) (29196981676958209) := rfl
  have hInt2 : 0 < (29196981676958209 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (41010086346 : Int) * 29196981676958209 ≤ (1089002343750000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13805570276485686 rfl
  have hInt4 : (1089002343750000 : Int) * 1099511627776 < ((41010086346 : Int)+1) * 29196981676958209 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15391411400472522 rfl
  have hBridge5 : (rdn q11EdgeS000G032082P05AtanRatio) = N3.frac (41010086346) 1099511627776 := root129_rdn_cert (41010086346 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G032082P05AtanDown = N3.frac (20505043173) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (41010086346 : Int) * 549755813888 = (20505043173 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G032082P05AtanRatio) = q11EdgeS000G032082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G032082P05AtanUp_exact : rup q11EdgeS000G032082P05AtanRatio = q11EdgeS000G032082P05AtanUp := by
  have hBridge1 : q11EdgeS000G032082P05AtanRatio = N3.frac (1089002343750000) (29196981676958209) := rfl
  have hInt2 : 0 < (29196981676958209 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((41010086347 : Int)-1) * 29196981676958209 < (1089002343750000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13805570276485685 rfl
  have hInt4 : (1089002343750000 : Int) * 1099511627776 ≤ (41010086347 : Int) * 29196981676958209 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15391411400472523 rfl
  have hBridge5 : (rup q11EdgeS000G032082P05AtanRatio) = N3.frac (41010086347) 1099511627776 := root129_rup_cert (41010086347 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G032082P05AtanUp = N3.frac (41010086347) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (41010086347 : Int) * 1099511627776 = (41010086347 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G032082P05AtanRatio) = q11EdgeS000G032082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G032082P05AtanH0 : Rat := ((970415593581834077595345182961830329932456886103385112958547945002242908114800125813364530693545415880468504094612744373 : Rat) / (385 * 2 ^ 390))
def q11EdgeS000G032082P05AtanH1 : Rat := ((3209645571996263684611333960386383063301642268735099955935371513328940303864233111001928810986569 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS000G032082P05AtanH2 : Rat := ((2123627819922714907021237089484188414205379807344061750666110533647378693 : Rat) / (385 * 2 ^ 234))
def q11EdgeS000G032082P05AtanH3 : Rat := ((1003696413628438291517257759927005426007656591255 : Rat) / (77 * 2 ^ 156))
def q11EdgeS000G032082P05AtanH4 : Rat := ((3320761892780490885270623 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G032082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G032082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G032082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G032082P05AtanP1 : Rat := ((420456795526593907929 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G032082P05AtanP2 : Rat := ((176783916904491998866005998977936129069041 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G032082P05AtanP3 : Rat := ((74329999202302360608076563118399035976824278637020236838326089 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G032082P05AtanP4 : Rat := ((31252553276094331918505975570246090330458209550970659893578396754376017569344659681 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G032082P05AtanP5 : Rat := ((13140348402490777078539009615626470132299442632589040382555045889162737770887662883596150487924352510649 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G032082P05AtanP6 : Rat := ((5524948781414269564318185764628322380355900722088111614098279011740944729305003713697684153616781373534546822264639498035921 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G032082P05AtanH6_exact : hsum (-q11EdgeS000G032082P05AtanDown ^ 2) 6 0 = q11EdgeS000G032082P05AtanH6 := by
  have hBridge1 : q11EdgeS000G032082P05AtanDown = N3.frac (20505043173) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20505043173 : Int) * (20505043173 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (420456795526593907929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G032082P05AtanDown * q11EdgeS000G032082P05AtanDown) = N3.frac (420456795526593907929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P05AtanDown ^ 2) = (q11EdgeS000G032082P05AtanDown * q11EdgeS000G032082P05AtanDown) := pow_two q11EdgeS000G032082P05AtanDown
  have hBridge8 : (q11EdgeS000G032082P05AtanDown ^ 2) = N3.frac (420456795526593907929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G032082P05AtanDown ^ 2)) = N3.frac (-420456795526593907929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (420456795526593907929) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G032082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G032082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G032082P05AtanH5_exact : hsum (-q11EdgeS000G032082P05AtanDown ^ 2) 5 1 = q11EdgeS000G032082P05AtanH5 := by
  have hBridge1 : q11EdgeS000G032082P05AtanDown = N3.frac (20505043173) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20505043173 : Int) * (20505043173 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (420456795526593907929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G032082P05AtanDown * q11EdgeS000G032082P05AtanDown) = N3.frac (420456795526593907929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P05AtanDown ^ 2) = (q11EdgeS000G032082P05AtanDown * q11EdgeS000G032082P05AtanDown) := pow_two q11EdgeS000G032082P05AtanDown
  have hBridge8 : (q11EdgeS000G032082P05AtanDown ^ 2) = N3.frac (420456795526593907929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G032082P05AtanDown ^ 2)) = N3.frac (-420456795526593907929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (420456795526593907929) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G032082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G032082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-420456795526593907929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G032082P05AtanDown ^ 2)) * q11EdgeS000G032082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G032082P05AtanDown ^ 2)) * q11EdgeS000G032082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G032082P05AtanDown ^ 2)) * q11EdgeS000G032082P05AtanH6)) = q11EdgeS000G032082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G032082P05AtanDown ^ 2) 5 0 q11EdgeS000G032082P05AtanH6 q11EdgeS000G032082P05AtanH5 q11EdgeS000G032082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_4568847695ee3472 : q11EdgeS000G032082P05AtanH4 = N3.frac (3320761892780490885270623) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G032082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082P05AtanH4_exact : hsum (-q11EdgeS000G032082P05AtanDown ^ 2) 4 2 = q11EdgeS000G032082P05AtanH4 := by
  have hBridge1 : q11EdgeS000G032082P05AtanDown = N3.frac (20505043173) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20505043173 : Int) * (20505043173 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (420456795526593907929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G032082P05AtanDown * q11EdgeS000G032082P05AtanDown) = N3.frac (420456795526593907929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P05AtanDown ^ 2) = (q11EdgeS000G032082P05AtanDown * q11EdgeS000G032082P05AtanDown) := pow_two q11EdgeS000G032082P05AtanDown
  have hBridge8 : (q11EdgeS000G032082P05AtanDown ^ 2) = N3.frac (420456795526593907929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G032082P05AtanDown ^ 2)) = N3.frac (-420456795526593907929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (420456795526593907929) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G032082P05AtanH4 = N3.frac (3320761892780490885270623) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_4568847695ee3472
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G032082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-420456795526593907929 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-420456795526593907929 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G032082P05AtanDown ^ 2)) * q11EdgeS000G032082P05AtanH5) = N3.frac (-420456795526593907929) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-420456795526593907929 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3320761892780490885270623 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G032082P05AtanDown ^ 2)) * q11EdgeS000G032082P05AtanH5)) = N3.frac (3320761892780490885270623) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3320761892780490885270623 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3320761892780490885270623 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G032082P05AtanDown ^ 2)) * q11EdgeS000G032082P05AtanH5)) = q11EdgeS000G032082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G032082P05AtanDown ^ 2) 4 1 q11EdgeS000G032082P05AtanH5 q11EdgeS000G032082P05AtanH4 q11EdgeS000G032082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_04310c85bf9541cf : q11EdgeS000G032082P05AtanH3 = N3.frac (1003696413628438291517257759927005426007656591255) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G032082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082P05AtanH3_exact : hsum (-q11EdgeS000G032082P05AtanDown ^ 2) 3 3 = q11EdgeS000G032082P05AtanH3 := by
  have hBridge1 : q11EdgeS000G032082P05AtanDown = N3.frac (20505043173) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20505043173 : Int) * (20505043173 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (420456795526593907929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G032082P05AtanDown * q11EdgeS000G032082P05AtanDown) = N3.frac (420456795526593907929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P05AtanDown ^ 2) = (q11EdgeS000G032082P05AtanDown * q11EdgeS000G032082P05AtanDown) := pow_two q11EdgeS000G032082P05AtanDown
  have hBridge8 : (q11EdgeS000G032082P05AtanDown ^ 2) = N3.frac (420456795526593907929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G032082P05AtanDown ^ 2)) = N3.frac (-420456795526593907929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (420456795526593907929) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G032082P05AtanH3 = N3.frac (1003696413628438291517257759927005426007656591255) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_04310c85bf9541cf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G032082P05AtanH4 = N3.frac (3320761892780490885270623) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_4568847695ee3472
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-420456795526593907929 : Int) * (3320761892780490885270623 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-155137433793923535396508937919878572256718863 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G032082P05AtanDown ^ 2)) * q11EdgeS000G032082P05AtanH4) = N3.frac (-155137433793923535396508937919878572256718863) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-155137433793923535396508937919878572256718863 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1003696413628438291517257759927005426007656591255 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G032082P05AtanDown ^ 2)) * q11EdgeS000G032082P05AtanH4)) = N3.frac (1003696413628438291517257759927005426007656591255) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1003696413628438291517257759927005426007656591255 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1003696413628438291517257759927005426007656591255 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G032082P05AtanDown ^ 2)) * q11EdgeS000G032082P05AtanH4)) = q11EdgeS000G032082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G032082P05AtanDown ^ 2) 3 2 q11EdgeS000G032082P05AtanH4 q11EdgeS000G032082P05AtanH3 q11EdgeS000G032082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_5adc4f7a60621b4b : q11EdgeS000G032082P05AtanH2 = N3.frac (2123627819922714907021237089484188414205379807344061750666110533647378693) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G032082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082P05AtanH2_exact : hsum (-q11EdgeS000G032082P05AtanDown ^ 2) 2 4 = q11EdgeS000G032082P05AtanH2 := by
  have hBridge1 : q11EdgeS000G032082P05AtanDown = N3.frac (20505043173) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20505043173 : Int) * (20505043173 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (420456795526593907929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G032082P05AtanDown * q11EdgeS000G032082P05AtanDown) = N3.frac (420456795526593907929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P05AtanDown ^ 2) = (q11EdgeS000G032082P05AtanDown * q11EdgeS000G032082P05AtanDown) := pow_two q11EdgeS000G032082P05AtanDown
  have hBridge8 : (q11EdgeS000G032082P05AtanDown ^ 2) = N3.frac (420456795526593907929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G032082P05AtanDown ^ 2)) = N3.frac (-420456795526593907929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (420456795526593907929) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G032082P05AtanH2 = N3.frac (2123627819922714907021237089484188414205379807344061750666110533647378693) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5adc4f7a60621b4b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G032082P05AtanH3 = N3.frac (1003696413628438291517257759927005426007656591255) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_04310c85bf9541cf
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-420456795526593907929 : Int) * (1003696413628438291517257759927005426007656591255 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-422010977755747901733543219427085029912351216883461664789385456560895 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G032082P05AtanDown ^ 2)) * q11EdgeS000G032082P05AtanH3) = N3.frac (-422010977755747901733543219427085029912351216883461664789385456560895) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-422010977755747901733543219427085029912351216883461664789385456560895 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2123627819922714907021237089484188414205379807344061750666110533647378693 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G032082P05AtanDown ^ 2)) * q11EdgeS000G032082P05AtanH3)) = N3.frac (2123627819922714907021237089484188414205379807344061750666110533647378693) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2123627819922714907021237089484188414205379807344061750666110533647378693 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2123627819922714907021237089484188414205379807344061750666110533647378693 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G032082P05AtanDown ^ 2)) * q11EdgeS000G032082P05AtanH3)) = q11EdgeS000G032082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G032082P05AtanDown ^ 2) 2 3 q11EdgeS000G032082P05AtanH3 q11EdgeS000G032082P05AtanH2 q11EdgeS000G032082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e13385497ab7fa1a : q11EdgeS000G032082P05AtanH1 = N3.frac (3209645571996263684611333960386383063301642268735099955935371513328940303864233111001928810986569) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G032082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082P05AtanH1_exact : hsum (-q11EdgeS000G032082P05AtanDown ^ 2) 1 5 = q11EdgeS000G032082P05AtanH1 := by
  have hBridge1 : q11EdgeS000G032082P05AtanDown = N3.frac (20505043173) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20505043173 : Int) * (20505043173 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (420456795526593907929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G032082P05AtanDown * q11EdgeS000G032082P05AtanDown) = N3.frac (420456795526593907929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P05AtanDown ^ 2) = (q11EdgeS000G032082P05AtanDown * q11EdgeS000G032082P05AtanDown) := pow_two q11EdgeS000G032082P05AtanDown
  have hBridge8 : (q11EdgeS000G032082P05AtanDown ^ 2) = N3.frac (420456795526593907929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G032082P05AtanDown ^ 2)) = N3.frac (-420456795526593907929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (420456795526593907929) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G032082P05AtanH1 = N3.frac (3209645571996263684611333960386383063301642268735099955935371513328940303864233111001928810986569) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e13385497ab7fa1a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G032082P05AtanH2 = N3.frac (2123627819922714907021237089484188414205379807344061750666110533647378693) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5adc4f7a60621b4b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-420456795526593907929 : Int) * (2123627819922714907021237089484188414205379807344061750666110533647378693 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-892893748055831330184717469223307183360443113444957955932176561648276870186113727013838356797 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G032082P05AtanDown ^ 2)) * q11EdgeS000G032082P05AtanH2) = N3.frac (-892893748055831330184717469223307183360443113444957955932176561648276870186113727013838356797) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-892893748055831330184717469223307183360443113444957955932176561648276870186113727013838356797 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3209645571996263684611333960386383063301642268735099955935371513328940303864233111001928810986569 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G032082P05AtanDown ^ 2)) * q11EdgeS000G032082P05AtanH2)) = N3.frac (3209645571996263684611333960386383063301642268735099955935371513328940303864233111001928810986569) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3209645571996263684611333960386383063301642268735099955935371513328940303864233111001928810986569 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3209645571996263684611333960386383063301642268735099955935371513328940303864233111001928810986569 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G032082P05AtanDown ^ 2)) * q11EdgeS000G032082P05AtanH2)) = q11EdgeS000G032082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G032082P05AtanDown ^ 2) 1 4 q11EdgeS000G032082P05AtanH2 q11EdgeS000G032082P05AtanH1 q11EdgeS000G032082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_413e961f7854f446 : q11EdgeS000G032082P05AtanH0 = N3.frac (970415593581834077595345182961830329932456886103385112958547945002242908114800125813364530693545415880468504094612744373) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G032082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082P05AtanH0_exact : hsum (-q11EdgeS000G032082P05AtanDown ^ 2) 0 6 = q11EdgeS000G032082P05AtanH0 := by
  have hBridge1 : q11EdgeS000G032082P05AtanDown = N3.frac (20505043173) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20505043173 : Int) * (20505043173 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (420456795526593907929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G032082P05AtanDown * q11EdgeS000G032082P05AtanDown) = N3.frac (420456795526593907929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P05AtanDown ^ 2) = (q11EdgeS000G032082P05AtanDown * q11EdgeS000G032082P05AtanDown) := pow_two q11EdgeS000G032082P05AtanDown
  have hBridge8 : (q11EdgeS000G032082P05AtanDown ^ 2) = N3.frac (420456795526593907929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G032082P05AtanDown ^ 2)) = N3.frac (-420456795526593907929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (420456795526593907929) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G032082P05AtanH0 = N3.frac (970415593581834077595345182961830329932456886103385112958547945002242908114800125813364530693545415880468504094612744373) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_413e961f7854f446
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G032082P05AtanH1 = N3.frac (3209645571996263684611333960386383063301642268735099955935371513328940303864233111001928810986569) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e13385497ab7fa1a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-420456795526593907929 : Int) * (3209645571996263684611333960386383063301642268735099955935371513328940303864233111001928810986569 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-449839097325890195210365105708314224707889520883492939698004478371676334891143651882989826818905509006809586547201867 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G032082P05AtanDown ^ 2)) * q11EdgeS000G032082P05AtanH1) = N3.frac (-449839097325890195210365105708314224707889520883492939698004478371676334891143651882989826818905509006809586547201867) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-449839097325890195210365105708314224707889520883492939698004478371676334891143651882989826818905509006809586547201867 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (970415593581834077595345182961830329932456886103385112958547945002242908114800125813364530693545415880468504094612744373 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G032082P05AtanDown ^ 2)) * q11EdgeS000G032082P05AtanH1)) = N3.frac (970415593581834077595345182961830329932456886103385112958547945002242908114800125813364530693545415880468504094612744373) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (970415593581834077595345182961830329932456886103385112958547945002242908114800125813364530693545415880468504094612744373 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (970415593581834077595345182961830329932456886103385112958547945002242908114800125813364530693545415880468504094612744373 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G032082P05AtanDown ^ 2)) * q11EdgeS000G032082P05AtanH1)) = q11EdgeS000G032082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G032082P05AtanDown ^ 2) 0 5 q11EdgeS000G032082P05AtanH1 q11EdgeS000G032082P05AtanH0 q11EdgeS000G032082P05AtanH1_exact hBridge33
theorem q11EdgeS000G032082P05AtanP0_exact : (q11EdgeS000G032082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G032082P05AtanP0 := by
  have hBridge1 : q11EdgeS000G032082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G032082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_5c3e063cdc84124e : q11EdgeS000G032082P05AtanP1 = N3.frac (420456795526593907929) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G032082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082P05AtanP1_exact : (q11EdgeS000G032082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G032082P05AtanP1 := by
  have hBridge1 : q11EdgeS000G032082P05AtanP1 = N3.frac (420456795526593907929) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_5c3e063cdc84124e
  have hBridge2 : q11EdgeS000G032082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G032082P05AtanDown = N3.frac (20505043173) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20505043173 : Int) * (20505043173 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (420456795526593907929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G032082P05AtanDown * q11EdgeS000G032082P05AtanDown) = N3.frac (420456795526593907929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082P05AtanDown ^ 2) = (q11EdgeS000G032082P05AtanDown * q11EdgeS000G032082P05AtanDown) := pow_two q11EdgeS000G032082P05AtanDown
  have hBridge10 : (q11EdgeS000G032082P05AtanDown ^ 2) = N3.frac (420456795526593907929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (420456795526593907929 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (420456795526593907929 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G032082P05AtanP0 * (q11EdgeS000G032082P05AtanDown ^ 2)) = N3.frac (420456795526593907929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (420456795526593907929 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (420456795526593907929 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G032082P05AtanP0 * (q11EdgeS000G032082P05AtanDown ^ 2)) = q11EdgeS000G032082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082P05AtanDown ^ 2) 0 q11EdgeS000G032082P05AtanP0 q11EdgeS000G032082P05AtanP1 q11EdgeS000G032082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_20ea8e65a5522d03 : q11EdgeS000G032082P05AtanP2 = N3.frac (176783916904491998866005998977936129069041) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G032082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082P05AtanP2_exact : (q11EdgeS000G032082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G032082P05AtanP2 := by
  have hBridge1 : q11EdgeS000G032082P05AtanP2 = N3.frac (176783916904491998866005998977936129069041) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_20ea8e65a5522d03
  have hBridge2 : q11EdgeS000G032082P05AtanP1 = N3.frac (420456795526593907929) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_5c3e063cdc84124e
  have hBridge3 : q11EdgeS000G032082P05AtanDown = N3.frac (20505043173) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20505043173 : Int) * (20505043173 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (420456795526593907929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G032082P05AtanDown * q11EdgeS000G032082P05AtanDown) = N3.frac (420456795526593907929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082P05AtanDown ^ 2) = (q11EdgeS000G032082P05AtanDown * q11EdgeS000G032082P05AtanDown) := pow_two q11EdgeS000G032082P05AtanDown
  have hBridge10 : (q11EdgeS000G032082P05AtanDown ^ 2) = N3.frac (420456795526593907929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (420456795526593907929 : Int) * (420456795526593907929 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (176783916904491998866005998977936129069041 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G032082P05AtanP1 * (q11EdgeS000G032082P05AtanDown ^ 2)) = N3.frac (176783916904491998866005998977936129069041) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (176783916904491998866005998977936129069041 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (176783916904491998866005998977936129069041 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G032082P05AtanP1 * (q11EdgeS000G032082P05AtanDown ^ 2)) = q11EdgeS000G032082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082P05AtanDown ^ 2) 1 q11EdgeS000G032082P05AtanP1 q11EdgeS000G032082P05AtanP2 q11EdgeS000G032082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_eb353c6a1612a88a : q11EdgeS000G032082P05AtanP3 = N3.frac (74329999202302360608076563118399035976824278637020236838326089) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G032082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082P05AtanP3_exact : (q11EdgeS000G032082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G032082P05AtanP3 := by
  have hBridge1 : q11EdgeS000G032082P05AtanP3 = N3.frac (74329999202302360608076563118399035976824278637020236838326089) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_eb353c6a1612a88a
  have hBridge2 : q11EdgeS000G032082P05AtanP2 = N3.frac (176783916904491998866005998977936129069041) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_20ea8e65a5522d03
  have hBridge3 : q11EdgeS000G032082P05AtanDown = N3.frac (20505043173) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20505043173 : Int) * (20505043173 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (420456795526593907929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G032082P05AtanDown * q11EdgeS000G032082P05AtanDown) = N3.frac (420456795526593907929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082P05AtanDown ^ 2) = (q11EdgeS000G032082P05AtanDown * q11EdgeS000G032082P05AtanDown) := pow_two q11EdgeS000G032082P05AtanDown
  have hBridge10 : (q11EdgeS000G032082P05AtanDown ^ 2) = N3.frac (420456795526593907929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (176783916904491998866005998977936129069041 : Int) * (420456795526593907929 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (74329999202302360608076563118399035976824278637020236838326089 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G032082P05AtanP2 * (q11EdgeS000G032082P05AtanDown ^ 2)) = N3.frac (74329999202302360608076563118399035976824278637020236838326089) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (74329999202302360608076563118399035976824278637020236838326089 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (74329999202302360608076563118399035976824278637020236838326089 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G032082P05AtanP2 * (q11EdgeS000G032082P05AtanDown ^ 2)) = q11EdgeS000G032082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082P05AtanDown ^ 2) 2 q11EdgeS000G032082P05AtanP2 q11EdgeS000G032082P05AtanP3 q11EdgeS000G032082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_bec194570a28ea6a : q11EdgeS000G032082P05AtanP4 = N3.frac (31252553276094331918505975570246090330458209550970659893578396754376017569344659681) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G032082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082P05AtanP4_exact : (q11EdgeS000G032082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G032082P05AtanP4 := by
  have hBridge1 : q11EdgeS000G032082P05AtanP4 = N3.frac (31252553276094331918505975570246090330458209550970659893578396754376017569344659681) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_bec194570a28ea6a
  have hBridge2 : q11EdgeS000G032082P05AtanP3 = N3.frac (74329999202302360608076563118399035976824278637020236838326089) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_eb353c6a1612a88a
  have hBridge3 : q11EdgeS000G032082P05AtanDown = N3.frac (20505043173) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20505043173 : Int) * (20505043173 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (420456795526593907929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G032082P05AtanDown * q11EdgeS000G032082P05AtanDown) = N3.frac (420456795526593907929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082P05AtanDown ^ 2) = (q11EdgeS000G032082P05AtanDown * q11EdgeS000G032082P05AtanDown) := pow_two q11EdgeS000G032082P05AtanDown
  have hBridge10 : (q11EdgeS000G032082P05AtanDown ^ 2) = N3.frac (420456795526593907929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (74329999202302360608076563118399035976824278637020236838326089 : Int) * (420456795526593907929 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (31252553276094331918505975570246090330458209550970659893578396754376017569344659681 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G032082P05AtanP3 * (q11EdgeS000G032082P05AtanDown ^ 2)) = N3.frac (31252553276094331918505975570246090330458209550970659893578396754376017569344659681) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (31252553276094331918505975570246090330458209550970659893578396754376017569344659681 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (31252553276094331918505975570246090330458209550970659893578396754376017569344659681 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G032082P05AtanP3 * (q11EdgeS000G032082P05AtanDown ^ 2)) = q11EdgeS000G032082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082P05AtanDown ^ 2) 3 q11EdgeS000G032082P05AtanP3 q11EdgeS000G032082P05AtanP4 q11EdgeS000G032082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_7567aa230ff45954 : q11EdgeS000G032082P05AtanP5 = N3.frac (13140348402490777078539009615626470132299442632589040382555045889162737770887662883596150487924352510649) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G032082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082P05AtanP5_exact : (q11EdgeS000G032082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G032082P05AtanP5 := by
  have hBridge1 : q11EdgeS000G032082P05AtanP5 = N3.frac (13140348402490777078539009615626470132299442632589040382555045889162737770887662883596150487924352510649) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7567aa230ff45954
  have hBridge2 : q11EdgeS000G032082P05AtanP4 = N3.frac (31252553276094331918505975570246090330458209550970659893578396754376017569344659681) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_bec194570a28ea6a
  have hBridge3 : q11EdgeS000G032082P05AtanDown = N3.frac (20505043173) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20505043173 : Int) * (20505043173 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (420456795526593907929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G032082P05AtanDown * q11EdgeS000G032082P05AtanDown) = N3.frac (420456795526593907929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082P05AtanDown ^ 2) = (q11EdgeS000G032082P05AtanDown * q11EdgeS000G032082P05AtanDown) := pow_two q11EdgeS000G032082P05AtanDown
  have hBridge10 : (q11EdgeS000G032082P05AtanDown ^ 2) = N3.frac (420456795526593907929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (31252553276094331918505975570246090330458209550970659893578396754376017569344659681 : Int) * (420456795526593907929 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (13140348402490777078539009615626470132299442632589040382555045889162737770887662883596150487924352510649 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G032082P05AtanP4 * (q11EdgeS000G032082P05AtanDown ^ 2)) = N3.frac (13140348402490777078539009615626470132299442632589040382555045889162737770887662883596150487924352510649) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13140348402490777078539009615626470132299442632589040382555045889162737770887662883596150487924352510649 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (13140348402490777078539009615626470132299442632589040382555045889162737770887662883596150487924352510649 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G032082P05AtanP4 * (q11EdgeS000G032082P05AtanDown ^ 2)) = q11EdgeS000G032082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082P05AtanDown ^ 2) 4 q11EdgeS000G032082P05AtanP4 q11EdgeS000G032082P05AtanP5 q11EdgeS000G032082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0fb1174ff9e26514 : q11EdgeS000G032082P05AtanP6 = N3.frac (5524948781414269564318185764628322380355900722088111614098279011740944729305003713697684153616781373534546822264639498035921) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G032082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082P05AtanP6_exact : (q11EdgeS000G032082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G032082P05AtanP6 := by
  have hBridge1 : q11EdgeS000G032082P05AtanP6 = N3.frac (5524948781414269564318185764628322380355900722088111614098279011740944729305003713697684153616781373534546822264639498035921) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_0fb1174ff9e26514
  have hBridge2 : q11EdgeS000G032082P05AtanP5 = N3.frac (13140348402490777078539009615626470132299442632589040382555045889162737770887662883596150487924352510649) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7567aa230ff45954
  have hBridge3 : q11EdgeS000G032082P05AtanDown = N3.frac (20505043173) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20505043173 : Int) * (20505043173 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (420456795526593907929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G032082P05AtanDown * q11EdgeS000G032082P05AtanDown) = N3.frac (420456795526593907929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082P05AtanDown ^ 2) = (q11EdgeS000G032082P05AtanDown * q11EdgeS000G032082P05AtanDown) := pow_two q11EdgeS000G032082P05AtanDown
  have hBridge10 : (q11EdgeS000G032082P05AtanDown ^ 2) = N3.frac (420456795526593907929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13140348402490777078539009615626470132299442632589040382555045889162737770887662883596150487924352510649 : Int) * (420456795526593907929 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (5524948781414269564318185764628322380355900722088111614098279011740944729305003713697684153616781373534546822264639498035921 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G032082P05AtanP5 * (q11EdgeS000G032082P05AtanDown ^ 2)) = N3.frac (5524948781414269564318185764628322380355900722088111614098279011740944729305003713697684153616781373534546822264639498035921) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5524948781414269564318185764628322380355900722088111614098279011740944729305003713697684153616781373534546822264639498035921 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (5524948781414269564318185764628322380355900722088111614098279011740944729305003713697684153616781373534546822264639498035921 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G032082P05AtanP5 * (q11EdgeS000G032082P05AtanDown ^ 2)) = q11EdgeS000G032082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082P05AtanDown ^ 2) 5 q11EdgeS000G032082P05AtanP5 q11EdgeS000G032082P05AtanP6 q11EdgeS000G032082P05AtanP5_exact hBridge19
def q11EdgeS000G032082P05AtanSeries : QI := ⟨((78181044569434963307527487883339799140283869509133813613198370918910739688336103348540720909520909834714613322891233634076355037431572050222343109961599883 : Rat) / (5005 * 2 ^ 507)), ((78181044571342232864283152320693849971882060594084439596342195124934318250732441981603979833475786877373870453379293488474179069418459795912610812949410933 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS000G032082P05AtanShifted : QI := ⟨((78181044569434963307527487883339799140283869509133813613198370918910739688336103348540720909520909834714613322891233634076355037431572050222343109961599883 : Rat) / (5005 * 2 ^ 507)), ((78181044571342232864283152320693849971882060594084439596342195124934318250732441981603979833475786877373870453379293488474179069418459795912610812949410933 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS000G032082P05AtanPositive : QI := ⟨((61338060191021719984662482945720811155367396580348769373849829826390035614649086289945347668445531480591204967915934074081475542203460150735387443576563581056935410514719 : Rat) / (95462799072265625 * 2 ^ 507)), ((61338060191058098264677302839225277640765201609680525805191462135500843485438980728562077303695591191606169031373926552463272269547673410721253845614290768042493385131233 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS000G032082P05AtanValue : QI := ⟨((1686117741373 : Rat) / 1099511627776), ((1686117741375 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_bda7a261be94e227 : q11EdgeS000G032082P05AtanSeries.lo = N3.frac (78181044569434963307527487883339799140283869509133813613198370918910739688336103348540720909520909834714613322891233634076355037431572050222343109961599883) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G032082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_df71b3ef69aa98f2 : q11EdgeS000G032082P05AtanSeries.hi = N3.frac (78181044571342232864283152320693849971882060594084439596342195124934318250732441981603979833475786877373870453379293488474179069418459795912610812949410933) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G032082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082P05AtanSeries_exact : atser q11EdgeS000G032082P05AtanRatio = q11EdgeS000G032082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G032082P05AtanRatio q11EdgeS000G032082P05AtanDown q11EdgeS000G032082P05AtanUp q11EdgeS000G032082P05AtanH0 q11EdgeS000G032082P05AtanP6 q11EdgeS000G032082P05AtanSeries
    q11EdgeS000G032082P05AtanDown_exact q11EdgeS000G032082P05AtanUp_exact q11EdgeS000G032082P05AtanH0_exact q11EdgeS000G032082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G032082P05AtanDown = N3.frac (20505043173) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G032082P05AtanUp = N3.frac (41010086347) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G032082P05AtanH0 = N3.frac (970415593581834077595345182961830329932456886103385112958547945002242908114800125813364530693545415880468504094612744373) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_413e961f7854f446
  have hBridge7 : q11EdgeS000G032082P05AtanP6 = N3.frac (5524948781414269564318185764628322380355900722088111614098279011740944729305003713697684153616781373534546822264639498035921) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_0fb1174ff9e26514
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (20505043173 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20505043173 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G032082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (20505043173 : Int) * (970415593581834077595345182961830329932456886103385112958547945002242908114800125813364530693545415880468504094612744373 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (19898413642147929469615185000469914926365862623511055482660507371661420412727048620068871442258032385065246483926761600084377815529 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G032082P05AtanDown * q11EdgeS000G032082P05AtanH0) = N3.frac (19898413642147929469615185000469914926365862623511055482660507371661420412727048620068871442258032385065246483926761600084377815529) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (20505043173 : Int) * (5524948781414269564318185764628322380355900722088111614098279011740944729305003713697684153616781373534546822264639498035921 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (113289313291513337414604299412737766707759871411718603357127926600747845566205899434296345040030066161628122197526390538507608809817333 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G032082P05AtanDown * q11EdgeS000G032082P05AtanP6) = N3.frac (113289313291513337414604299412737766707759871411718603357127926600747845566205899434296345040030066161628122197526390538507608809817333) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (113289313291513337414604299412737766707759871411718603357127926600747845566205899434296345040030066161628122197526390538507608809817333 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (113289313291513337414604299412737766707759871411718603357127926600747845566205899434296345040030066161628122197526390538507608809817333 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G032082P05AtanDown * q11EdgeS000G032082P05AtanP6) / (13 : Rat)) = N3.frac (113289313291513337414604299412737766707759871411718603357127926600747845566205899434296345040030066161628122197526390538507608809817333) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((19898413642147929469615185000469914926365862623511055482660507371661420412727048620068871442258032385065246483926761600084377815529 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (113289313291513337414604299412737766707759871411718603357127926600747845566205899434296345040030066161628122197526390538507608809817333 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (78181044569434963307527487883339799140283869509133813613198370918910739688336103348540720909520909834714613322891233634076355037431572050222343109961599883 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G032082P05AtanDown * q11EdgeS000G032082P05AtanH0) - ((q11EdgeS000G032082P05AtanDown * q11EdgeS000G032082P05AtanP6) / (13 : Rat))) = N3.frac (78181044569434963307527487883339799140283869509133813613198370918910739688336103348540720909520909834714613322891233634076355037431572050222343109961599883) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((19898413642147929469615185000469914926365862623511055482660507371661420412727048620068871442258032385065246483926761600084377815529 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (113289313291513337414604299412737766707759871411718603357127926600747845566205899434296345040030066161628122197526390538507608809817333 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (78181044569434963394760259117805068949529180056941893978173471905934064273324606831116561995499452399122799003714384578530009129526892764873201893520946293 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G032082P05AtanDown * q11EdgeS000G032082P05AtanH0) + ((q11EdgeS000G032082P05AtanDown * q11EdgeS000G032082P05AtanP6) / (13 : Rat))) = N3.frac (78181044569434963394760259117805068949529180056941893978173471905934064273324606831116561995499452399122799003714384578530009129526892764873201893520946293) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((41010086347 : Int) * 549755813888 - (20505043173 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G032082P05AtanUp - q11EdgeS000G032082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((78181044569434963394760259117805068949529180056941893978173471905934064273324606831116561995499452399122799003714384578530009129526892764873201893520946293 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (78181044571342232864283152320693849971882060594084439596342195124934318250732441981603979833475786877373870453379293488474179069418459795912610812949410933 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G032082P05AtanDown * q11EdgeS000G032082P05AtanH0) + ((q11EdgeS000G032082P05AtanDown * q11EdgeS000G032082P05AtanP6) / (13 : Rat))) + (q11EdgeS000G032082P05AtanUp - q11EdgeS000G032082P05AtanDown)) = N3.frac (78181044571342232864283152320693849971882060594084439596342195124934318250732441981603979833475786877373870453379293488474179069418459795912610812949410933) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G032082P05AtanSeries.lo = N3.frac (78181044569434963307527487883339799140283869509133813613198370918910739688336103348540720909520909834714613322891233634076355037431572050222343109961599883) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bda7a261be94e227
  have hBridge52 : q11EdgeS000G032082P05AtanSeries.hi = N3.frac (78181044571342232864283152320693849971882060594084439596342195124934318250732441981603979833475786877373870453379293488474179069418459795912610812949410933) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_df71b3ef69aa98f2
  have hInt53 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (78181044569434963307527487883339799140283869509133813613198370918910739688336103348540720909520909834714613322891233634076355037431572050222343109961599883 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (78181044569434963307527487883339799140283869509133813613198370918910739688336103348540720909520909834714613322891233634076355037431572050222343109961599883 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G032082P05AtanDown * q11EdgeS000G032082P05AtanH0) - ((q11EdgeS000G032082P05AtanDown * q11EdgeS000G032082P05AtanP6) / (13 : Rat))) = q11EdgeS000G032082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (78181044571342232864283152320693849971882060594084439596342195124934318250732441981603979833475786877373870453379293488474179069418459795912610812949410933 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (78181044571342232864283152320693849971882060594084439596342195124934318250732441981603979833475786877373870453379293488474179069418459795912610812949410933 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G032082P05AtanDown * q11EdgeS000G032082P05AtanH0) + ((q11EdgeS000G032082P05AtanDown * q11EdgeS000G032082P05AtanP6) / (13 : Rat))) + (q11EdgeS000G032082P05AtanUp - q11EdgeS000G032082P05AtanDown)) = q11EdgeS000G032082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_fe5621f39a30c295 : q11EdgeS000G032082P05AtanShifted.lo = N3.frac (78181044569434963307527487883339799140283869509133813613198370918910739688336103348540720909520909834714613322891233634076355037431572050222343109961599883) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G032082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7db4299c820548b9 : q11EdgeS000G032082P05AtanShifted.hi = N3.frac (78181044571342232864283152320693849971882060594084439596342195124934318250732441981603979833475786877373870453379293488474179069418459795912610812949410933) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G032082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082P05AtanShifted_exact : atanS q11EdgeS000G032082P05AtanReduced = q11EdgeS000G032082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G032082P05AtanReduced q11EdgeS000G032082P05AtanRatio q11EdgeS000G032082P05AtanIndex q11EdgeS000G032082P05AtanSeries q11EdgeS000G032082P05AtanShifted
    q11EdgeS000G032082P05AtanIndex_exact q11EdgeS000G032082P05AtanRatio_exact q11EdgeS000G032082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G032082P05AtanSeries.lo = N3.frac (78181044569434963307527487883339799140283869509133813613198370918910739688336103348540720909520909834714613322891233634076355037431572050222343109961599883) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bda7a261be94e227
  have hBridge5 : q11EdgeS000G032082P05AtanSeries.hi = N3.frac (78181044571342232864283152320693849971882060594084439596342195124934318250732441981603979833475786877373870453379293488474179069418459795912610812949410933) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_df71b3ef69aa98f2
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (78181044569434963307527487883339799140283869509133813613198370918910739688336103348540720909520909834714613322891233634076355037431572050222343109961599883 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (78181044569434963307527487883339799140283869509133813613198370918910739688336103348540720909520909834714613322891233634076355037431572050222343109961599883 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G032082P05AtanSeries.lo) = N3.frac (78181044569434963307527487883339799140283869509133813613198370918910739688336103348540720909520909834714613322891233634076355037431572050222343109961599883) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (78181044571342232864283152320693849971882060594084439596342195124934318250732441981603979833475786877373870453379293488474179069418459795912610812949410933 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (78181044571342232864283152320693849971882060594084439596342195124934318250732441981603979833475786877373870453379293488474179069418459795912610812949410933 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G032082P05AtanSeries.hi) = N3.frac (78181044571342232864283152320693849971882060594084439596342195124934318250732441981603979833475786877373870453379293488474179069418459795912610812949410933) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G032082P05AtanShifted.lo = N3.frac (78181044569434963307527487883339799140283869509133813613198370918910739688336103348540720909520909834714613322891233634076355037431572050222343109961599883) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fe5621f39a30c295
  have hBridge17 : q11EdgeS000G032082P05AtanShifted.hi = N3.frac (78181044571342232864283152320693849971882060594084439596342195124934318250732441981603979833475786877373870453379293488474179069418459795912610812949410933) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7db4299c820548b9
  have hInt18 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (78181044569434963307527487883339799140283869509133813613198370918910739688336103348540720909520909834714613322891233634076355037431572050222343109961599883 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (78181044569434963307527487883339799140283869509133813613198370918910739688336103348540720909520909834714613322891233634076355037431572050222343109961599883 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G032082P05AtanSeries.lo) = q11EdgeS000G032082P05AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (78181044571342232864283152320693849971882060594084439596342195124934318250732441981603979833475786877373870453379293488474179069418459795912610812949410933 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (78181044571342232864283152320693849971882060594084439596342195124934318250732441981603979833475786877373870453379293488474179069418459795912610812949410933 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G032082P05AtanSeries.hi) = q11EdgeS000G032082P05AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G032082P05AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_e06276be88174693 : q11EdgeS000G032082P05AtanPositive.lo = N3.frac (61338060191021719984662482945720811155367396580348769373849829826390035614649086289945347668445531480591204967915934074081475542203460150735387443576563581056935410514719) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G032082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8a019cdc2434b9f2 : q11EdgeS000G032082P05AtanPositive.hi = N3.frac (61338060191058098264677302839225277640765201609680525805191462135500843485438980728562077303695591191606169031373926552463272269547673410721253845614290768042493385131233) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G032082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082P05AtanPositive_exact : atanP q11EdgeS000G032082P05AtanMagnitude = q11EdgeS000G032082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G032082P05AtanMagnitude q11EdgeS000G032082P05AtanReduced q11EdgeS000G032082P05AtanShifted q11EdgeS000G032082P05AtanPositive
    q11EdgeS000G032082P05AtanReduced_exact q11EdgeS000G032082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G032082P05AtanMagnitude = N3.frac (29196981676958209) (1089002343750000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1089002343750000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1089002343749999 rfl
  have hInt7 : (1 : Int) * 1089002343750000 < (29196981676958209 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28107979333208208 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G032082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G032082P05AtanShifted.lo = N3.frac (78181044569434963307527487883339799140283869509133813613198370918910739688336103348540720909520909834714613322891233634076355037431572050222343109961599883) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fe5621f39a30c295
  have hBridge24 : q11EdgeS000G032082P05AtanShifted.hi = N3.frac (78181044571342232864283152320693849971882060594084439596342195124934318250732441981603979833475786877373870453379293488474179069418459795912610812949410933) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7db4299c820548b9
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (78181044571342232864283152320693849971882060594084439596342195124934318250732441981603979833475786877373870453379293488474179069418459795912610812949410933 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (61338060191021719984662482945720811155367396580348769373849829826390035614649086289945347668445531480591204967915934074081475542203460150735387443576563581056935410514719 : Int) * 100000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G032082P05AtanShifted.hi) = N3.frac (61338060191021719984662482945720811155367396580348769373849829826390035614649086289945347668445531480591204967915934074081475542203460150735387443576563581056935410514719) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (78181044569434963307527487883339799140283869509133813613198370918910739688336103348540720909520909834714613322891233634076355037431572050222343109961599883 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (61338060191058098264677302839225277640765201609680525805191462135500843485438980728562077303695591191606169031373926552463272269547673410721253845614290768042493385131233 : Int) * 200000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G032082P05AtanShifted.lo) = N3.frac (61338060191058098264677302839225277640765201609680525805191462135500843485438980728562077303695591191606169031373926552463272269547673410721253845614290768042493385131233) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G032082P05AtanPositive.lo = N3.frac (61338060191021719984662482945720811155367396580348769373849829826390035614649086289945347668445531480591204967915934074081475542203460150735387443576563581056935410514719) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e06276be88174693
  have hBridge46 : q11EdgeS000G032082P05AtanPositive.hi = N3.frac (61338060191058098264677302839225277640765201609680525805191462135500843485438980728562077303695591191606169031373926552463272269547673410721253845614290768042493385131233) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8a019cdc2434b9f2
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (61338060191021719984662482945720811155367396580348769373849829826390035614649086289945347668445531480591204967915934074081475542203460150735387443576563581056935410514719 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (61338060191021719984662482945720811155367396580348769373849829826390035614649086289945347668445531480591204967915934074081475542203460150735387443576563581056935410514719 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G032082P05AtanShifted.hi) = q11EdgeS000G032082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (61338060191058098264677302839225277640765201609680525805191462135500843485438980728562077303695591191606169031373926552463272269547673410721253845614290768042493385131233 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (61338060191058098264677302839225277640765201609680525805191462135500843485438980728562077303695591191606169031373926552463272269547673410721253845614290768042493385131233 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G032082P05AtanShifted.lo) = q11EdgeS000G032082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G032082P05AtanValue_exact : atanI q11EdgeS000G032082P05AtanArgument = q11EdgeS000G032082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G032082P05AtanArgument q11EdgeS000G032082P05AtanMagnitude q11EdgeS000G032082P05AtanPositive q11EdgeS000G032082P05AtanValue
    q11EdgeS000G032082P05AtanMagnitude_exact q11EdgeS000G032082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G032082P05AtanArgument = N3.frac (29196981676958209) (1089002343750000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1089002343750000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1089002343749999 rfl
  have hInt7 : (0 : Int) * 1089002343750000 ≤ (29196981676958209 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29196981676958209 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G032082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G032082P05AtanPositive.lo = N3.frac (61338060191021719984662482945720811155367396580348769373849829826390035614649086289945347668445531480591204967915934074081475542203460150735387443576563581056935410514719) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e06276be88174693
  have hBridge10 : q11EdgeS000G032082P05AtanPositive.hi = N3.frac (61338060191058098264677302839225277640765201609680525805191462135500843485438980728562077303695591191606169031373926552463272269547673410721253845614290768042493385131233) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8a019cdc2434b9f2
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1686117741373 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (61338060191021719984662482945720811155367396580348769373849829826390035614649086289945347668445531480591204967915934074081475542203460150735387443576563581056935410514719 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 29758703497318803099510509356892475233903958730896729735516672909933076906638067003327186749444023197864208450509917415585239976161194484252246456776371749133473697234944 rfl
  have hInt13 : (61338060191021719984662482945720811155367396580348769373849829826390035614649086289945347668445531480591204967915934074081475542203460150735387443576563581056935410514719 : Int) * 1099511627776 < ((1686117741373 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 10239636328169942162735619629001406008391679551441012626211533382354886108511825934150271287887886730212422052562441362249555846622390457720188310276428250866526302765055 rfl
  have hBridge14 : (rdn q11EdgeS000G032082P05AtanPositive.lo) = N3.frac (1686117741373) 1099511627776 := root129_rdn_cert (1686117741373 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1686117741375 : Int)-1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) < (61338060191058098264677302839225277640765201609680525805191462135500843485438980728562077303695591191606169031373926552463272269547673410721253845614290768042493385131233 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 29758705546615808347827294857176936689647259802153911121086423784234630986178289105341630371371407776628247250171368727536015094521064000449674415623943023354471207927807 rfl
  have hInt17 : (61338060191058098264677302839225277640765201609680525805191462135500843485438980728562077303695591191606169031373926552463272269547673410721253845614290768042493385131233 : Int) * 1099511627776 ≤ (1686117741375 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 10239634278872936914418834128716944552648378480183831240641782508053332028971603832135827665960502151448383252900990050298780728262520941522760351428856976645528792072192 rfl
  have hBridge18 : (rup q11EdgeS000G032082P05AtanPositive.hi) = N3.frac (1686117741375) 1099511627776 := root129_rup_cert (1686117741375 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G032082P05AtanValue.lo = N3.frac (1686117741373) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G032082P05AtanValue.hi = N3.frac (1686117741375) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1686117741373 : Int) * 1099511627776 = (1686117741373 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G032082P05AtanPositive.lo) = q11EdgeS000G032082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1686117741375 : Int) * 1099511627776 = (1686117741375 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G032082P05AtanPositive.hi) = q11EdgeS000G032082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G032082P05 : EV := ⟨⟨((-869554538705 : Rat) / 1099511627776), ((-434777269351 : Rat) / 549755813888)⟩, ⟨((468215802171 : Rat) / 1099511627776), ((117053950543 : Rat) / 274877906944)⟩, ⟨((1686117741373 : Rat) / 1099511627776), ((1686117741375 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G032082P05AtU_exact : edge q11EdgeS000G032082P05U q11EdgeS000G032082Y = q11EdgeS000G032082P05 := by
  refine q11Edge082_exact q11EdgeS000G032082P05U q11EdgeS000G032082Y q11EdgeS000G032082P05LogArgument q11EdgeS000G032082P05AtanArgument q11EdgeS000G032082P05LogValue q11EdgeS000G032082P05AtanValue q11EdgeS000G032082P05
    q11EdgeS000G032082P05LogArgument_exact q11EdgeS000G032082P05AtanArgument_exact q11EdgeS000G032082P05LogValue_exact q11EdgeS000G032082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G032082P05U = N3.frac (29196981676958209) (19085342830205000) := rfl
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
  have hInt18 : (0 : Int) * 19085342830205000 ≤ (29196981676958209 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29196981676958209 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G032082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (3817068566041 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3817068566040 rfl
  have hInt22 : (0 : Int) * 3817068566041 ≤ (217800468750 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 217800468750 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G032082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G032082P05LogValue.lo = N3.frac (468215802171) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G032082P05LogValue.hi = N3.frac (117053950543) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (468215802171 : Int) * (1099511627776 : Int) = (468215802171 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082P05LogValue.lo) = N3.frac (468215802171) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (117053950543 : Int) * (274877906944 : Int) = (117053950543 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082P05LogValue.hi) = N3.frac (117053950543) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G032082P05AtanValue.lo = N3.frac (1686117741373) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G032082P05AtanValue.hi = N3.frac (1686117741375) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((468215802171 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-631295825605 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082P05LogValue.lo) - (1 : Rat)) = N3.frac (-631295825605) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (19085342830205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (4196911272380342065954816000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (29196981676958209 : Int) * (-631295825605 : Int) * (4196911272380342065954816000 : Int) = (-3686386530585877991147428289 : Int) * 19085342830205000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G032082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082P05LogValue.lo) - (1 : Rat))) = N3.frac (-3686386530585877991147428289) (4196911272380342065954816000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (3817068566041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2098455636190171032977408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (217800468750 : Int) * (1686117741373 : Int) * (2098455636190171032977408 : Int) = (183618617219365334296875 : Int) * 3817068566041 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G032082Y * q11EdgeS000G032082P05AtanValue.lo) = N3.frac (183618617219365334296875) (2098455636190171032977408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (4196911272380342065954816000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2098455636190171032977408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (4196911272380342065954816000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-3686386530585877991147428289 : Int) * 2098455636190171032977408 + (183618617219365334296875 : Int) * 4196911272380342065954816000) * (4196911272380342065954816000 : Int) = (-3319149296147147322553678289 : Int) * 4196911272380342065954816000 * 2098455636190171032977408 := rfl
  have hBridge57 : ((q11EdgeS000G032082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS000G032082Y * q11EdgeS000G032082P05AtanValue.lo)) = N3.frac (-3319149296147147322553678289) (4196911272380342065954816000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((117053950543 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-157823956401 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082P05LogValue.hi) - (1 : Rat)) = N3.frac (-157823956401) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (19085342830205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5246139090475427582443520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (29196981676958209 : Int) * (-157823956401 : Int) * (5246139090475427582443520000 : Int) = (-4607983163225048243515045809 : Int) * 19085342830205000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS000G032082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082P05LogValue.hi) - (1 : Rat))) = N3.frac (-4607983163225048243515045809) (5246139090475427582443520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (3817068566041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2098455636190171032977408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (217800468750 : Int) * (1686117741375 : Int) * (2098455636190171032977408 : Int) = (183618617219583134765625 : Int) * 3817068566041 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G032082Y * q11EdgeS000G032082P05AtanValue.hi) = N3.frac (183618617219583134765625) (2098455636190171032977408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5246139090475427582443520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2098455636190171032977408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5246139090475427582443520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-4607983163225048243515045809 : Int) * 2098455636190171032977408 + (183618617219583134765625 : Int) * 5246139090475427582443520000) * (5246139090475427582443520000 : Int) = (-4148936620176090406600983309 : Int) * 5246139090475427582443520000 * 2098455636190171032977408 := rfl
  have hBridge77 : ((q11EdgeS000G032082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS000G032082Y * q11EdgeS000G032082P05AtanValue.hi)) = N3.frac (-4148936620176090406600983309) (5246139090475427582443520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (4196911272380342065954816000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-869554538705 : Int) * 4196911272380342065954816000 ≤ (-3319149296147147322553678289 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2188314631571779578532724736 rfl
  have hInt80 : (-3319149296147147322553678289 : Int) * 1099511627776 < ((-869554538705 : Int)+1) * 4196911272380342065954816000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2008596640808562487422091263 rfl
  have hBridge81 : (rdn ((q11EdgeS000G032082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS000G032082Y * q11EdgeS000G032082P05AtanValue.lo))) = N3.frac (-869554538705) 1099511627776 := root129_rdn_cert (-869554538705 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5246139090475427582443520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-869554538702 : Int)-1) * 5246139090475427582443520000 < (-4148936620176090406600983309 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 867405690772681750757769215 rfl
  have hInt84 : (-4148936620176090406600983309 : Int) * 1099511627776 ≤ (-869554538702 : Int) * 5246139090475427582443520000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4378733399702745831685750784 rfl
  have hBridge85 : (rup ((q11EdgeS000G032082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS000G032082Y * q11EdgeS000G032082P05AtanValue.hi))) = N3.frac (-869554538702) 1099511627776 := root129_rup_cert (-869554538702 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G032082P05.g.lo = N3.frac (-869554538705) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-869554538705 : Int) * 1099511627776 = (-869554538705 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G032082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS000G032082Y * q11EdgeS000G032082P05AtanValue.lo))) = q11EdgeS000G032082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G032082P05.g.hi = N3.frac (-434777269351) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-869554538702 : Int) * 549755813888 = (-434777269351 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G032082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS000G032082Y * q11EdgeS000G032082P05AtanValue.hi))) = q11EdgeS000G032082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G032082P05.l.lo = N3.frac (468215802171) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (468215802171 : Int) * 1099511627776 = (468215802171 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082P05LogValue.lo) = q11EdgeS000G032082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G032082P05.l.hi = N3.frac (117053950543) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (117053950543 : Int) * 274877906944 = (117053950543 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082P05LogValue.hi) = q11EdgeS000G032082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G032082P05.a.lo = N3.frac (1686117741373) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1686117741373 : Int) * 1099511627776 = (1686117741373 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G032082P05AtanValue.lo = q11EdgeS000G032082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G032082P05.a.hi = N3.frac (1686117741375) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1686117741375 : Int) * 1099511627776 = (1686117741375 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G032082P05AtanValue.hi = q11EdgeS000G032082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G032082P05_exact : edge (q11EdgeS000G032082X - pinnedEdge 5) q11EdgeS000G032082Y = q11EdgeS000G032082P05 := by
  rw [q11EdgeS000G032082P05U_exact]
  exact q11EdgeS000G032082P05AtU_exact

end Li2Lean.P0.Q11Data
end
