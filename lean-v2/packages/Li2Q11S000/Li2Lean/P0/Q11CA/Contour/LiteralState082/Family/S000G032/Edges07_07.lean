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
def q11EdgeS000G032082P07U : Rat := ((24425645969406959 : Rat) / 19085342830205000)
def q11EdgeS000G032082P07LogArgument : Rat := ((597798107127499415041024657627681 : Rat) / 364250310946457399460342025000000)
def q11EdgeS000G032082P07AtanArgument : Rat := ((24425645969406959 : Rat) / 1089002343750000)
theorem q11EdgeS000G032082P07U_exact : q11EdgeS000G032082X - pinnedEdge 7 = q11EdgeS000G032082P07U := by
  have hBridge1 : q11EdgeS000G032082X = N3.frac (5737082081673448) (2385667853775625) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (2385667853775625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19085342830205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((5737082081673448 : Int) * 32 - (36 : Int) * 2385667853775625) * (19085342830205000 : Int) = (24425645969406959 : Int) * 2385667853775625 * 32 := rfl
  have hBridge7 : (q11EdgeS000G032082X - pinnedEdge 7) = N3.frac (24425645969406959) (19085342830205000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G032082P07U = N3.frac (24425645969406959) (19085342830205000) := rfl
  have hInt9 : (19085342830205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19085342830205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (24425645969406959 : Int) * 19085342830205000 = (24425645969406959 : Int) * 19085342830205000 := rfl
  have hBridge12 : (q11EdgeS000G032082X - pinnedEdge 7) = q11EdgeS000G032082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G032082P07LogArgument_exact : q11EdgeS000G032082P07U ^ 2 + q11EdgeS000G032082Y ^ 2 = q11EdgeS000G032082P07LogArgument := by
  have hBridge1 : q11EdgeS000G032082P07U = N3.frac (24425645969406959) (19085342830205000) := rfl
  have hInt2 : (19085342830205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (19085342830205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (364250310946457399460342025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24425645969406959 : Int) * (24425645969406959 : Int) * (364250310946457399460342025000000 : Int) = (596612181022806421876962157627681 : Int) * 19085342830205000 * 19085342830205000 := rfl
  have hBridge6 : (q11EdgeS000G032082P07U * q11EdgeS000G032082P07U) = N3.frac (596612181022806421876962157627681) (364250310946457399460342025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P07U ^ 2) = (q11EdgeS000G032082P07U * q11EdgeS000G032082P07U) := pow_two q11EdgeS000G032082P07U
  have hBridge8 : (q11EdgeS000G032082P07U ^ 2) = N3.frac (596612181022806421876962157627681) (364250310946457399460342025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((596612181022806421876962157627681 : Int) * 14570012437858295978413681 + (47437044187719726562500 : Int) * 364250310946457399460342025000000) * (364250310946457399460342025000000 : Int) = (597798107127499415041024657627681 : Int) * 364250310946457399460342025000000 * 14570012437858295978413681 := rfl
  have hBridge21 : ((q11EdgeS000G032082P07U ^ 2) + (q11EdgeS000G032082Y ^ 2)) = N3.frac (597798107127499415041024657627681) (364250310946457399460342025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G032082P07LogArgument = N3.frac (597798107127499415041024657627681) (364250310946457399460342025000000) := rfl
  have hInt23 : (364250310946457399460342025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (364250310946457399460342025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (597798107127499415041024657627681 : Int) * 364250310946457399460342025000000 = (597798107127499415041024657627681 : Int) * 364250310946457399460342025000000 := rfl
  have hBridge26 : ((q11EdgeS000G032082P07U ^ 2) + (q11EdgeS000G032082Y ^ 2)) = q11EdgeS000G032082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G032082P07AtanArgument_exact : q11EdgeS000G032082P07U / q11EdgeS000G032082Y = q11EdgeS000G032082P07AtanArgument := by
  have hBridge1 : q11EdgeS000G032082P07U = N3.frac (24425645969406959) (19085342830205000) := rfl
  have hBridge2 : q11EdgeS000G032082Y = N3.frac (217800468750) (3817068566041) := rfl
  have hInt3 : (19085342830205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3817068566041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1089002343750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (217800468750 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24425645969406959 : Int) * 3817068566041 * (1089002343750000 : Int) = (24425645969406959 : Int) * 19085342830205000 * (217800468750 : Int) := rfl
  have hBridge8 : (q11EdgeS000G032082P07U / q11EdgeS000G032082Y) = N3.frac (24425645969406959) (1089002343750000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G032082P07AtanArgument = N3.frac (24425645969406959) (1089002343750000) := rfl
  have hInt10 : (1089002343750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1089002343750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24425645969406959 : Int) * 1089002343750000 = (24425645969406959 : Int) * 1089002343750000 := rfl
  have hBridge13 : (q11EdgeS000G032082P07U / q11EdgeS000G032082Y) = q11EdgeS000G032082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G032082P07LogK : Int := 1
def q11EdgeS000G032082P07LogDown : Rat := ((902244898763 : Rat) / 1099511627776)
def q11EdgeS000G032082P07LogUp : Rat := ((225561224691 : Rat) / 274877906944)
def q11EdgeS000G032082P07LogY : Rat := ((-197266729013 : Rat) / 2001756526539)
theorem q11EdgeS000G032082P07LogK_exact : logRed q11EdgeS000G032082P07LogArgument = q11EdgeS000G032082P07LogK := by
  have hBridge1 : q11EdgeS000G032082P07LogArgument = N3.frac (597798107127499415041024657627681) (364250310946457399460342025000000) := rfl
  have hInt2 : (364250310946457399460342025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-107517530788328468726511462317279 : Int) * 597798107127499415041024657627681 + (176454966424814545626035433960843 : Int) * 364250310946457399460342025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G032082P07LogArgument.num = (597798107127499415041024657627681 : Int) ∧ q11EdgeS000G032082P07LogArgument.den = (364250310946457399460342025000000 : Nat) := N3.canonical hInt2 (-107517530788328468726511462317279) (176454966424814545626035433960843) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 108 ≤ 597798107127499415041024657627681 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (597798107127499415041024657627681 : Nat) < 2 ^ (108 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 597798107127499415041024657627681 = 108 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 108 ≤ 364250310946457399460342025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (364250310946457399460342025000000 : Nat) < 2 ^ (108 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 364250310946457399460342025000000 = 108 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (364250310946457399460342025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (364250310946457399460342025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (597798107127499415041024657627681 : Int) * 1 * (364250310946457399460342025000000 : Int) = (597798107127499415041024657627681 : Int) * 364250310946457399460342025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS000G032082P07LogArgument / pow2z (0 : Int)) = N3.frac (597798107127499415041024657627681) (364250310946457399460342025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (364250310946457399460342025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 364250310946457399460342024999999 rfl
  have hInt41 : (4 : Int) * 364250310946457399460342025000000 < (597798107127499415041024657627681 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 336393077596668647281705872883042 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G032082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (108 : Int) - 108 = 0 := rfl
  have he : (Nat.log2 q11EdgeS000G032082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G032082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 597798107127499415041024657627681 : Int) - (Nat.log2 364250310946457399460342025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G032082P07LogArgument (0) he hBridge42
theorem q11EdgeS000G032082P07LogDown_exact : rdn (q11EdgeS000G032082P07LogArgument / pow2z q11EdgeS000G032082P07LogK) = q11EdgeS000G032082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G032082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G032082P07LogK]
  have hBridge8 : pow2z q11EdgeS000G032082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082P07LogArgument = N3.frac (597798107127499415041024657627681) (364250310946457399460342025000000) := rfl
  have hInt10 : (364250310946457399460342025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (728500621892914798920684050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (597798107127499415041024657627681 : Int) * 1 * (728500621892914798920684050000000 : Int) = (597798107127499415041024657627681 : Int) * 364250310946457399460342025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G032082P07LogArgument / pow2z q11EdgeS000G032082P07LogK) = N3.frac (597798107127499415041024657627681) (728500621892914798920684050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (728500621892914798920684050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (902244898763 : Int) * 728500621892914798920684050000000 ≤ (597798107127499415041024657627681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 613055225067756768205800716067456 rfl
  have hInt18 : (597798107127499415041024657627681 : Int) * 1099511627776 < ((902244898763 : Int)+1) * 728500621892914798920684050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 115445396825158030714883333932543 rfl
  have hBridge19 : (rdn (q11EdgeS000G032082P07LogArgument / pow2z q11EdgeS000G032082P07LogK)) = N3.frac (902244898763) 1099511627776 := root129_rdn_cert (902244898763 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G032082P07LogDown = N3.frac (902244898763) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (902244898763 : Int) * 1099511627776 = (902244898763 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G032082P07LogArgument / pow2z q11EdgeS000G032082P07LogK)) = q11EdgeS000G032082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G032082P07LogUp_exact : rup (q11EdgeS000G032082P07LogArgument / pow2z q11EdgeS000G032082P07LogK) = q11EdgeS000G032082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G032082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G032082P07LogK]
  have hBridge8 : pow2z q11EdgeS000G032082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082P07LogArgument = N3.frac (597798107127499415041024657627681) (364250310946457399460342025000000) := rfl
  have hInt10 : (364250310946457399460342025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (728500621892914798920684050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (597798107127499415041024657627681 : Int) * 1 * (728500621892914798920684050000000 : Int) = (597798107127499415041024657627681 : Int) * 364250310946457399460342025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G032082P07LogArgument / pow2z q11EdgeS000G032082P07LogK) = N3.frac (597798107127499415041024657627681) (728500621892914798920684050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (728500621892914798920684050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((902244898764 : Int)-1) * 728500621892914798920684050000000 < (597798107127499415041024657627681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 613055225067756768205800716067455 rfl
  have hInt18 : (597798107127499415041024657627681 : Int) * 1099511627776 ≤ (902244898764 : Int) * 728500621892914798920684050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 115445396825158030714883333932544 rfl
  have hBridge19 : (rup (q11EdgeS000G032082P07LogArgument / pow2z q11EdgeS000G032082P07LogK)) = N3.frac (902244898764) 1099511627776 := root129_rup_cert (902244898764 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G032082P07LogUp = N3.frac (225561224691) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (902244898764 : Int) * 274877906944 = (225561224691 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G032082P07LogArgument / pow2z q11EdgeS000G032082P07LogK)) = q11EdgeS000G032082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G032082P07LogY_exact : logCoordinate q11EdgeS000G032082P07LogDown = q11EdgeS000G032082P07LogY := by
  have hBridge1 : q11EdgeS000G032082P07LogDown = N3.frac (902244898763) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((902244898763 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-197266729013 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G032082P07LogDown - (1 : Rat)) = N3.frac (-197266729013) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((902244898763 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2001756526539 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G032082P07LogDown + (1 : Rat)) = N3.frac (2001756526539) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2001756526539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2001756526539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-197266729013 : Int) * 1099511627776 * (2001756526539 : Int) = (-197266729013 : Int) * 1099511627776 * (2001756526539 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G032082P07LogDown - (1 : Rat)) / (q11EdgeS000G032082P07LogDown + (1 : Rat))) = N3.frac (-197266729013) (2001756526539) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G032082P07LogDown = ((q11EdgeS000G032082P07LogDown - (1 : Rat)) / (q11EdgeS000G032082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G032082P07LogDown = N3.frac (-197266729013) (2001756526539) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G032082P07LogY = N3.frac (-197266729013) (2001756526539) := rfl
  have hInt23 : (2001756526539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2001756526539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-197266729013 : Int) * 2001756526539 = (-197266729013 : Int) * 2001756526539 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G032082P07LogDown = q11EdgeS000G032082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G032082P07LogH0 : Rat := ((19000533623491157164244806768347833706729050503133695690358453114503951991077849679985883036405236570672164495197322596148092 : Rat) / 18938865786371260744350278906882644868584800700194059236281221174215213618121467473632864663348696431514008294041982697237685)
def q11EdgeS000G032082P07LogH1 : Rat := ((1584714493526920825612816699691115002045125148937274425818209087295026313279080345669723280984199103 : Rat) / 4726410735002802081648565028083507622830313271515760264564214344216532164591342618263230543397155485)
def q11EdgeS000G032082P07LogH2 : Rat := ((237554863362796006053466159880060819780814176034185552926918482106360548832 : Rat) / 1179529898354590655132367608296939941748851468339860007171873016074454137285)
def q11EdgeS000G032082P07LogH3 : Rat := ((8474465804853040475473165775459821944360460306475 : Rat) / 58873037453507143297252402082580530583124831300617)
def q11EdgeS000G032082P07LogH4 : Rat := ((1645464761790211100299676 : Rat) / 14692440368985434774834577)
def q11EdgeS000G032082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G032082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G032082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G032082P07LogP1 : Rat := ((38914162375488375954169 : Rat) / 4007029191541482211318521)
def q11EdgeS000G032082P07LogP2 : Rat := ((1514312033385875122986394559455360481188480561 : Rat) / 16056282941865584535614291477067417431761317627441)
def q11EdgeS000G032082P07LogP3 : Rat := ((58928184354333919151580078149418049996905787606247371544109683408809 : Rat) / 64337994455704944825401869543469451368119171000356000391193073604061134761)
def q11EdgeS000G032082P07LogP4 : Rat := ((2293140934457263773096203963877737732945693694406082992204238209523539756867744603874874721 : Rat) / 257804221909243749908103546986373143063471632991768741703502600593629027159527779177994393276208481)
def q11EdgeS000G032082P07LogP5 : Rat := ((89235658673349109856380396031795696509803741655716430811426762327653844907621261786843620117433215251553712661849 : Rat) / 1033029042892977858782742485829962447377352765465130503797157518593557106442989134925428981637201623537127725129562692576601)
def q11EdgeS000G032082P07LogP6 : Rat := ((3472530911298364895963395733165059975273377906718543880945350918429676289488270986097516347367834197382929255886896561512359962218798481 : Rat) / 4139377530582320219561069798875602759503036078905260216811851608637856171925838963273482042947395824411836366515318625742224538935275634747002527121)
theorem q11EdgeS000G032082P07LogH6_exact : hsum (q11EdgeS000G032082P07LogY ^ 2) 6 0 = q11EdgeS000G032082P07LogH6 := by
  have hBridge1 : q11EdgeS000G032082P07LogY = N3.frac (-197266729013) (2001756526539) := rfl
  have hInt2 : (2001756526539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2001756526539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4007029191541482211318521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-197266729013 : Int) * (-197266729013 : Int) * (4007029191541482211318521 : Int) = (38914162375488375954169 : Int) * 2001756526539 * 2001756526539 := rfl
  have hBridge6 : (q11EdgeS000G032082P07LogY * q11EdgeS000G032082P07LogY) = N3.frac (38914162375488375954169) (4007029191541482211318521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P07LogY ^ 2) = (q11EdgeS000G032082P07LogY * q11EdgeS000G032082P07LogY) := pow_two q11EdgeS000G032082P07LogY
  have hBridge8 : (q11EdgeS000G032082P07LogY ^ 2) = N3.frac (38914162375488375954169) (4007029191541482211318521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G032082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G032082P07LogH5_exact : hsum (q11EdgeS000G032082P07LogY ^ 2) 5 1 = q11EdgeS000G032082P07LogH5 := by
  have hBridge1 : q11EdgeS000G032082P07LogY = N3.frac (-197266729013) (2001756526539) := rfl
  have hInt2 : (2001756526539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2001756526539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4007029191541482211318521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-197266729013 : Int) * (-197266729013 : Int) * (4007029191541482211318521 : Int) = (38914162375488375954169 : Int) * 2001756526539 * 2001756526539 := rfl
  have hBridge6 : (q11EdgeS000G032082P07LogY * q11EdgeS000G032082P07LogY) = N3.frac (38914162375488375954169) (4007029191541482211318521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P07LogY ^ 2) = (q11EdgeS000G032082P07LogY * q11EdgeS000G032082P07LogY) := pow_two q11EdgeS000G032082P07LogY
  have hBridge8 : (q11EdgeS000G032082P07LogY ^ 2) = N3.frac (38914162375488375954169) (4007029191541482211318521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G032082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4007029191541482211318521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38914162375488375954169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4007029191541482211318521 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G032082P07LogY ^ 2) * q11EdgeS000G032082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G032082P07LogY ^ 2) * q11EdgeS000G032082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G032082P07LogY ^ 2) * q11EdgeS000G032082P07LogH6)) = q11EdgeS000G032082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G032082P07LogY ^ 2) 5 0 q11EdgeS000G032082P07LogH6 q11EdgeS000G032082P07LogH5 q11EdgeS000G032082P07LogH6_exact hBridge32
theorem q11EdgeS000G032082P07LogH4_exact : hsum (q11EdgeS000G032082P07LogY ^ 2) 4 2 = q11EdgeS000G032082P07LogH4 := by
  have hBridge1 : q11EdgeS000G032082P07LogY = N3.frac (-197266729013) (2001756526539) := rfl
  have hInt2 : (2001756526539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2001756526539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4007029191541482211318521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-197266729013 : Int) * (-197266729013 : Int) * (4007029191541482211318521 : Int) = (38914162375488375954169 : Int) * 2001756526539 * 2001756526539 := rfl
  have hBridge6 : (q11EdgeS000G032082P07LogY * q11EdgeS000G032082P07LogY) = N3.frac (38914162375488375954169) (4007029191541482211318521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P07LogY ^ 2) = (q11EdgeS000G032082P07LogY * q11EdgeS000G032082P07LogY) := pow_two q11EdgeS000G032082P07LogY
  have hBridge8 : (q11EdgeS000G032082P07LogY ^ 2) = N3.frac (38914162375488375954169) (4007029191541482211318521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082P07LogH4 = N3.frac (1645464761790211100299676) (14692440368985434774834577) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G032082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4007029191541482211318521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (44077321106956304324503731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38914162375488375954169 : Int) * (1 : Int) * (44077321106956304324503731 : Int) = (38914162375488375954169 : Int) * 4007029191541482211318521 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G032082P07LogY ^ 2) * q11EdgeS000G032082P07LogH5) = N3.frac (38914162375488375954169) (44077321106956304324503731) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (44077321106956304324503731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14692440368985434774834577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 44077321106956304324503731 + (38914162375488375954169 : Int) * 9) * (14692440368985434774834577 : Int) = (1645464761790211100299676 : Int) * 9 * 44077321106956304324503731 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G032082P07LogY ^ 2) * q11EdgeS000G032082P07LogH5)) = N3.frac (1645464761790211100299676) (14692440368985434774834577) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14692440368985434774834577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14692440368985434774834577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1645464761790211100299676 : Int) * 14692440368985434774834577 = (1645464761790211100299676 : Int) * 14692440368985434774834577 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G032082P07LogY ^ 2) * q11EdgeS000G032082P07LogH5)) = q11EdgeS000G032082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G032082P07LogY ^ 2) 4 1 q11EdgeS000G032082P07LogH5 q11EdgeS000G032082P07LogH4 q11EdgeS000G032082P07LogH5_exact hBridge32
theorem q11EdgeS000G032082P07LogH3_exact : hsum (q11EdgeS000G032082P07LogY ^ 2) 3 3 = q11EdgeS000G032082P07LogH3 := by
  have hBridge1 : q11EdgeS000G032082P07LogY = N3.frac (-197266729013) (2001756526539) := rfl
  have hInt2 : (2001756526539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2001756526539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4007029191541482211318521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-197266729013 : Int) * (-197266729013 : Int) * (4007029191541482211318521 : Int) = (38914162375488375954169 : Int) * 2001756526539 * 2001756526539 := rfl
  have hBridge6 : (q11EdgeS000G032082P07LogY * q11EdgeS000G032082P07LogY) = N3.frac (38914162375488375954169) (4007029191541482211318521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P07LogY ^ 2) = (q11EdgeS000G032082P07LogY * q11EdgeS000G032082P07LogY) := pow_two q11EdgeS000G032082P07LogY
  have hBridge8 : (q11EdgeS000G032082P07LogY ^ 2) = N3.frac (38914162375488375954169) (4007029191541482211318521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082P07LogH3 = N3.frac (8474465804853040475473165775459821944360460306475) (58873037453507143297252402082580530583124831300617) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G032082P07LogH4 = N3.frac (1645464761790211100299676) (14692440368985434774834577) := rfl
  have hInt19 : (4007029191541482211318521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14692440368985434774834577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (58873037453507143297252402082580530583124831300617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38914162375488375954169 : Int) * (1645464761790211100299676 : Int) * (58873037453507143297252402082580530583124831300617 : Int) = (64031882923448575865679763662603289628341549244 : Int) * 4007029191541482211318521 * 14692440368985434774834577 := rfl
  have hBridge23 : ((q11EdgeS000G032082P07LogY ^ 2) * q11EdgeS000G032082P07LogH4) = N3.frac (64031882923448575865679763662603289628341549244) (58873037453507143297252402082580530583124831300617) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (58873037453507143297252402082580530583124831300617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (58873037453507143297252402082580530583124831300617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 58873037453507143297252402082580530583124831300617 + (64031882923448575865679763662603289628341549244 : Int) * 7) * (58873037453507143297252402082580530583124831300617 : Int) = (8474465804853040475473165775459821944360460306475 : Int) * 7 * 58873037453507143297252402082580530583124831300617 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G032082P07LogY ^ 2) * q11EdgeS000G032082P07LogH4)) = N3.frac (8474465804853040475473165775459821944360460306475) (58873037453507143297252402082580530583124831300617) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (58873037453507143297252402082580530583124831300617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (58873037453507143297252402082580530583124831300617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8474465804853040475473165775459821944360460306475 : Int) * 58873037453507143297252402082580530583124831300617 = (8474465804853040475473165775459821944360460306475 : Int) * 58873037453507143297252402082580530583124831300617 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G032082P07LogY ^ 2) * q11EdgeS000G032082P07LogH4)) = q11EdgeS000G032082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G032082P07LogY ^ 2) 3 2 q11EdgeS000G032082P07LogH4 q11EdgeS000G032082P07LogH3 q11EdgeS000G032082P07LogH4_exact hBridge32
theorem q11EdgeS000G032082P07LogH2_exact : hsum (q11EdgeS000G032082P07LogY ^ 2) 2 4 = q11EdgeS000G032082P07LogH2 := by
  have hBridge1 : q11EdgeS000G032082P07LogY = N3.frac (-197266729013) (2001756526539) := rfl
  have hInt2 : (2001756526539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2001756526539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4007029191541482211318521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-197266729013 : Int) * (-197266729013 : Int) * (4007029191541482211318521 : Int) = (38914162375488375954169 : Int) * 2001756526539 * 2001756526539 := rfl
  have hBridge6 : (q11EdgeS000G032082P07LogY * q11EdgeS000G032082P07LogY) = N3.frac (38914162375488375954169) (4007029191541482211318521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P07LogY ^ 2) = (q11EdgeS000G032082P07LogY * q11EdgeS000G032082P07LogY) := pow_two q11EdgeS000G032082P07LogY
  have hBridge8 : (q11EdgeS000G032082P07LogY ^ 2) = N3.frac (38914162375488375954169) (4007029191541482211318521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082P07LogH2 = N3.frac (237554863362796006053466159880060819780814176034185552926918482106360548832) (1179529898354590655132367608296939941748851468339860007171873016074454137285) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G032082P07LogH3 = N3.frac (8474465804853040475473165775459821944360460306475) (58873037453507143297252402082580530583124831300617) := rfl
  have hInt19 : (4007029191541482211318521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (58873037453507143297252402082580530583124831300617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (235905979670918131026473521659387988349770293667972001434374603214890827457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38914162375488375954169 : Int) * (8474465804853040475473165775459821944360460306475 : Int) * (235905979670918131026473521659387988349770293667972001434374603214890827457 : Int) = (329776738375575005398527644134566286208776473242710298508775778293944275 : Int) * 4007029191541482211318521 * 58873037453507143297252402082580530583124831300617 := rfl
  have hBridge23 : ((q11EdgeS000G032082P07LogY ^ 2) * q11EdgeS000G032082P07LogH3) = N3.frac (329776738375575005398527644134566286208776473242710298508775778293944275) (235905979670918131026473521659387988349770293667972001434374603214890827457) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (235905979670918131026473521659387988349770293667972001434374603214890827457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1179529898354590655132367608296939941748851468339860007171873016074454137285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 235905979670918131026473521659387988349770293667972001434374603214890827457 + (329776738375575005398527644134566286208776473242710298508775778293944275 : Int) * 5) * (1179529898354590655132367608296939941748851468339860007171873016074454137285 : Int) = (237554863362796006053466159880060819780814176034185552926918482106360548832 : Int) * 5 * 235905979670918131026473521659387988349770293667972001434374603214890827457 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G032082P07LogY ^ 2) * q11EdgeS000G032082P07LogH3)) = N3.frac (237554863362796006053466159880060819780814176034185552926918482106360548832) (1179529898354590655132367608296939941748851468339860007171873016074454137285) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1179529898354590655132367608296939941748851468339860007171873016074454137285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1179529898354590655132367608296939941748851468339860007171873016074454137285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (237554863362796006053466159880060819780814176034185552926918482106360548832 : Int) * 1179529898354590655132367608296939941748851468339860007171873016074454137285 = (237554863362796006053466159880060819780814176034185552926918482106360548832 : Int) * 1179529898354590655132367608296939941748851468339860007171873016074454137285 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G032082P07LogY ^ 2) * q11EdgeS000G032082P07LogH3)) = q11EdgeS000G032082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G032082P07LogY ^ 2) 2 3 q11EdgeS000G032082P07LogH3 q11EdgeS000G032082P07LogH2 q11EdgeS000G032082P07LogH3_exact hBridge32
theorem q11EdgeS000G032082P07LogH1_exact : hsum (q11EdgeS000G032082P07LogY ^ 2) 1 5 = q11EdgeS000G032082P07LogH1 := by
  have hBridge1 : q11EdgeS000G032082P07LogY = N3.frac (-197266729013) (2001756526539) := rfl
  have hInt2 : (2001756526539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2001756526539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4007029191541482211318521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-197266729013 : Int) * (-197266729013 : Int) * (4007029191541482211318521 : Int) = (38914162375488375954169 : Int) * 2001756526539 * 2001756526539 := rfl
  have hBridge6 : (q11EdgeS000G032082P07LogY * q11EdgeS000G032082P07LogY) = N3.frac (38914162375488375954169) (4007029191541482211318521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P07LogY ^ 2) = (q11EdgeS000G032082P07LogY * q11EdgeS000G032082P07LogY) := pow_two q11EdgeS000G032082P07LogY
  have hBridge8 : (q11EdgeS000G032082P07LogY ^ 2) = N3.frac (38914162375488375954169) (4007029191541482211318521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082P07LogH1 = N3.frac (1584714493526920825612816699691115002045125148937274425818209087295026313279080345669723280984199103) (4726410735002802081648565028083507622830313271515760264564214344216532164591342618263230543397155485) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G032082P07LogH2 = N3.frac (237554863362796006053466159880060819780814176034185552926918482106360548832) (1179529898354590655132367608296939941748851468339860007171873016074454137285) := rfl
  have hInt19 : (4007029191541482211318521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1179529898354590655132367608296939941748851468339860007171873016074454137285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4726410735002802081648565028083507622830313271515760264564214344216532164591342618263230543397155485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38914162375488375954169 : Int) * (237554863362796006053466159880060819780814176034185552926918482106360548832 : Int) * (4726410735002802081648565028083507622830313271515760264564214344216532164591342618263230543397155485 : Int) = (9244248525986798396628356996612461101687391765354337630137639222848925081966139581979766518480608 : Int) * 4007029191541482211318521 * 1179529898354590655132367608296939941748851468339860007171873016074454137285 := rfl
  have hBridge23 : ((q11EdgeS000G032082P07LogY ^ 2) * q11EdgeS000G032082P07LogH2) = N3.frac (9244248525986798396628356996612461101687391765354337630137639222848925081966139581979766518480608) (4726410735002802081648565028083507622830313271515760264564214344216532164591342618263230543397155485) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4726410735002802081648565028083507622830313271515760264564214344216532164591342618263230543397155485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4726410735002802081648565028083507622830313271515760264564214344216532164591342618263230543397155485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4726410735002802081648565028083507622830313271515760264564214344216532164591342618263230543397155485 + (9244248525986798396628356996612461101687391765354337630137639222848925081966139581979766518480608 : Int) * 3) * (4726410735002802081648565028083507622830313271515760264564214344216532164591342618263230543397155485 : Int) = (1584714493526920825612816699691115002045125148937274425818209087295026313279080345669723280984199103 : Int) * 3 * 4726410735002802081648565028083507622830313271515760264564214344216532164591342618263230543397155485 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G032082P07LogY ^ 2) * q11EdgeS000G032082P07LogH2)) = N3.frac (1584714493526920825612816699691115002045125148937274425818209087295026313279080345669723280984199103) (4726410735002802081648565028083507622830313271515760264564214344216532164591342618263230543397155485) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4726410735002802081648565028083507622830313271515760264564214344216532164591342618263230543397155485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4726410735002802081648565028083507622830313271515760264564214344216532164591342618263230543397155485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1584714493526920825612816699691115002045125148937274425818209087295026313279080345669723280984199103 : Int) * 4726410735002802081648565028083507622830313271515760264564214344216532164591342618263230543397155485 = (1584714493526920825612816699691115002045125148937274425818209087295026313279080345669723280984199103 : Int) * 4726410735002802081648565028083507622830313271515760264564214344216532164591342618263230543397155485 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G032082P07LogY ^ 2) * q11EdgeS000G032082P07LogH2)) = q11EdgeS000G032082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G032082P07LogY ^ 2) 1 4 q11EdgeS000G032082P07LogH2 q11EdgeS000G032082P07LogH1 q11EdgeS000G032082P07LogH2_exact hBridge32
theorem q11EdgeS000G032082P07LogH0_exact : hsum (q11EdgeS000G032082P07LogY ^ 2) 0 6 = q11EdgeS000G032082P07LogH0 := by
  have hBridge1 : q11EdgeS000G032082P07LogY = N3.frac (-197266729013) (2001756526539) := rfl
  have hInt2 : (2001756526539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2001756526539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4007029191541482211318521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-197266729013 : Int) * (-197266729013 : Int) * (4007029191541482211318521 : Int) = (38914162375488375954169 : Int) * 2001756526539 * 2001756526539 := rfl
  have hBridge6 : (q11EdgeS000G032082P07LogY * q11EdgeS000G032082P07LogY) = N3.frac (38914162375488375954169) (4007029191541482211318521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P07LogY ^ 2) = (q11EdgeS000G032082P07LogY * q11EdgeS000G032082P07LogY) := pow_two q11EdgeS000G032082P07LogY
  have hBridge8 : (q11EdgeS000G032082P07LogY ^ 2) = N3.frac (38914162375488375954169) (4007029191541482211318521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082P07LogH0 = N3.frac (19000533623491157164244806768347833706729050503133695690358453114503951991077849679985883036405236570672164495197322596148092) (18938865786371260744350278906882644868584800700194059236281221174215213618121467473632864663348696431514008294041982697237685) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G032082P07LogH1 = N3.frac (1584714493526920825612816699691115002045125148937274425818209087295026313279080345669723280984199103) (4726410735002802081648565028083507622830313271515760264564214344216532164591342618263230543397155485) := rfl
  have hInt19 : (4007029191541482211318521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4726410735002802081648565028083507622830313271515760264564214344216532164591342618263230543397155485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (18938865786371260744350278906882644868584800700194059236281221174215213618121467473632864663348696431514008294041982697237685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38914162375488375954169 : Int) * (1584714493526920825612816699691115002045125148937274425818209087295026313279080345669723280984199103 : Int) * (18938865786371260744350278906882644868584800700194059236281221174215213618121467473632864663348696431514008294041982697237685 : Int) = (61667837119896419894527861465188838144249802939636454077231940288738372956382206353018373056540139158156201155339898910407 : Int) * 4007029191541482211318521 * 4726410735002802081648565028083507622830313271515760264564214344216532164591342618263230543397155485 := rfl
  have hBridge23 : ((q11EdgeS000G032082P07LogY ^ 2) * q11EdgeS000G032082P07LogH1) = N3.frac (61667837119896419894527861465188838144249802939636454077231940288738372956382206353018373056540139158156201155339898910407) (18938865786371260744350278906882644868584800700194059236281221174215213618121467473632864663348696431514008294041982697237685) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18938865786371260744350278906882644868584800700194059236281221174215213618121467473632864663348696431514008294041982697237685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18938865786371260744350278906882644868584800700194059236281221174215213618121467473632864663348696431514008294041982697237685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 18938865786371260744350278906882644868584800700194059236281221174215213618121467473632864663348696431514008294041982697237685 + (61667837119896419894527861465188838144249802939636454077231940288738372956382206353018373056540139158156201155339898910407 : Int) * 1) * (18938865786371260744350278906882644868584800700194059236281221174215213618121467473632864663348696431514008294041982697237685 : Int) = (19000533623491157164244806768347833706729050503133695690358453114503951991077849679985883036405236570672164495197322596148092 : Int) * 1 * 18938865786371260744350278906882644868584800700194059236281221174215213618121467473632864663348696431514008294041982697237685 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G032082P07LogY ^ 2) * q11EdgeS000G032082P07LogH1)) = N3.frac (19000533623491157164244806768347833706729050503133695690358453114503951991077849679985883036405236570672164495197322596148092) (18938865786371260744350278906882644868584800700194059236281221174215213618121467473632864663348696431514008294041982697237685) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18938865786371260744350278906882644868584800700194059236281221174215213618121467473632864663348696431514008294041982697237685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18938865786371260744350278906882644868584800700194059236281221174215213618121467473632864663348696431514008294041982697237685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19000533623491157164244806768347833706729050503133695690358453114503951991077849679985883036405236570672164495197322596148092 : Int) * 18938865786371260744350278906882644868584800700194059236281221174215213618121467473632864663348696431514008294041982697237685 = (19000533623491157164244806768347833706729050503133695690358453114503951991077849679985883036405236570672164495197322596148092 : Int) * 18938865786371260744350278906882644868584800700194059236281221174215213618121467473632864663348696431514008294041982697237685 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G032082P07LogY ^ 2) * q11EdgeS000G032082P07LogH1)) = q11EdgeS000G032082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G032082P07LogY ^ 2) 0 5 q11EdgeS000G032082P07LogH1 q11EdgeS000G032082P07LogH0 q11EdgeS000G032082P07LogH1_exact hBridge32
theorem q11EdgeS000G032082P07LogP0_exact : (q11EdgeS000G032082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G032082P07LogP0 := by
  have hBridge1 : q11EdgeS000G032082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G032082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G032082P07LogP1_exact : (q11EdgeS000G032082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G032082P07LogP1 := by
  have hBridge1 : q11EdgeS000G032082P07LogP1 = N3.frac (38914162375488375954169) (4007029191541482211318521) := rfl
  have hBridge2 : q11EdgeS000G032082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G032082P07LogY = N3.frac (-197266729013) (2001756526539) := rfl
  have hInt4 : (2001756526539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2001756526539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4007029191541482211318521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-197266729013 : Int) * (-197266729013 : Int) * (4007029191541482211318521 : Int) = (38914162375488375954169 : Int) * 2001756526539 * 2001756526539 := rfl
  have hBridge8 : (q11EdgeS000G032082P07LogY * q11EdgeS000G032082P07LogY) = N3.frac (38914162375488375954169) (4007029191541482211318521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082P07LogY ^ 2) = (q11EdgeS000G032082P07LogY * q11EdgeS000G032082P07LogY) := pow_two q11EdgeS000G032082P07LogY
  have hBridge10 : (q11EdgeS000G032082P07LogY ^ 2) = N3.frac (38914162375488375954169) (4007029191541482211318521) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4007029191541482211318521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4007029191541482211318521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (38914162375488375954169 : Int) * (4007029191541482211318521 : Int) = (38914162375488375954169 : Int) * 1 * 4007029191541482211318521 := rfl
  have hBridge15 : (q11EdgeS000G032082P07LogP0 * (q11EdgeS000G032082P07LogY ^ 2)) = N3.frac (38914162375488375954169) (4007029191541482211318521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4007029191541482211318521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4007029191541482211318521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (38914162375488375954169 : Int) * 4007029191541482211318521 = (38914162375488375954169 : Int) * 4007029191541482211318521 := rfl
  have hBridge19 : (q11EdgeS000G032082P07LogP0 * (q11EdgeS000G032082P07LogY ^ 2)) = q11EdgeS000G032082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082P07LogY ^ 2) 0 q11EdgeS000G032082P07LogP0 q11EdgeS000G032082P07LogP1 q11EdgeS000G032082P07LogP0_exact hBridge19
theorem q11EdgeS000G032082P07LogP2_exact : (q11EdgeS000G032082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G032082P07LogP2 := by
  have hBridge1 : q11EdgeS000G032082P07LogP2 = N3.frac (1514312033385875122986394559455360481188480561) (16056282941865584535614291477067417431761317627441) := rfl
  have hBridge2 : q11EdgeS000G032082P07LogP1 = N3.frac (38914162375488375954169) (4007029191541482211318521) := rfl
  have hBridge3 : q11EdgeS000G032082P07LogY = N3.frac (-197266729013) (2001756526539) := rfl
  have hInt4 : (2001756526539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2001756526539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4007029191541482211318521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-197266729013 : Int) * (-197266729013 : Int) * (4007029191541482211318521 : Int) = (38914162375488375954169 : Int) * 2001756526539 * 2001756526539 := rfl
  have hBridge8 : (q11EdgeS000G032082P07LogY * q11EdgeS000G032082P07LogY) = N3.frac (38914162375488375954169) (4007029191541482211318521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082P07LogY ^ 2) = (q11EdgeS000G032082P07LogY * q11EdgeS000G032082P07LogY) := pow_two q11EdgeS000G032082P07LogY
  have hBridge10 : (q11EdgeS000G032082P07LogY ^ 2) = N3.frac (38914162375488375954169) (4007029191541482211318521) := hBridge9.trans hBridge8
  have hInt11 : (4007029191541482211318521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4007029191541482211318521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16056282941865584535614291477067417431761317627441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (38914162375488375954169 : Int) * (38914162375488375954169 : Int) * (16056282941865584535614291477067417431761317627441 : Int) = (1514312033385875122986394559455360481188480561 : Int) * 4007029191541482211318521 * 4007029191541482211318521 := rfl
  have hBridge15 : (q11EdgeS000G032082P07LogP1 * (q11EdgeS000G032082P07LogY ^ 2)) = N3.frac (1514312033385875122986394559455360481188480561) (16056282941865584535614291477067417431761317627441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (16056282941865584535614291477067417431761317627441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (16056282941865584535614291477067417431761317627441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1514312033385875122986394559455360481188480561 : Int) * 16056282941865584535614291477067417431761317627441 = (1514312033385875122986394559455360481188480561 : Int) * 16056282941865584535614291477067417431761317627441 := rfl
  have hBridge19 : (q11EdgeS000G032082P07LogP1 * (q11EdgeS000G032082P07LogY ^ 2)) = q11EdgeS000G032082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082P07LogY ^ 2) 1 q11EdgeS000G032082P07LogP1 q11EdgeS000G032082P07LogP2 q11EdgeS000G032082P07LogP1_exact hBridge19
theorem q11EdgeS000G032082P07LogP3_exact : (q11EdgeS000G032082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G032082P07LogP3 := by
  have hBridge1 : q11EdgeS000G032082P07LogP3 = N3.frac (58928184354333919151580078149418049996905787606247371544109683408809) (64337994455704944825401869543469451368119171000356000391193073604061134761) := rfl
  have hBridge2 : q11EdgeS000G032082P07LogP2 = N3.frac (1514312033385875122986394559455360481188480561) (16056282941865584535614291477067417431761317627441) := rfl
  have hBridge3 : q11EdgeS000G032082P07LogY = N3.frac (-197266729013) (2001756526539) := rfl
  have hInt4 : (2001756526539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2001756526539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4007029191541482211318521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-197266729013 : Int) * (-197266729013 : Int) * (4007029191541482211318521 : Int) = (38914162375488375954169 : Int) * 2001756526539 * 2001756526539 := rfl
  have hBridge8 : (q11EdgeS000G032082P07LogY * q11EdgeS000G032082P07LogY) = N3.frac (38914162375488375954169) (4007029191541482211318521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082P07LogY ^ 2) = (q11EdgeS000G032082P07LogY * q11EdgeS000G032082P07LogY) := pow_two q11EdgeS000G032082P07LogY
  have hBridge10 : (q11EdgeS000G032082P07LogY ^ 2) = N3.frac (38914162375488375954169) (4007029191541482211318521) := hBridge9.trans hBridge8
  have hInt11 : (16056282941865584535614291477067417431761317627441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4007029191541482211318521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64337994455704944825401869543469451368119171000356000391193073604061134761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1514312033385875122986394559455360481188480561 : Int) * (38914162375488375954169 : Int) * (64337994455704944825401869543469451368119171000356000391193073604061134761 : Int) = (58928184354333919151580078149418049996905787606247371544109683408809 : Int) * 16056282941865584535614291477067417431761317627441 * 4007029191541482211318521 := rfl
  have hBridge15 : (q11EdgeS000G032082P07LogP2 * (q11EdgeS000G032082P07LogY ^ 2)) = N3.frac (58928184354333919151580078149418049996905787606247371544109683408809) (64337994455704944825401869543469451368119171000356000391193073604061134761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (64337994455704944825401869543469451368119171000356000391193073604061134761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (64337994455704944825401869543469451368119171000356000391193073604061134761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (58928184354333919151580078149418049996905787606247371544109683408809 : Int) * 64337994455704944825401869543469451368119171000356000391193073604061134761 = (58928184354333919151580078149418049996905787606247371544109683408809 : Int) * 64337994455704944825401869543469451368119171000356000391193073604061134761 := rfl
  have hBridge19 : (q11EdgeS000G032082P07LogP2 * (q11EdgeS000G032082P07LogY ^ 2)) = q11EdgeS000G032082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082P07LogY ^ 2) 2 q11EdgeS000G032082P07LogP2 q11EdgeS000G032082P07LogP3 q11EdgeS000G032082P07LogP2_exact hBridge19
theorem q11EdgeS000G032082P07LogP4_exact : (q11EdgeS000G032082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G032082P07LogP4 := by
  have hBridge1 : q11EdgeS000G032082P07LogP4 = N3.frac (2293140934457263773096203963877737732945693694406082992204238209523539756867744603874874721) (257804221909243749908103546986373143063471632991768741703502600593629027159527779177994393276208481) := rfl
  have hBridge2 : q11EdgeS000G032082P07LogP3 = N3.frac (58928184354333919151580078149418049996905787606247371544109683408809) (64337994455704944825401869543469451368119171000356000391193073604061134761) := rfl
  have hBridge3 : q11EdgeS000G032082P07LogY = N3.frac (-197266729013) (2001756526539) := rfl
  have hInt4 : (2001756526539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2001756526539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4007029191541482211318521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-197266729013 : Int) * (-197266729013 : Int) * (4007029191541482211318521 : Int) = (38914162375488375954169 : Int) * 2001756526539 * 2001756526539 := rfl
  have hBridge8 : (q11EdgeS000G032082P07LogY * q11EdgeS000G032082P07LogY) = N3.frac (38914162375488375954169) (4007029191541482211318521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082P07LogY ^ 2) = (q11EdgeS000G032082P07LogY * q11EdgeS000G032082P07LogY) := pow_two q11EdgeS000G032082P07LogY
  have hBridge10 : (q11EdgeS000G032082P07LogY ^ 2) = N3.frac (38914162375488375954169) (4007029191541482211318521) := hBridge9.trans hBridge8
  have hInt11 : (64337994455704944825401869543469451368119171000356000391193073604061134761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4007029191541482211318521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (257804221909243749908103546986373143063471632991768741703502600593629027159527779177994393276208481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (58928184354333919151580078149418049996905787606247371544109683408809 : Int) * (38914162375488375954169 : Int) * (257804221909243749908103546986373143063471632991768741703502600593629027159527779177994393276208481 : Int) = (2293140934457263773096203963877737732945693694406082992204238209523539756867744603874874721 : Int) * 64337994455704944825401869543469451368119171000356000391193073604061134761 * 4007029191541482211318521 := rfl
  have hBridge15 : (q11EdgeS000G032082P07LogP3 * (q11EdgeS000G032082P07LogY ^ 2)) = N3.frac (2293140934457263773096203963877737732945693694406082992204238209523539756867744603874874721) (257804221909243749908103546986373143063471632991768741703502600593629027159527779177994393276208481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (257804221909243749908103546986373143063471632991768741703502600593629027159527779177994393276208481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (257804221909243749908103546986373143063471632991768741703502600593629027159527779177994393276208481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2293140934457263773096203963877737732945693694406082992204238209523539756867744603874874721 : Int) * 257804221909243749908103546986373143063471632991768741703502600593629027159527779177994393276208481 = (2293140934457263773096203963877737732945693694406082992204238209523539756867744603874874721 : Int) * 257804221909243749908103546986373143063471632991768741703502600593629027159527779177994393276208481 := rfl
  have hBridge19 : (q11EdgeS000G032082P07LogP3 * (q11EdgeS000G032082P07LogY ^ 2)) = q11EdgeS000G032082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082P07LogY ^ 2) 3 q11EdgeS000G032082P07LogP3 q11EdgeS000G032082P07LogP4 q11EdgeS000G032082P07LogP3_exact hBridge19
theorem q11EdgeS000G032082P07LogP5_exact : (q11EdgeS000G032082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G032082P07LogP5 := by
  have hBridge1 : q11EdgeS000G032082P07LogP5 = N3.frac (89235658673349109856380396031795696509803741655716430811426762327653844907621261786843620117433215251553712661849) (1033029042892977858782742485829962447377352765465130503797157518593557106442989134925428981637201623537127725129562692576601) := rfl
  have hBridge2 : q11EdgeS000G032082P07LogP4 = N3.frac (2293140934457263773096203963877737732945693694406082992204238209523539756867744603874874721) (257804221909243749908103546986373143063471632991768741703502600593629027159527779177994393276208481) := rfl
  have hBridge3 : q11EdgeS000G032082P07LogY = N3.frac (-197266729013) (2001756526539) := rfl
  have hInt4 : (2001756526539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2001756526539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4007029191541482211318521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-197266729013 : Int) * (-197266729013 : Int) * (4007029191541482211318521 : Int) = (38914162375488375954169 : Int) * 2001756526539 * 2001756526539 := rfl
  have hBridge8 : (q11EdgeS000G032082P07LogY * q11EdgeS000G032082P07LogY) = N3.frac (38914162375488375954169) (4007029191541482211318521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082P07LogY ^ 2) = (q11EdgeS000G032082P07LogY * q11EdgeS000G032082P07LogY) := pow_two q11EdgeS000G032082P07LogY
  have hBridge10 : (q11EdgeS000G032082P07LogY ^ 2) = N3.frac (38914162375488375954169) (4007029191541482211318521) := hBridge9.trans hBridge8
  have hInt11 : (257804221909243749908103546986373143063471632991768741703502600593629027159527779177994393276208481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4007029191541482211318521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1033029042892977858782742485829962447377352765465130503797157518593557106442989134925428981637201623537127725129562692576601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2293140934457263773096203963877737732945693694406082992204238209523539756867744603874874721 : Int) * (38914162375488375954169 : Int) * (1033029042892977858782742485829962447377352765465130503797157518593557106442989134925428981637201623537127725129562692576601 : Int) = (89235658673349109856380396031795696509803741655716430811426762327653844907621261786843620117433215251553712661849 : Int) * 257804221909243749908103546986373143063471632991768741703502600593629027159527779177994393276208481 * 4007029191541482211318521 := rfl
  have hBridge15 : (q11EdgeS000G032082P07LogP4 * (q11EdgeS000G032082P07LogY ^ 2)) = N3.frac (89235658673349109856380396031795696509803741655716430811426762327653844907621261786843620117433215251553712661849) (1033029042892977858782742485829962447377352765465130503797157518593557106442989134925428981637201623537127725129562692576601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1033029042892977858782742485829962447377352765465130503797157518593557106442989134925428981637201623537127725129562692576601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1033029042892977858782742485829962447377352765465130503797157518593557106442989134925428981637201623537127725129562692576601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (89235658673349109856380396031795696509803741655716430811426762327653844907621261786843620117433215251553712661849 : Int) * 1033029042892977858782742485829962447377352765465130503797157518593557106442989134925428981637201623537127725129562692576601 = (89235658673349109856380396031795696509803741655716430811426762327653844907621261786843620117433215251553712661849 : Int) * 1033029042892977858782742485829962447377352765465130503797157518593557106442989134925428981637201623537127725129562692576601 := rfl
  have hBridge19 : (q11EdgeS000G032082P07LogP4 * (q11EdgeS000G032082P07LogY ^ 2)) = q11EdgeS000G032082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082P07LogY ^ 2) 4 q11EdgeS000G032082P07LogP4 q11EdgeS000G032082P07LogP5 q11EdgeS000G032082P07LogP4_exact hBridge19
theorem q11EdgeS000G032082P07LogP6_exact : (q11EdgeS000G032082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G032082P07LogP6 := by
  have hBridge1 : q11EdgeS000G032082P07LogP6 = N3.frac (3472530911298364895963395733165059975273377906718543880945350918429676289488270986097516347367834197382929255886896561512359962218798481) (4139377530582320219561069798875602759503036078905260216811851608637856171925838963273482042947395824411836366515318625742224538935275634747002527121) := rfl
  have hBridge2 : q11EdgeS000G032082P07LogP5 = N3.frac (89235658673349109856380396031795696509803741655716430811426762327653844907621261786843620117433215251553712661849) (1033029042892977858782742485829962447377352765465130503797157518593557106442989134925428981637201623537127725129562692576601) := rfl
  have hBridge3 : q11EdgeS000G032082P07LogY = N3.frac (-197266729013) (2001756526539) := rfl
  have hInt4 : (2001756526539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2001756526539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4007029191541482211318521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-197266729013 : Int) * (-197266729013 : Int) * (4007029191541482211318521 : Int) = (38914162375488375954169 : Int) * 2001756526539 * 2001756526539 := rfl
  have hBridge8 : (q11EdgeS000G032082P07LogY * q11EdgeS000G032082P07LogY) = N3.frac (38914162375488375954169) (4007029191541482211318521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082P07LogY ^ 2) = (q11EdgeS000G032082P07LogY * q11EdgeS000G032082P07LogY) := pow_two q11EdgeS000G032082P07LogY
  have hBridge10 : (q11EdgeS000G032082P07LogY ^ 2) = N3.frac (38914162375488375954169) (4007029191541482211318521) := hBridge9.trans hBridge8
  have hInt11 : (1033029042892977858782742485829962447377352765465130503797157518593557106442989134925428981637201623537127725129562692576601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4007029191541482211318521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4139377530582320219561069798875602759503036078905260216811851608637856171925838963273482042947395824411836366515318625742224538935275634747002527121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (89235658673349109856380396031795696509803741655716430811426762327653844907621261786843620117433215251553712661849 : Int) * (38914162375488375954169 : Int) * (4139377530582320219561069798875602759503036078905260216811851608637856171925838963273482042947395824411836366515318625742224538935275634747002527121 : Int) = (3472530911298364895963395733165059975273377906718543880945350918429676289488270986097516347367834197382929255886896561512359962218798481 : Int) * 1033029042892977858782742485829962447377352765465130503797157518593557106442989134925428981637201623537127725129562692576601 * 4007029191541482211318521 := rfl
  have hBridge15 : (q11EdgeS000G032082P07LogP5 * (q11EdgeS000G032082P07LogY ^ 2)) = N3.frac (3472530911298364895963395733165059975273377906718543880945350918429676289488270986097516347367834197382929255886896561512359962218798481) (4139377530582320219561069798875602759503036078905260216811851608637856171925838963273482042947395824411836366515318625742224538935275634747002527121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4139377530582320219561069798875602759503036078905260216811851608637856171925838963273482042947395824411836366515318625742224538935275634747002527121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4139377530582320219561069798875602759503036078905260216811851608637856171925838963273482042947395824411836366515318625742224538935275634747002527121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3472530911298364895963395733165059975273377906718543880945350918429676289488270986097516347367834197382929255886896561512359962218798481 : Int) * 4139377530582320219561069798875602759503036078905260216811851608637856171925838963273482042947395824411836366515318625742224538935275634747002527121 = (3472530911298364895963395733165059975273377906718543880945350918429676289488270986097516347367834197382929255886896561512359962218798481 : Int) * 4139377530582320219561069798875602759503036078905260216811851608637856171925838963273482042947395824411836366515318625742224538935275634747002527121 := rfl
  have hBridge19 : (q11EdgeS000G032082P07LogP5 * (q11EdgeS000G032082P07LogY ^ 2)) = q11EdgeS000G032082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082P07LogY ^ 2) 5 q11EdgeS000G032082P07LogP5 q11EdgeS000G032082P07LogP6 q11EdgeS000G032082P07LogP5_exact hBridge19
def q11EdgeS000G032082P07LogPositive : QI := ⟨((17022219307 : Rat) / 34359738368), ((544711017827 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G032082P07LogPositive_exact : logPos q11EdgeS000G032082P07LogArgument q11EdgeS000G032082P07LogK = q11EdgeS000G032082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G032082P07LogArgument q11EdgeS000G032082P07LogK q11EdgeS000G032082P07LogDown q11EdgeS000G032082P07LogUp q11EdgeS000G032082P07LogY q11EdgeS000G032082P07LogH0 q11EdgeS000G032082P07LogP6 q11EdgeS000G032082P07LogPositive
    q11EdgeS000G032082P07LogDown_exact q11EdgeS000G032082P07LogUp_exact q11EdgeS000G032082P07LogY_exact q11EdgeS000G032082P07LogH0_exact q11EdgeS000G032082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G032082P07LogDown = N3.frac (902244898763) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G032082P07LogUp = N3.frac (225561224691) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G032082P07LogY = N3.frac (-197266729013) (2001756526539) := rfl
  have hBridge7 : q11EdgeS000G032082P07LogH0 = N3.frac (19000533623491157164244806768347833706729050503133695690358453114503951991077849679985883036405236570672164495197322596148092) (18938865786371260744350278906882644868584800700194059236281221174215213618121467473632864663348696431514008294041982697237685) := rfl
  have hBridge8 : q11EdgeS000G032082P07LogP6 = N3.frac (3472530911298364895963395733165059975273377906718543880945350918429676289488270986097516347367834197382929255886896561512359962218798481) (4139377530582320219561069798875602759503036078905260216811851608637856171925838963273482042947395824411836366515318625742224538935275634747002527121) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (902244898763 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 902244898762 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G032082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2001756526539 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2001756526538 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-197266729013 : Int) * 1 < (0 : Int) * 2001756526539 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 197266729012 rfl
  have hBridge16 : q11EdgeS000G032082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G032082P07LogY) = N3.frac (197266729013) (2001756526539) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-197266729013) (2001756526539))
  have hInt18 : (2001756526539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (18938865786371260744350278906882644868584800700194059236281221174215213618121467473632864663348696431514008294041982697237685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (37910998193114841712704897972977281012639782770190035120061108385090265001460719516208790736221160148921025539602716252663246795693422215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-197266729013 : Int) * (19000533623491157164244806768347833706729050503133695690358453114503951991077849679985883036405236570672164495197322596148092 : Int) * (37910998193114841712704897972977281012639782770190035120061108385090265001460719516208790736221160148921025539602716252663246795693422215 : Int) = (-3748173117407625071320873829564220377550906920216466055059146927372716957341515966608523958608065416240943296736250176537487302180993196 : Int) * 2001756526539 * 18938865786371260744350278906882644868584800700194059236281221174215213618121467473632864663348696431514008294041982697237685 := rfl
  have hBridge22 : (q11EdgeS000G032082P07LogY * q11EdgeS000G032082P07LogH0) = N3.frac (-3748173117407625071320873829564220377550906920216466055059146927372716957341515966608523958608065416240943296736250176537487302180993196) (37910998193114841712704897972977281012639782770190035120061108385090265001460719516208790736221160148921025539602716252663246795693422215) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (37910998193114841712704897972977281012639782770190035120061108385090265001460719516208790736221160148921025539602716252663246795693422215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37910998193114841712704897972977281012639782770190035120061108385090265001460719516208790736221160148921025539602716252663246795693422215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-3748173117407625071320873829564220377550906920216466055059146927372716957341515966608523958608065416240943296736250176537487302180993196 : Int) * (37910998193114841712704897972977281012639782770190035120061108385090265001460719516208790736221160148921025539602716252663246795693422215 : Int) = (-7496346234815250142641747659128440755101813840432932110118293854745433914683031933217047917216130832481886593472500353074974604361986392 : Int) * 1 * 37910998193114841712704897972977281012639782770190035120061108385090265001460719516208790736221160148921025539602716252663246795693422215 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G032082P07LogY * q11EdgeS000G032082P07LogH0)) = N3.frac (-7496346234815250142641747659128440755101813840432932110118293854745433914683031933217047917216130832481886593472500353074974604361986392) (37910998193114841712704897972977281012639782770190035120061108385090265001460719516208790736221160148921025539602716252663246795693422215) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2001756526539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4139377530582320219561069798875602759503036078905260216811851608637856171925838963273482042947395824411836366515318625742224538935275634747002527121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8286025987652048568711994923784161907612760875134192021261234128596014579857730609425794203418168687370189907674146739600606303846088119949718234731588103764219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (197266729013 : Int) * (3472530911298364895963395733165059975273377906718543880945350918429676289488270986097516347367834197382929255886896561512359962218798481 : Int) * (8286025987652048568711994923784161907612760875134192021261234128596014579857730609425794203418168687370189907674146739600606303846088119949718234731588103764219 : Int) = (685014814268360487922003123661552342942145920117788187824395873888057620095794093056409047688548124447852659313190158977420198117126638165883029253 : Int) * 2001756526539 * 4139377530582320219561069798875602759503036078905260216811851608637856171925838963273482042947395824411836366515318625742224538935275634747002527121 := rfl
  have hBridge32 : ((-q11EdgeS000G032082P07LogY) * q11EdgeS000G032082P07LogP6) = N3.frac (685014814268360487922003123661552342942145920117788187824395873888057620095794093056409047688548124447852659313190158977420198117126638165883029253) (8286025987652048568711994923784161907612760875134192021261234128596014579857730609425794203418168687370189907674146739600606303846088119949718234731588103764219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2001756526539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2001756526539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4007029191541482211318521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-197266729013 : Int) * (-197266729013 : Int) * (4007029191541482211318521 : Int) = (38914162375488375954169 : Int) * 2001756526539 * 2001756526539 := rfl
  have hBridge37 : (q11EdgeS000G032082P07LogY * q11EdgeS000G032082P07LogY) = N3.frac (38914162375488375954169) (4007029191541482211318521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G032082P07LogY ^ 2) = (q11EdgeS000G032082P07LogY * q11EdgeS000G032082P07LogY) := pow_two q11EdgeS000G032082P07LogY
  have hBridge39 : (q11EdgeS000G032082P07LogY ^ 2) = N3.frac (38914162375488375954169) (4007029191541482211318521) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4007029191541482211318521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4007029191541482211318521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4007029191541482211318521 - (38914162375488375954169 : Int) * 1) * (4007029191541482211318521 : Int) = (3968115029165993835364352 : Int) * 1 * 4007029191541482211318521 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G032082P07LogY ^ 2)) = N3.frac (3968115029165993835364352) (4007029191541482211318521) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (8286025987652048568711994923784161907612760875134192021261234128596014579857730609425794203418168687370189907674146739600606303846088119949718234731588103764219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4007029191541482211318521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (8205556456406391257220357658551840965854796792896216955621476435719409558098833614718447197662666445469287018984505309206192561665212254856887700140720052502528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3968115029165993835364352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (685014814268360487922003123661552342942145920117788187824395873888057620095794093056409047688548124447852659313190158977420198117126638165883029253 : Int) * 4007029191541482211318521 * (8205556456406391257220357658551840965854796792896216955621476435719409558098833614718447197662666445469287018984505309206192561665212254856887700140720052502528 : Int) = (685014814268360487922003123661552342942145920117788187824395873888057620095794093056409047688548124447852659313190158977420198117126638165883029253 : Int) * 8286025987652048568711994923784161907612760875134192021261234128596014579857730609425794203418168687370189907674146739600606303846088119949718234731588103764219 * (3968115029165993835364352 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G032082P07LogY) * q11EdgeS000G032082P07LogP6) / ((1 : Rat) - (q11EdgeS000G032082P07LogY ^ 2))) = N3.frac (685014814268360487922003123661552342942145920117788187824395873888057620095794093056409047688548124447852659313190158977420198117126638165883029253) (8205556456406391257220357658551840965854796792896216955621476435719409558098833614718447197662666445469287018984505309206192561665212254856887700140720052502528) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (8205556456406391257220357658551840965854796792896216955621476435719409558098833614718447197662666445469287018984505309206192561665212254856887700140720052502528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (4102778228203195628610178829275920482927398396448108477810738217859704779049416807359223598831333222734643509492252654603096280832606127428443850070360026251264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (685014814268360487922003123661552342942145920117788187824395873888057620095794093056409047688548124447852659313190158977420198117126638165883029253 : Int) * (4102778228203195628610178829275920482927398396448108477810738217859704779049416807359223598831333222734643509492252654603096280832606127428443850070360026251264 : Int) = (685014814268360487922003123661552342942145920117788187824395873888057620095794093056409047688548124447852659313190158977420198117126638165883029253 : Int) * 1 * 8205556456406391257220357658551840965854796792896216955621476435719409558098833614718447197662666445469287018984505309206192561665212254856887700140720052502528 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G032082P07LogY) * q11EdgeS000G032082P07LogP6) / ((1 : Rat) - (q11EdgeS000G032082P07LogY ^ 2)))) = N3.frac (685014814268360487922003123661552342942145920117788187824395873888057620095794093056409047688548124447852659313190158977420198117126638165883029253) (4102778228203195628610178829275920482927398396448108477810738217859704779049416807359223598831333222734643509492252654603096280832606127428443850070360026251264) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS000G032082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G032082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS000G032082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G032082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((225561224691 : Int) * 1099511627776 - (902244898763 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G032082P07LogUp - q11EdgeS000G032082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (902244898763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (902244898763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (902244898763 : Int) = (1 : Int) * 1099511627776 * (902244898763 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G032082P07LogUp - q11EdgeS000G032082P07LogDown) / q11EdgeS000G032082P07LogDown) = N3.frac (1) (902244898763) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (37910998193114841712704897972977281012639782770190035120061108385090265001460719516208790736221160148921025539602716252663246795693422215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (4102778228203195628610178829275920482927398396448108477810738217859704779049416807359223598831333222734643509492252654603096280832606127428443850070360026251264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (225652802551175759573559835610175626561006911804645966279590601982283762847717924404757297935723327250405393022073896003170295445793337008564411753869801443819520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-7496346234815250142641747659128440755101813840432932110118293854745433914683031933217047917216130832481886593472500353074974604361986392 : Int) * 4102778228203195628610178829275920482927398396448108477810738217859704779049416807359223598831333222734643509492252654603096280832606127428443850070360026251264 - (685014814268360487922003123661552342942145920117788187824395873888057620095794093056409047688548124447852659313190158977420198117126638165883029253 : Int) * 37910998193114841712704897972977281012639782770190035120061108385090265001460719516208790736221160148921025539602716252663246795693422215) * (225652802551175759573559835610175626561006911804645966279590601982283762847717924404757297935723327250405393022073896003170295445793337008564411753869801443819520 : Int) = (-44619546237341132403005582746868622491804022289347623995900700376074787073221829537535768340652947977158802374810808757272185062912941137103310511810711245455891 : Int) * 37910998193114841712704897972977281012639782770190035120061108385090265001460719516208790736221160148921025539602716252663246795693422215 * 4102778228203195628610178829275920482927398396448108477810738217859704779049416807359223598831333222734643509492252654603096280832606127428443850070360026251264 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G032082P07LogY * q11EdgeS000G032082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G032082P07LogY) * q11EdgeS000G032082P07LogP6) / ((1 : Rat) - (q11EdgeS000G032082P07LogY ^ 2))))) = N3.frac (-44619546237341132403005582746868622491804022289347623995900700376074787073221829537535768340652947977158802374810808757272185062912941137103310511810711245455891) (225652802551175759573559835610175626561006911804645966279590601982283762847717924404757297935723327250405393022073896003170295445793337008564411753869801443819520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G032082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (225652802551175759573559835610175626561006911804645966279590601982283762847717924404757297935723327250405393022073896003170295445793337008564411753869801443819520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (21519928221814704854351028023736536651707354717697712543448505590656639370700638237453203004429180836716212560851468658749608559207280827385369468104343552000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-44619546237341132403005582746868622491804022289347623995900700376074787073221829537535768340652947977158802374810808757272185062912941137103310511810711245455891 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 225652802551175759573559835610175626561006911804645966279590601982283762847717924404757297935723327250405393022073896003170295445793337008564411753869801443819520) * (21519928221814704854351028023736536651707354717697712543448505590656639370700638237453203004429180836716212560851468658749608559207280827385369468104343552000000000000000000000 : Int) = (10661226047177923142919229272761836479815908698746328095121453513051406961776523050225772241694673376663618422523916782700465840686743161154823626140647166345859082560107657309 : Int) * 225652802551175759573559835610175626561006911804645966279590601982283762847717924404757297935723327250405393022073896003170295445793337008564411753869801443819520 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G032082P07LogY * q11EdgeS000G032082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G032082P07LogY) * q11EdgeS000G032082P07LogP6) / ((1 : Rat) - (q11EdgeS000G032082P07LogY ^ 2))))) + ((q11EdgeS000G032082P07LogK : Rat) * L2.lo)) = N3.frac (10661226047177923142919229272761836479815908698746328095121453513051406961776523050225772241694673376663618422523916782700465840686743161154823626140647166345859082560107657309) (21519928221814704854351028023736536651707354717697712543448505590656639370700638237453203004429180836716212560851468658749608559207280827385369468104343552000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (37910998193114841712704897972977281012639782770190035120061108385090265001460719516208790736221160148921025539602716252663246795693422215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (4102778228203195628610178829275920482927398396448108477810738217859704779049416807359223598831333222734643509492252654603096280832606127428443850070360026251264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (225652802551175759573559835610175626561006911804645966279590601982283762847717924404757297935723327250405393022073896003170295445793337008564411753869801443819520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-7496346234815250142641747659128440755101813840432932110118293854745433914683031933217047917216130832481886593472500353074974604361986392 : Int) * 4102778228203195628610178829275920482927398396448108477810738217859704779049416807359223598831333222734643509492252654603096280832606127428443850070360026251264 + (685014814268360487922003123661552342942145920117788187824395873888057620095794093056409047688548124447852659313190158977420198117126638165883029253 : Int) * 37910998193114841712704897972977281012639782770190035120061108385090265001460719516208790736221160148921025539602716252663246795693422215) * (225652802551175759573559835610175626561006911804645966279590601982283762847717924404757297935723327250405393022073896003170295445793337008564411753869801443819520 : Int) = (-44619546237265780773436063093197202148201251531623987944687743675414103527094143199325230990416742981913062081121544964747734145425424915310426581612464112238061 : Int) * 37910998193114841712704897972977281012639782770190035120061108385090265001460719516208790736221160148921025539602716252663246795693422215 * 4102778228203195628610178829275920482927398396448108477810738217859704779049416807359223598831333222734643509492252654603096280832606127428443850070360026251264 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G032082P07LogY * q11EdgeS000G032082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G032082P07LogY) * q11EdgeS000G032082P07LogP6) / ((1 : Rat) - (q11EdgeS000G032082P07LogY ^ 2))))) = N3.frac (-44619546237265780773436063093197202148201251531623987944687743675414103527094143199325230990416742981913062081121544964747734145425424915310426581612464112238061) (225652802551175759573559835610175626561006911804645966279590601982283762847717924404757297935723327250405393022073896003170295445793337008564411753869801443819520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (225652802551175759573559835610175626561006911804645966279590601982283762847717924404757297935723327250405393022073896003170295445793337008564411753869801443819520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (902244898763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (225652802551175759573559835610175626561006911804645966279590601982283762847717924404757297935723327250405393022073896003170295445793337008564411753869801443819520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-44619546237265780773436063093197202148201251531623987944687743675414103527094143199325230990416742981913062081121544964747734145425424915310426581612464112238061 : Int) * 902244898763 + (1 : Int) * 225652802551175759573559835610175626561006911804645966279590601982283762847717924404757297935723327250405393022073896003170295445793337008564411753869801443819520) * (225652802551175759573559835610175626561006911804645966279590601982283762847717924404757297935723327250405393022073896003170295445793337008564411753869801443819520 : Int) = (-44619546237015679273432514926753757671540074012980343073581423571151825545855655039802547318018797589601083617690692928581015037629524011033414037014839975575021 : Int) * 225652802551175759573559835610175626561006911804645966279590601982283762847717924404757297935723327250405393022073896003170295445793337008564411753869801443819520 * 902244898763 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G032082P07LogY * q11EdgeS000G032082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G032082P07LogY) * q11EdgeS000G032082P07LogP6) / ((1 : Rat) - (q11EdgeS000G032082P07LogY ^ 2))))) + ((q11EdgeS000G032082P07LogUp - q11EdgeS000G032082P07LogDown) / q11EdgeS000G032082P07LogDown)) = N3.frac (-44619546237015679273432514926753757671540074012980343073581423571151825545855655039802547318018797589601083617690692928581015037629524011033414037014839975575021) (225652802551175759573559835610175626561006911804645966279590601982283762847717924404757297935723327250405393022073896003170295445793337008564411753869801443819520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G032082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (225652802551175759573559835610175626561006911804645966279590601982283762847717924404757297935723327250405393022073896003170295445793337008564411753869801443819520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (21519928221814704854351028023736536651707354717697712543448505590656639370700638237453203004429180836716212560851468658749608559207280827385369468104343552000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-44619546237015679273432514926753757671540074012980343073581423571151825545855655039802547318018797589601083617690692928581015037629524011033414037014839975575021 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 225652802551175759573559835610175626561006911804645966279590601982283762847717924404757297935723327250405393022073896003170295445793337008564411753869801443819520) * (21519928221814704854351028023736536651707354717697712543448505590656639370700638237453203004429180836716212560851468658749608559207280827385369468104343552000000000000000000000 : Int) = (10661226047208960772027536216909522539752194491285682090337850199293282371250492042431917030959530507855108219644567947321969233698359965475451484325620368754595732240614344611 : Int) * 225652802551175759573559835610175626561006911804645966279590601982283762847717924404757297935723327250405393022073896003170295445793337008564411753869801443819520 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G032082P07LogY * q11EdgeS000G032082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G032082P07LogY) * q11EdgeS000G032082P07LogP6) / ((1 : Rat) - (q11EdgeS000G032082P07LogY ^ 2))))) + ((q11EdgeS000G032082P07LogUp - q11EdgeS000G032082P07LogDown) / q11EdgeS000G032082P07LogDown)) + ((q11EdgeS000G032082P07LogK : Rat) * L2.hi)) = N3.frac (10661226047208960772027536216909522539752194491285682090337850199293282371250492042431917030959530507855108219644567947321969233698359965475451484325620368754595732240614344611) (21519928221814704854351028023736536651707354717697712543448505590656639370700638237453203004429180836716212560851468658749608559207280827385369468104343552000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (21519928221814704854351028023736536651707354717697712543448505590656639370700638237453203004429180836716212560851468658749608559207280827385369468104343552000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (544711017824 : Int) * 21519928221814704854351028023736536651707354717697712543448505590656639370700638237453203004429180836716212560851468658749608559207280827385369468104343552000000000000000000000 ≤ (10661226047177923142919229272761836479815908698746328095121453513051406961776523050225772241694673376663618422523916782700465840686743161154823626140647166345859082560107657309 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16378124418441516395439415925333366515444028871543413335933793192267973365775835660832947469821369883676054845418672079585156748890561474675350541725894814777943649620573814784 rfl
  have hInt115 : (10661226047177923142919229272761836479815908698746328095121453513051406961776523050225772241694673376663618422523916782700465840686743161154823626140647166345859082560107657309 : Int) * 1099511627776 < ((544711017824 : Int)+1) * 21519928221814704854351028023736536651707354717697712543448505590656639370700638237453203004429180836716212560851468658749608559207280827385369468104343552000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5141803803373188458911612098403170136263325846154299207514712398388666004924802576620255534607810953040157715432796579164451810316719352710018926378448737222056350379426185215 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G032082P07LogY * q11EdgeS000G032082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G032082P07LogY) * q11EdgeS000G032082P07LogP6) / ((1 : Rat) - (q11EdgeS000G032082P07LogY ^ 2))))) + ((q11EdgeS000G032082P07LogK : Rat) * L2.lo))) = N3.frac (544711017824) 1099511627776 := root129_rdn_cert (544711017824 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (21519928221814704854351028023736536651707354717697712543448505590656639370700638237453203004429180836716212560851468658749608559207280827385369468104343552000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((544711017827 : Int)-1) * 21519928221814704854351028023736536651707354717697712543448505590656639370700638237453203004429180836716212560851468658749608559207280827385369468104343552000000000000000000000 < (10661226047208960772027536216909522539752194491285682090337850199293282371250492042431917030959530507855108219644567947321969233698359965475451484325620368754595732240614344611 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7464502077994434250003976582229783814516667256017226104173557536664873144303073780070096169399537400866789601775073344595795026604805987196982288886765484700521741496023515135 rfl
  have hInt119 : (10661226047208960772027536216909522539752194491285682090337850199293282371250492042431917030959530507855108219644567947321969233698359965475451484325620368754595732240614344611 : Int) * 1099511627776 ≤ (544711017827 : Int) * 21519928221814704854351028023736536651707354717697712543448505590656639370700638237453203004429180836716212560851468658749608559207280827385369468104343552000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14055426143820270604347051441506752837190687461680486439274948053991766226397564457383106835029643435849422959076395314153813532602474840188387179217578067299478258503976484864 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G032082P07LogY * q11EdgeS000G032082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G032082P07LogY) * q11EdgeS000G032082P07LogP6) / ((1 : Rat) - (q11EdgeS000G032082P07LogY ^ 2))))) + ((q11EdgeS000G032082P07LogUp - q11EdgeS000G032082P07LogDown) / q11EdgeS000G032082P07LogDown)) + ((q11EdgeS000G032082P07LogK : Rat) * L2.hi))) = N3.frac (544711017827) 1099511627776 := root129_rup_cert (544711017827 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G032082P07LogPositive.lo = N3.frac (17022219307) (34359738368) := rfl
  have hBridge122 : q11EdgeS000G032082P07LogPositive.hi = N3.frac (544711017827) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (544711017824 : Int) * 34359738368 = (17022219307 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G032082P07LogY * q11EdgeS000G032082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G032082P07LogY) * q11EdgeS000G032082P07LogP6) / ((1 : Rat) - (q11EdgeS000G032082P07LogY ^ 2))))) + ((q11EdgeS000G032082P07LogK : Rat) * L2.lo))) = q11EdgeS000G032082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (544711017827 : Int) * 1099511627776 = (544711017827 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G032082P07LogY * q11EdgeS000G032082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G032082P07LogY) * q11EdgeS000G032082P07LogP6) / ((1 : Rat) - (q11EdgeS000G032082P07LogY ^ 2))))) + ((q11EdgeS000G032082P07LogUp - q11EdgeS000G032082P07LogDown) / q11EdgeS000G032082P07LogDown)) + ((q11EdgeS000G032082P07LogK : Rat) * L2.hi))) = q11EdgeS000G032082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G032082P07LogValue : QI := ⟨((17022219307 : Rat) / 34359738368), ((544711017827 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G032082P07LogValue_exact : logI q11EdgeS000G032082P07LogArgument = q11EdgeS000G032082P07LogValue := by
  refine q11LogI082_exact q11EdgeS000G032082P07LogArgument q11EdgeS000G032082P07LogK q11EdgeS000G032082P07LogPositive q11EdgeS000G032082P07LogValue q11EdgeS000G032082P07LogK_exact q11EdgeS000G032082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G032082P07LogArgument = N3.frac (597798107127499415041024657627681) (364250310946457399460342025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (364250310946457399460342025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 364250310946457399460342024999999 rfl
  have hInt7 : (0 : Int) * 364250310946457399460342025000000 < (597798107127499415041024657627681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 597798107127499415041024657627680 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G032082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G032082P07LogPositive.lo = N3.frac (17022219307) (34359738368) := rfl
  have hBridge10 : q11EdgeS000G032082P07LogPositive.hi = N3.frac (544711017827) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G032082P07LogValue.lo = N3.frac (17022219307) (34359738368) := rfl
  have hBridge12 : q11EdgeS000G032082P07LogValue.hi = N3.frac (544711017827) (1099511627776) := rfl
  have hInt13 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (17022219307 : Int) * 34359738368 = (17022219307 : Int) * 34359738368 := rfl
  have hBridge16 : q11EdgeS000G032082P07LogPositive.lo = q11EdgeS000G032082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (544711017827 : Int) * 1099511627776 = (544711017827 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G032082P07LogPositive.hi = q11EdgeS000G032082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G032082P07AtanMagnitude : Rat := ((24425645969406959 : Rat) / 1089002343750000)
def q11EdgeS000G032082P07AtanReduced : Rat := ((1089002343750000 : Rat) / 24425645969406959)
def q11EdgeS000G032082P07AtanRatio : Rat := ((1089002343750000 : Rat) / 24425645969406959)
def q11EdgeS000G032082P07AtanDown : Rat := ((24510523511 : Rat) / 549755813888)
def q11EdgeS000G032082P07AtanUp : Rat := ((49021047023 : Rat) / 1099511627776)
def q11EdgeS000G032082P07AtanIndex : Nat := 0
theorem q11EdgeS000G032082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G032082P07AtanArgument = q11EdgeS000G032082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS000G032082P07AtanArgument = N3.frac (24425645969406959) (1089002343750000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1089002343750000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1089002343749999 rfl
  have hInt5 : (0 : Int) * 1089002343750000 ≤ (24425645969406959 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24425645969406959 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G032082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G032082P07AtanMagnitude = N3.frac (24425645969406959) (1089002343750000) := rfl
  have hInt8 : (1089002343750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1089002343750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24425645969406959 : Int) * 1089002343750000 = (24425645969406959 : Int) * 1089002343750000 := rfl
  have hBridge11 : q11EdgeS000G032082P07AtanArgument = q11EdgeS000G032082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G032082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS000G032082P07AtanMagnitude = q11EdgeS000G032082P07AtanReduced := by
  have hBridge1 : q11EdgeS000G032082P07AtanMagnitude = N3.frac (24425645969406959) (1089002343750000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1089002343750000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1089002343749999 rfl
  have hInt5 : (1 : Int) * 1089002343750000 < (24425645969406959 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23336643625656958 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G032082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1089002343750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24425645969406959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24425645969406959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1089002343750000 * (24425645969406959 : Int) = (1089002343750000 : Int) * 1 * (24425645969406959 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G032082P07AtanMagnitude) = N3.frac (1089002343750000) (24425645969406959) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G032082P07AtanReduced = N3.frac (1089002343750000) (24425645969406959) := rfl
  have hInt14 : (24425645969406959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (24425645969406959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1089002343750000 : Int) * 24425645969406959 = (1089002343750000 : Int) * 24425645969406959 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G032082P07AtanMagnitude) = q11EdgeS000G032082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G032082P07AtanIndex_exact : atIdx q11EdgeS000G032082P07AtanReduced = q11EdgeS000G032082P07AtanIndex := by
  have hBridge1 : q11EdgeS000G032082P07AtanReduced = N3.frac (1089002343750000) (24425645969406959) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (24425645969406959 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24425645969406958 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1089002343750000 : Int) * 8 < (1 : Int) * 24425645969406959 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15713627219406958 rfl
  have hBridge13 : q11EdgeS000G032082P07AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G032082P07AtanIndex]
theorem q11EdgeS000G032082P07AtanRatio_exact : (q11EdgeS000G032082P07AtanReduced - (q11EdgeS000G032082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS000G032082P07AtanReduced * ((q11EdgeS000G032082P07AtanIndex : Rat) / 4)) = q11EdgeS000G032082P07AtanRatio := by
  have hBridge1 : q11EdgeS000G032082P07AtanReduced = N3.frac (1089002343750000) (24425645969406959) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G032082P07AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G032082P07AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G032082P07AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G032082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (24425645969406959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24425645969406959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1089002343750000 : Int) * 1 - (0 : Int) * 24425645969406959) * (24425645969406959 : Int) = (1089002343750000 : Int) * 24425645969406959 * 1 := rfl
  have hBridge16 : (q11EdgeS000G032082P07AtanReduced - ((q11EdgeS000G032082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (1089002343750000) (24425645969406959) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (24425645969406959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1089002343750000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 24425645969406959 * 1 := rfl
  have hBridge22 : (q11EdgeS000G032082P07AtanReduced * ((q11EdgeS000G032082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G032082P07AtanReduced * ((q11EdgeS000G032082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (24425645969406959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24425645969406959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1089002343750000 : Int) * 1 * (24425645969406959 : Int) = (1089002343750000 : Int) * 24425645969406959 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G032082P07AtanReduced - ((q11EdgeS000G032082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G032082P07AtanReduced * ((q11EdgeS000G032082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1089002343750000) (24425645969406959) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G032082P07AtanRatio = N3.frac (1089002343750000) (24425645969406959) := rfl
  have hInt35 : (24425645969406959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (24425645969406959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1089002343750000 : Int) * 24425645969406959 = (1089002343750000 : Int) * 24425645969406959 := rfl
  have hBridge38 : ((q11EdgeS000G032082P07AtanReduced - ((q11EdgeS000G032082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G032082P07AtanReduced * ((q11EdgeS000G032082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G032082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G032082P07AtanDown_exact : rdn q11EdgeS000G032082P07AtanRatio = q11EdgeS000G032082P07AtanDown := by
  have hBridge1 : q11EdgeS000G032082P07AtanRatio = N3.frac (1089002343750000) (24425645969406959) := rfl
  have hInt2 : 0 < (24425645969406959 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (49021047022 : Int) * 24425645969406959 ≤ (1089002343750000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19418289406973902 rfl
  have hInt4 : (1089002343750000 : Int) * 1099511627776 < ((49021047022 : Int)+1) * 24425645969406959 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5007356562433056 rfl
  have hBridge5 : (rdn q11EdgeS000G032082P07AtanRatio) = N3.frac (49021047022) 1099511627776 := root129_rdn_cert (49021047022 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G032082P07AtanDown = N3.frac (24510523511) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (49021047022 : Int) * 549755813888 = (24510523511 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G032082P07AtanRatio) = q11EdgeS000G032082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G032082P07AtanUp_exact : rup q11EdgeS000G032082P07AtanRatio = q11EdgeS000G032082P07AtanUp := by
  have hBridge1 : q11EdgeS000G032082P07AtanRatio = N3.frac (1089002343750000) (24425645969406959) := rfl
  have hInt2 : 0 < (24425645969406959 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((49021047023 : Int)-1) * 24425645969406959 < (1089002343750000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19418289406973901 rfl
  have hInt4 : (1089002343750000 : Int) * 1099511627776 ≤ (49021047023 : Int) * 24425645969406959 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5007356562433057 rfl
  have hBridge5 : (rup q11EdgeS000G032082P07AtanRatio) = N3.frac (49021047023) 1099511627776 := root129_rup_cert (49021047023 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G032082P07AtanUp = N3.frac (49021047023) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (49021047023 : Int) * 1099511627776 = (49021047023 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G032082P07AtanRatio) = q11EdgeS000G032082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G032082P07AtanH0 : Rat := ((8732006226015021472577266237721930466378935475365966453838663676713583186907276313182781475339570099187269039915535606677 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS000G032082P07AtanH1 : Rat := ((9625495418759804800130383542423953484997519294476814701088420321940486500734567708909133897961723 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS000G032082P07AtanH2 : Rat := ((19104519053009009562041219416389965390372959649680643983682651703831136117 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS000G032082P07AtanH3 : Rat := ((9029083205001814066631169864570547099691101757599 : Rat) / (693 * 2 ^ 156))
def q11EdgeS000G032082P07AtanH4 : Rat := ((3319139112075180676537895 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G032082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G032082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G032082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G032082P07AtanP1 : Rat := ((600765762783283767121 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G032082P07AtanP2 : Rat := ((360919501732580783046889682239264960628641 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G032082P07AtanP3 : Rat := ((216828079761736601298251523766829643078443614612701670806712561 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G032082P07AtanP4 : Rat := ((130262886730894382855619971121282193654869990760369231904292714548949127833909506881 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G032082P07AtanP5 : Rat := ((78257482509238257492407344709823539913938682031771390696613598885943567065350051541940241676765151059601 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G032082P07AtanP6 : Rat := ((47014416173162009507220217671780435861294179691046242740098468667792830310112253536896699409728440897408075320138896075178721 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G032082P07AtanH6_exact : hsum (-q11EdgeS000G032082P07AtanDown ^ 2) 6 0 = q11EdgeS000G032082P07AtanH6 := by
  have hBridge1 : q11EdgeS000G032082P07AtanDown = N3.frac (24510523511) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24510523511 : Int) * (24510523511 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (600765762783283767121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G032082P07AtanDown * q11EdgeS000G032082P07AtanDown) = N3.frac (600765762783283767121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P07AtanDown ^ 2) = (q11EdgeS000G032082P07AtanDown * q11EdgeS000G032082P07AtanDown) := pow_two q11EdgeS000G032082P07AtanDown
  have hBridge8 : (q11EdgeS000G032082P07AtanDown ^ 2) = N3.frac (600765762783283767121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G032082P07AtanDown ^ 2)) = N3.frac (-600765762783283767121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (600765762783283767121) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G032082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G032082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G032082P07AtanH5_exact : hsum (-q11EdgeS000G032082P07AtanDown ^ 2) 5 1 = q11EdgeS000G032082P07AtanH5 := by
  have hBridge1 : q11EdgeS000G032082P07AtanDown = N3.frac (24510523511) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24510523511 : Int) * (24510523511 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (600765762783283767121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G032082P07AtanDown * q11EdgeS000G032082P07AtanDown) = N3.frac (600765762783283767121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P07AtanDown ^ 2) = (q11EdgeS000G032082P07AtanDown * q11EdgeS000G032082P07AtanDown) := pow_two q11EdgeS000G032082P07AtanDown
  have hBridge8 : (q11EdgeS000G032082P07AtanDown ^ 2) = N3.frac (600765762783283767121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G032082P07AtanDown ^ 2)) = N3.frac (-600765762783283767121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (600765762783283767121) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G032082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G032082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-600765762783283767121 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G032082P07AtanDown ^ 2)) * q11EdgeS000G032082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G032082P07AtanDown ^ 2)) * q11EdgeS000G032082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G032082P07AtanDown ^ 2)) * q11EdgeS000G032082P07AtanH6)) = q11EdgeS000G032082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G032082P07AtanDown ^ 2) 5 0 q11EdgeS000G032082P07AtanH6 q11EdgeS000G032082P07AtanH5 q11EdgeS000G032082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_a42be3cfc7c798bc : q11EdgeS000G032082P07AtanH4 = N3.frac (3319139112075180676537895) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G032082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082P07AtanH4_exact : hsum (-q11EdgeS000G032082P07AtanDown ^ 2) 4 2 = q11EdgeS000G032082P07AtanH4 := by
  have hBridge1 : q11EdgeS000G032082P07AtanDown = N3.frac (24510523511) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24510523511 : Int) * (24510523511 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (600765762783283767121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G032082P07AtanDown * q11EdgeS000G032082P07AtanDown) = N3.frac (600765762783283767121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P07AtanDown ^ 2) = (q11EdgeS000G032082P07AtanDown * q11EdgeS000G032082P07AtanDown) := pow_two q11EdgeS000G032082P07AtanDown
  have hBridge8 : (q11EdgeS000G032082P07AtanDown ^ 2) = N3.frac (600765762783283767121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G032082P07AtanDown ^ 2)) = N3.frac (-600765762783283767121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (600765762783283767121) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G032082P07AtanH4 = N3.frac (3319139112075180676537895) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a42be3cfc7c798bc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G032082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-600765762783283767121 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-600765762783283767121 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G032082P07AtanDown ^ 2)) * q11EdgeS000G032082P07AtanH5) = N3.frac (-600765762783283767121) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-600765762783283767121 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3319139112075180676537895 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G032082P07AtanDown ^ 2)) * q11EdgeS000G032082P07AtanH5)) = N3.frac (3319139112075180676537895) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3319139112075180676537895 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3319139112075180676537895 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G032082P07AtanDown ^ 2)) * q11EdgeS000G032082P07AtanH5)) = q11EdgeS000G032082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G032082P07AtanDown ^ 2) 4 1 q11EdgeS000G032082P07AtanH5 q11EdgeS000G032082P07AtanH4 q11EdgeS000G032082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b3995d55012dc616 : q11EdgeS000G032082P07AtanH3 = N3.frac (9029083205001814066631169864570547099691101757599) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G032082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082P07AtanH3_exact : hsum (-q11EdgeS000G032082P07AtanDown ^ 2) 3 3 = q11EdgeS000G032082P07AtanH3 := by
  have hBridge1 : q11EdgeS000G032082P07AtanDown = N3.frac (24510523511) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24510523511 : Int) * (24510523511 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (600765762783283767121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G032082P07AtanDown * q11EdgeS000G032082P07AtanDown) = N3.frac (600765762783283767121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P07AtanDown ^ 2) = (q11EdgeS000G032082P07AtanDown * q11EdgeS000G032082P07AtanDown) := pow_two q11EdgeS000G032082P07AtanDown
  have hBridge8 : (q11EdgeS000G032082P07AtanDown ^ 2) = N3.frac (600765762783283767121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G032082P07AtanDown ^ 2)) = N3.frac (-600765762783283767121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (600765762783283767121) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G032082P07AtanH3 = N3.frac (9029083205001814066631169864570547099691101757599) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b3995d55012dc616
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G032082P07AtanH4 = N3.frac (3319139112075180676537895) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a42be3cfc7c798bc
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-600765762783283767121 : Int) * (3319139112075180676537895 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-1994025140449677107732862551636297775711550295 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G032082P07AtanDown ^ 2)) * q11EdgeS000G032082P07AtanH4) = N3.frac (-1994025140449677107732862551636297775711550295) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-1994025140449677107732862551636297775711550295 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9029083205001814066631169864570547099691101757599 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G032082P07AtanDown ^ 2)) * q11EdgeS000G032082P07AtanH4)) = N3.frac (9029083205001814066631169864570547099691101757599) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9029083205001814066631169864570547099691101757599 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9029083205001814066631169864570547099691101757599 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G032082P07AtanDown ^ 2)) * q11EdgeS000G032082P07AtanH4)) = q11EdgeS000G032082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G032082P07AtanDown ^ 2) 3 2 q11EdgeS000G032082P07AtanH4 q11EdgeS000G032082P07AtanH3 q11EdgeS000G032082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e6dfe4401df65ea9 : q11EdgeS000G032082P07AtanH2 = N3.frac (19104519053009009562041219416389965390372959649680643983682651703831136117) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G032082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082P07AtanH2_exact : hsum (-q11EdgeS000G032082P07AtanDown ^ 2) 2 4 = q11EdgeS000G032082P07AtanH2 := by
  have hBridge1 : q11EdgeS000G032082P07AtanDown = N3.frac (24510523511) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24510523511 : Int) * (24510523511 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (600765762783283767121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G032082P07AtanDown * q11EdgeS000G032082P07AtanDown) = N3.frac (600765762783283767121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P07AtanDown ^ 2) = (q11EdgeS000G032082P07AtanDown * q11EdgeS000G032082P07AtanDown) := pow_two q11EdgeS000G032082P07AtanDown
  have hBridge8 : (q11EdgeS000G032082P07AtanDown ^ 2) = N3.frac (600765762783283767121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G032082P07AtanDown ^ 2)) = N3.frac (-600765762783283767121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (600765762783283767121) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G032082P07AtanH2 = N3.frac (19104519053009009562041219416389965390372959649680643983682651703831136117) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e6dfe4401df65ea9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G032082P07AtanH3 = N3.frac (9029083205001814066631169864570547099691101757599) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b3995d55012dc616
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-600765762783283767121 : Int) * (9029083205001814066631169864570547099691101757599 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-5424364058886651345584766768389832764302884235133509445573088908102479 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G032082P07AtanDown ^ 2)) * q11EdgeS000G032082P07AtanH3) = N3.frac (-5424364058886651345584766768389832764302884235133509445573088908102479) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-5424364058886651345584766768389832764302884235133509445573088908102479 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19104519053009009562041219416389965390372959649680643983682651703831136117 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G032082P07AtanDown ^ 2)) * q11EdgeS000G032082P07AtanH3)) = N3.frac (19104519053009009562041219416389965390372959649680643983682651703831136117) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19104519053009009562041219416389965390372959649680643983682651703831136117 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19104519053009009562041219416389965390372959649680643983682651703831136117 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G032082P07AtanDown ^ 2)) * q11EdgeS000G032082P07AtanH3)) = q11EdgeS000G032082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G032082P07AtanDown ^ 2) 2 3 q11EdgeS000G032082P07AtanH3 q11EdgeS000G032082P07AtanH2 q11EdgeS000G032082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_33e33ea60db44183 : q11EdgeS000G032082P07AtanH1 = N3.frac (9625495418759804800130383542423953484997519294476814701088420321940486500734567708909133897961723) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G032082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082P07AtanH1_exact : hsum (-q11EdgeS000G032082P07AtanDown ^ 2) 1 5 = q11EdgeS000G032082P07AtanH1 := by
  have hBridge1 : q11EdgeS000G032082P07AtanDown = N3.frac (24510523511) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24510523511 : Int) * (24510523511 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (600765762783283767121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G032082P07AtanDown * q11EdgeS000G032082P07AtanDown) = N3.frac (600765762783283767121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P07AtanDown ^ 2) = (q11EdgeS000G032082P07AtanDown * q11EdgeS000G032082P07AtanDown) := pow_two q11EdgeS000G032082P07AtanDown
  have hBridge8 : (q11EdgeS000G032082P07AtanDown ^ 2) = N3.frac (600765762783283767121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G032082P07AtanDown ^ 2)) = N3.frac (-600765762783283767121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (600765762783283767121) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G032082P07AtanH1 = N3.frac (9625495418759804800130383542423953484997519294476814701088420321940486500734567708909133897961723) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_33e33ea60db44183
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G032082P07AtanH2 = N3.frac (19104519053009009562041219416389965390372959649680643983682651703831136117) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e6dfe4401df65ea9
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-600765762783283767121 : Int) * (19104519053009009562041219416389965390372959649680643983682651703831136117 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-11477340961488735675280795958205469557651499749489788321083807101168902689806647639777080209157 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G032082P07AtanDown ^ 2)) * q11EdgeS000G032082P07AtanH2) = N3.frac (-11477340961488735675280795958205469557651499749489788321083807101168902689806647639777080209157) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-11477340961488735675280795958205469557651499749489788321083807101168902689806647639777080209157 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9625495418759804800130383542423953484997519294476814701088420321940486500734567708909133897961723 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G032082P07AtanDown ^ 2)) * q11EdgeS000G032082P07AtanH2)) = N3.frac (9625495418759804800130383542423953484997519294476814701088420321940486500734567708909133897961723) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9625495418759804800130383542423953484997519294476814701088420321940486500734567708909133897961723 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9625495418759804800130383542423953484997519294476814701088420321940486500734567708909133897961723 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G032082P07AtanDown ^ 2)) * q11EdgeS000G032082P07AtanH2)) = q11EdgeS000G032082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G032082P07AtanDown ^ 2) 1 4 q11EdgeS000G032082P07AtanH2 q11EdgeS000G032082P07AtanH1 q11EdgeS000G032082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_cc0892f732392a27 : q11EdgeS000G032082P07AtanH0 = N3.frac (8732006226015021472577266237721930466378935475365966453838663676713583186907276313182781475339570099187269039915535606677) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G032082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082P07AtanH0_exact : hsum (-q11EdgeS000G032082P07AtanDown ^ 2) 0 6 = q11EdgeS000G032082P07AtanH0 := by
  have hBridge1 : q11EdgeS000G032082P07AtanDown = N3.frac (24510523511) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24510523511 : Int) * (24510523511 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (600765762783283767121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G032082P07AtanDown * q11EdgeS000G032082P07AtanDown) = N3.frac (600765762783283767121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P07AtanDown ^ 2) = (q11EdgeS000G032082P07AtanDown * q11EdgeS000G032082P07AtanDown) := pow_two q11EdgeS000G032082P07AtanDown
  have hBridge8 : (q11EdgeS000G032082P07AtanDown ^ 2) = N3.frac (600765762783283767121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G032082P07AtanDown ^ 2)) = N3.frac (-600765762783283767121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (600765762783283767121) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G032082P07AtanH0 = N3.frac (8732006226015021472577266237721930466378935475365966453838663676713583186907276313182781475339570099187269039915535606677) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_cc0892f732392a27
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G032082P07AtanH1 = N3.frac (9625495418759804800130383542423953484997519294476814701088420321940486500734567708909133897961723) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_33e33ea60db44183
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-600765762783283767121 : Int) * (9625495418759804800130383542423953484997519294476814701088420321940486500734567708909133897961723 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-5782668097418237537733694885917331035547505252450999245549868611948073139945112004446209343708793318008783214903909483 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G032082P07AtanDown ^ 2)) * q11EdgeS000G032082P07AtanH1) = N3.frac (-5782668097418237537733694885917331035547505252450999245549868611948073139945112004446209343708793318008783214903909483) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-5782668097418237537733694885917331035547505252450999245549868611948073139945112004446209343708793318008783214903909483 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8732006226015021472577266237721930466378935475365966453838663676713583186907276313182781475339570099187269039915535606677 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G032082P07AtanDown ^ 2)) * q11EdgeS000G032082P07AtanH1)) = N3.frac (8732006226015021472577266237721930466378935475365966453838663676713583186907276313182781475339570099187269039915535606677) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8732006226015021472577266237721930466378935475365966453838663676713583186907276313182781475339570099187269039915535606677 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8732006226015021472577266237721930466378935475365966453838663676713583186907276313182781475339570099187269039915535606677 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G032082P07AtanDown ^ 2)) * q11EdgeS000G032082P07AtanH1)) = q11EdgeS000G032082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G032082P07AtanDown ^ 2) 0 5 q11EdgeS000G032082P07AtanH1 q11EdgeS000G032082P07AtanH0 q11EdgeS000G032082P07AtanH1_exact hBridge33
theorem q11EdgeS000G032082P07AtanP0_exact : (q11EdgeS000G032082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G032082P07AtanP0 := by
  have hBridge1 : q11EdgeS000G032082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G032082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_bd86b3564425c69a : q11EdgeS000G032082P07AtanP1 = N3.frac (600765762783283767121) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G032082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082P07AtanP1_exact : (q11EdgeS000G032082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G032082P07AtanP1 := by
  have hBridge1 : q11EdgeS000G032082P07AtanP1 = N3.frac (600765762783283767121) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_bd86b3564425c69a
  have hBridge2 : q11EdgeS000G032082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G032082P07AtanDown = N3.frac (24510523511) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24510523511 : Int) * (24510523511 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (600765762783283767121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G032082P07AtanDown * q11EdgeS000G032082P07AtanDown) = N3.frac (600765762783283767121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082P07AtanDown ^ 2) = (q11EdgeS000G032082P07AtanDown * q11EdgeS000G032082P07AtanDown) := pow_two q11EdgeS000G032082P07AtanDown
  have hBridge10 : (q11EdgeS000G032082P07AtanDown ^ 2) = N3.frac (600765762783283767121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (600765762783283767121 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (600765762783283767121 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G032082P07AtanP0 * (q11EdgeS000G032082P07AtanDown ^ 2)) = N3.frac (600765762783283767121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (600765762783283767121 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (600765762783283767121 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G032082P07AtanP0 * (q11EdgeS000G032082P07AtanDown ^ 2)) = q11EdgeS000G032082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082P07AtanDown ^ 2) 0 q11EdgeS000G032082P07AtanP0 q11EdgeS000G032082P07AtanP1 q11EdgeS000G032082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_bb9e74549c584772 : q11EdgeS000G032082P07AtanP2 = N3.frac (360919501732580783046889682239264960628641) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G032082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082P07AtanP2_exact : (q11EdgeS000G032082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G032082P07AtanP2 := by
  have hBridge1 : q11EdgeS000G032082P07AtanP2 = N3.frac (360919501732580783046889682239264960628641) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_bb9e74549c584772
  have hBridge2 : q11EdgeS000G032082P07AtanP1 = N3.frac (600765762783283767121) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_bd86b3564425c69a
  have hBridge3 : q11EdgeS000G032082P07AtanDown = N3.frac (24510523511) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24510523511 : Int) * (24510523511 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (600765762783283767121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G032082P07AtanDown * q11EdgeS000G032082P07AtanDown) = N3.frac (600765762783283767121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082P07AtanDown ^ 2) = (q11EdgeS000G032082P07AtanDown * q11EdgeS000G032082P07AtanDown) := pow_two q11EdgeS000G032082P07AtanDown
  have hBridge10 : (q11EdgeS000G032082P07AtanDown ^ 2) = N3.frac (600765762783283767121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (600765762783283767121 : Int) * (600765762783283767121 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (360919501732580783046889682239264960628641 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G032082P07AtanP1 * (q11EdgeS000G032082P07AtanDown ^ 2)) = N3.frac (360919501732580783046889682239264960628641) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (360919501732580783046889682239264960628641 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (360919501732580783046889682239264960628641 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G032082P07AtanP1 * (q11EdgeS000G032082P07AtanDown ^ 2)) = q11EdgeS000G032082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082P07AtanDown ^ 2) 1 q11EdgeS000G032082P07AtanP1 q11EdgeS000G032082P07AtanP2 q11EdgeS000G032082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_36a38378f1411e0e : q11EdgeS000G032082P07AtanP3 = N3.frac (216828079761736601298251523766829643078443614612701670806712561) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G032082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082P07AtanP3_exact : (q11EdgeS000G032082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G032082P07AtanP3 := by
  have hBridge1 : q11EdgeS000G032082P07AtanP3 = N3.frac (216828079761736601298251523766829643078443614612701670806712561) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_36a38378f1411e0e
  have hBridge2 : q11EdgeS000G032082P07AtanP2 = N3.frac (360919501732580783046889682239264960628641) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_bb9e74549c584772
  have hBridge3 : q11EdgeS000G032082P07AtanDown = N3.frac (24510523511) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24510523511 : Int) * (24510523511 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (600765762783283767121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G032082P07AtanDown * q11EdgeS000G032082P07AtanDown) = N3.frac (600765762783283767121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082P07AtanDown ^ 2) = (q11EdgeS000G032082P07AtanDown * q11EdgeS000G032082P07AtanDown) := pow_two q11EdgeS000G032082P07AtanDown
  have hBridge10 : (q11EdgeS000G032082P07AtanDown ^ 2) = N3.frac (600765762783283767121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (360919501732580783046889682239264960628641 : Int) * (600765762783283767121 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (216828079761736601298251523766829643078443614612701670806712561 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G032082P07AtanP2 * (q11EdgeS000G032082P07AtanDown ^ 2)) = N3.frac (216828079761736601298251523766829643078443614612701670806712561) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (216828079761736601298251523766829643078443614612701670806712561 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (216828079761736601298251523766829643078443614612701670806712561 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G032082P07AtanP2 * (q11EdgeS000G032082P07AtanDown ^ 2)) = q11EdgeS000G032082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082P07AtanDown ^ 2) 2 q11EdgeS000G032082P07AtanP2 q11EdgeS000G032082P07AtanP3 q11EdgeS000G032082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_bb502b868370686c : q11EdgeS000G032082P07AtanP4 = N3.frac (130262886730894382855619971121282193654869990760369231904292714548949127833909506881) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G032082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082P07AtanP4_exact : (q11EdgeS000G032082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G032082P07AtanP4 := by
  have hBridge1 : q11EdgeS000G032082P07AtanP4 = N3.frac (130262886730894382855619971121282193654869990760369231904292714548949127833909506881) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_bb502b868370686c
  have hBridge2 : q11EdgeS000G032082P07AtanP3 = N3.frac (216828079761736601298251523766829643078443614612701670806712561) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_36a38378f1411e0e
  have hBridge3 : q11EdgeS000G032082P07AtanDown = N3.frac (24510523511) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24510523511 : Int) * (24510523511 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (600765762783283767121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G032082P07AtanDown * q11EdgeS000G032082P07AtanDown) = N3.frac (600765762783283767121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082P07AtanDown ^ 2) = (q11EdgeS000G032082P07AtanDown * q11EdgeS000G032082P07AtanDown) := pow_two q11EdgeS000G032082P07AtanDown
  have hBridge10 : (q11EdgeS000G032082P07AtanDown ^ 2) = N3.frac (600765762783283767121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (216828079761736601298251523766829643078443614612701670806712561 : Int) * (600765762783283767121 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (130262886730894382855619971121282193654869990760369231904292714548949127833909506881 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G032082P07AtanP3 * (q11EdgeS000G032082P07AtanDown ^ 2)) = N3.frac (130262886730894382855619971121282193654869990760369231904292714548949127833909506881) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (130262886730894382855619971121282193654869990760369231904292714548949127833909506881 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (130262886730894382855619971121282193654869990760369231904292714548949127833909506881 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G032082P07AtanP3 * (q11EdgeS000G032082P07AtanDown ^ 2)) = q11EdgeS000G032082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082P07AtanDown ^ 2) 3 q11EdgeS000G032082P07AtanP3 q11EdgeS000G032082P07AtanP4 q11EdgeS000G032082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ec5e20fba74e5330 : q11EdgeS000G032082P07AtanP5 = N3.frac (78257482509238257492407344709823539913938682031771390696613598885943567065350051541940241676765151059601) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G032082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082P07AtanP5_exact : (q11EdgeS000G032082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G032082P07AtanP5 := by
  have hBridge1 : q11EdgeS000G032082P07AtanP5 = N3.frac (78257482509238257492407344709823539913938682031771390696613598885943567065350051541940241676765151059601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ec5e20fba74e5330
  have hBridge2 : q11EdgeS000G032082P07AtanP4 = N3.frac (130262886730894382855619971121282193654869990760369231904292714548949127833909506881) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_bb502b868370686c
  have hBridge3 : q11EdgeS000G032082P07AtanDown = N3.frac (24510523511) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24510523511 : Int) * (24510523511 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (600765762783283767121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G032082P07AtanDown * q11EdgeS000G032082P07AtanDown) = N3.frac (600765762783283767121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082P07AtanDown ^ 2) = (q11EdgeS000G032082P07AtanDown * q11EdgeS000G032082P07AtanDown) := pow_two q11EdgeS000G032082P07AtanDown
  have hBridge10 : (q11EdgeS000G032082P07AtanDown ^ 2) = N3.frac (600765762783283767121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (130262886730894382855619971121282193654869990760369231904292714548949127833909506881 : Int) * (600765762783283767121 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (78257482509238257492407344709823539913938682031771390696613598885943567065350051541940241676765151059601 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G032082P07AtanP4 * (q11EdgeS000G032082P07AtanDown ^ 2)) = N3.frac (78257482509238257492407344709823539913938682031771390696613598885943567065350051541940241676765151059601) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (78257482509238257492407344709823539913938682031771390696613598885943567065350051541940241676765151059601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (78257482509238257492407344709823539913938682031771390696613598885943567065350051541940241676765151059601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G032082P07AtanP4 * (q11EdgeS000G032082P07AtanDown ^ 2)) = q11EdgeS000G032082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082P07AtanDown ^ 2) 4 q11EdgeS000G032082P07AtanP4 q11EdgeS000G032082P07AtanP5 q11EdgeS000G032082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b57f62f6f405e4cc : q11EdgeS000G032082P07AtanP6 = N3.frac (47014416173162009507220217671780435861294179691046242740098468667792830310112253536896699409728440897408075320138896075178721) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G032082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082P07AtanP6_exact : (q11EdgeS000G032082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G032082P07AtanP6 := by
  have hBridge1 : q11EdgeS000G032082P07AtanP6 = N3.frac (47014416173162009507220217671780435861294179691046242740098468667792830310112253536896699409728440897408075320138896075178721) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_b57f62f6f405e4cc
  have hBridge2 : q11EdgeS000G032082P07AtanP5 = N3.frac (78257482509238257492407344709823539913938682031771390696613598885943567065350051541940241676765151059601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ec5e20fba74e5330
  have hBridge3 : q11EdgeS000G032082P07AtanDown = N3.frac (24510523511) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24510523511 : Int) * (24510523511 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (600765762783283767121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G032082P07AtanDown * q11EdgeS000G032082P07AtanDown) = N3.frac (600765762783283767121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082P07AtanDown ^ 2) = (q11EdgeS000G032082P07AtanDown * q11EdgeS000G032082P07AtanDown) := pow_two q11EdgeS000G032082P07AtanDown
  have hBridge10 : (q11EdgeS000G032082P07AtanDown ^ 2) = N3.frac (600765762783283767121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (78257482509238257492407344709823539913938682031771390696613598885943567065350051541940241676765151059601 : Int) * (600765762783283767121 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (47014416173162009507220217671780435861294179691046242740098468667792830310112253536896699409728440897408075320138896075178721 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G032082P07AtanP5 * (q11EdgeS000G032082P07AtanDown ^ 2)) = N3.frac (47014416173162009507220217671780435861294179691046242740098468667792830310112253536896699409728440897408075320138896075178721) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (47014416173162009507220217671780435861294179691046242740098468667792830310112253536896699409728440897408075320138896075178721 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (47014416173162009507220217671780435861294179691046242740098468667792830310112253536896699409728440897408075320138896075178721 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G032082P07AtanP5 * (q11EdgeS000G032082P07AtanDown ^ 2)) = q11EdgeS000G032082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082P07AtanDown ^ 2) 5 q11EdgeS000G032082P07AtanP5 q11EdgeS000G032082P07AtanP6 q11EdgeS000G032082P07AtanP5_exact hBridge19
def q11EdgeS000G032082P07AtanSeries : QI := ⟨((840910234260914890625235721823227371603513835225263025481153681691012152853997185625943457568924504685422465247010112718054332566960001318809751713128158769 : Rat) / (45045 * 2 ^ 507)), ((840910234278080323836713074719033143789065579685620473092656377261608645315585992627969017557863407751207344336904288004723225857960324369402327648031697359 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS000G032082P07AtanShifted : QI := ⟨((840910234260914890625235721823227371603513835225263025481153681691012152853997185625943457568924504685422465247010112718054332566960001318809751713128158769 : Rat) / (45045 * 2 ^ 507)), ((840910234278080323836713074719033143789065579685620473092656377261608645315585992627969017557863407751207344336904288004723225857960324369402327648031697359 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS000G032082P07AtanPositive : QI := ⟨((549424117625262370043348060015653169271099251215882215900491809861742807617966310934277469549140785258326320513541177231604960821733412890466508874599369643109525628226221 : Rat) / (859165191650390625 * 2 ^ 507)), ((549424117625589774700823441410091380081336906618871812039463631184900362218961273954499091672453353634363988664014565923551760583131288234279510476398639498785333532587347 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS000G032082P07AtanValue : QI := ⟨((1678120221281 : Rat) / 1099511627776), ((1678120221283 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_f1aad5fa10dc3638 : q11EdgeS000G032082P07AtanSeries.lo = N3.frac (840910234260914890625235721823227371603513835225263025481153681691012152853997185625943457568924504685422465247010112718054332566960001318809751713128158769) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G032082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f49f2774b19a50a2 : q11EdgeS000G032082P07AtanSeries.hi = N3.frac (840910234278080323836713074719033143789065579685620473092656377261608645315585992627969017557863407751207344336904288004723225857960324369402327648031697359) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G032082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082P07AtanSeries_exact : atser q11EdgeS000G032082P07AtanRatio = q11EdgeS000G032082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G032082P07AtanRatio q11EdgeS000G032082P07AtanDown q11EdgeS000G032082P07AtanUp q11EdgeS000G032082P07AtanH0 q11EdgeS000G032082P07AtanP6 q11EdgeS000G032082P07AtanSeries
    q11EdgeS000G032082P07AtanDown_exact q11EdgeS000G032082P07AtanUp_exact q11EdgeS000G032082P07AtanH0_exact q11EdgeS000G032082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G032082P07AtanDown = N3.frac (24510523511) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G032082P07AtanUp = N3.frac (49021047023) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G032082P07AtanH0 = N3.frac (8732006226015021472577266237721930466378935475365966453838663676713583186907276313182781475339570099187269039915535606677) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_cc0892f732392a27
  have hBridge7 : q11EdgeS000G032082P07AtanP6 = N3.frac (47014416173162009507220217671780435861294179691046242740098468667792830310112253536896699409728440897408075320138896075178721) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_b57f62f6f405e4cc
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (24510523511 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24510523511 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G032082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (24510523511 : Int) * (8732006226015021472577266237721930466378935475365966453838663676713583186907276313182781475339570099187269039915535606677 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (214026043900939563642774925883789891776488093004109482096049862248909983915745103451239964591685799624762159794732132941614257082947 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G032082P07AtanDown * q11EdgeS000G032082P07AtanH0) = N3.frac (214026043900939563642774925883789891776488093004109482096049862248909983915745103451239964591685799624762159794732132941614257082947) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (24510523511 : Int) * (47014416173162009507220217671780435861294179691046242740098468667792830310112253536896699409728440897408075320138896075178721 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (1152347952968226081238726669498712054408078526204847648869396578737033015793239811365299456860448772741294569095523264036253664597409431 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G032082P07AtanDown * q11EdgeS000G032082P07AtanP6) = N3.frac (1152347952968226081238726669498712054408078526204847648869396578737033015793239811365299456860448772741294569095523264036253664597409431) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1152347952968226081238726669498712054408078526204847648869396578737033015793239811365299456860448772741294569095523264036253664597409431 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (1152347952968226081238726669498712054408078526204847648869396578737033015793239811365299456860448772741294569095523264036253664597409431 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G032082P07AtanDown * q11EdgeS000G032082P07AtanP6) / (13 : Rat)) = N3.frac (1152347952968226081238726669498712054408078526204847648869396578737033015793239811365299456860448772741294569095523264036253664597409431) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((214026043900939563642774925883789891776488093004109482096049862248909983915745103451239964591685799624762159794732132941614257082947 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (1152347952968226081238726669498712054408078526204847648869396578737033015793239811365299456860448772741294569095523264036253664597409431 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (840910234260914890625235721823227371603513835225263025481153681691012152853997185625943457568924504685422465247010112718054332566960001318809751713128158769 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G032082P07AtanDown * q11EdgeS000G032082P07AtanH0) - ((q11EdgeS000G032082P07AtanDown * q11EdgeS000G032082P07AtanP6) / (13 : Rat))) = N3.frac (840910234260914890625235721823227371603513835225263025481153681691012152853997185625943457568924504685422465247010112718054332566960001318809751713128158769) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((214026043900939563642774925883789891776488093004109482096049862248909983915745103451239964591685799624762159794732132941614257082947 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (1152347952968226081238726669498712054408078526204847648869396578737033015793239811365299456860448772741294569095523264036253664597409431 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (840910234260914898611007035893034114587889654851337562529137868290606359518915476273582257016076397446947701289920107815225696398936221090047647373175515599 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G032082P07AtanDown * q11EdgeS000G032082P07AtanH0) + ((q11EdgeS000G032082P07AtanDown * q11EdgeS000G032082P07AtanP6) / (13 : Rat))) = N3.frac (840910234260914898611007035893034114587889654851337562529137868290606359518915476273582257016076397446947701289920107815225696398936221090047647373175515599) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((49021047023 : Int) * 549755813888 - (24510523511 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G032082P07AtanUp - q11EdgeS000G032082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((840910234260914898611007035893034114587889654851337562529137868290606359518915476273582257016076397446947701289920107815225696398936221090047647373175515599 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (840910234278080323836713074719033143789065579685620473092656377261608645315585992627969017557863407751207344336904288004723225857960324369402327648031697359 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G032082P07AtanDown * q11EdgeS000G032082P07AtanH0) + ((q11EdgeS000G032082P07AtanDown * q11EdgeS000G032082P07AtanP6) / (13 : Rat))) + (q11EdgeS000G032082P07AtanUp - q11EdgeS000G032082P07AtanDown)) = N3.frac (840910234278080323836713074719033143789065579685620473092656377261608645315585992627969017557863407751207344336904288004723225857960324369402327648031697359) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G032082P07AtanSeries.lo = N3.frac (840910234260914890625235721823227371603513835225263025481153681691012152853997185625943457568924504685422465247010112718054332566960001318809751713128158769) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f1aad5fa10dc3638
  have hBridge52 : q11EdgeS000G032082P07AtanSeries.hi = N3.frac (840910234278080323836713074719033143789065579685620473092656377261608645315585992627969017557863407751207344336904288004723225857960324369402327648031697359) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f49f2774b19a50a2
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (840910234260914890625235721823227371603513835225263025481153681691012152853997185625943457568924504685422465247010112718054332566960001318809751713128158769 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (840910234260914890625235721823227371603513835225263025481153681691012152853997185625943457568924504685422465247010112718054332566960001318809751713128158769 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G032082P07AtanDown * q11EdgeS000G032082P07AtanH0) - ((q11EdgeS000G032082P07AtanDown * q11EdgeS000G032082P07AtanP6) / (13 : Rat))) = q11EdgeS000G032082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (840910234278080323836713074719033143789065579685620473092656377261608645315585992627969017557863407751207344336904288004723225857960324369402327648031697359 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (840910234278080323836713074719033143789065579685620473092656377261608645315585992627969017557863407751207344336904288004723225857960324369402327648031697359 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G032082P07AtanDown * q11EdgeS000G032082P07AtanH0) + ((q11EdgeS000G032082P07AtanDown * q11EdgeS000G032082P07AtanP6) / (13 : Rat))) + (q11EdgeS000G032082P07AtanUp - q11EdgeS000G032082P07AtanDown)) = q11EdgeS000G032082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_2f14b28027188c2a : q11EdgeS000G032082P07AtanShifted.lo = N3.frac (840910234260914890625235721823227371603513835225263025481153681691012152853997185625943457568924504685422465247010112718054332566960001318809751713128158769) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G032082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ff19d109f037099d : q11EdgeS000G032082P07AtanShifted.hi = N3.frac (840910234278080323836713074719033143789065579685620473092656377261608645315585992627969017557863407751207344336904288004723225857960324369402327648031697359) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G032082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082P07AtanShifted_exact : atanS q11EdgeS000G032082P07AtanReduced = q11EdgeS000G032082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G032082P07AtanReduced q11EdgeS000G032082P07AtanRatio q11EdgeS000G032082P07AtanIndex q11EdgeS000G032082P07AtanSeries q11EdgeS000G032082P07AtanShifted
    q11EdgeS000G032082P07AtanIndex_exact q11EdgeS000G032082P07AtanRatio_exact q11EdgeS000G032082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G032082P07AtanSeries.lo = N3.frac (840910234260914890625235721823227371603513835225263025481153681691012152853997185625943457568924504685422465247010112718054332566960001318809751713128158769) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f1aad5fa10dc3638
  have hBridge5 : q11EdgeS000G032082P07AtanSeries.hi = N3.frac (840910234278080323836713074719033143789065579685620473092656377261608645315585992627969017557863407751207344336904288004723225857960324369402327648031697359) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f49f2774b19a50a2
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (840910234260914890625235721823227371603513835225263025481153681691012152853997185625943457568924504685422465247010112718054332566960001318809751713128158769 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (840910234260914890625235721823227371603513835225263025481153681691012152853997185625943457568924504685422465247010112718054332566960001318809751713128158769 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G032082P07AtanSeries.lo) = N3.frac (840910234260914890625235721823227371603513835225263025481153681691012152853997185625943457568924504685422465247010112718054332566960001318809751713128158769) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (840910234278080323836713074719033143789065579685620473092656377261608645315585992627969017557863407751207344336904288004723225857960324369402327648031697359 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (840910234278080323836713074719033143789065579685620473092656377261608645315585992627969017557863407751207344336904288004723225857960324369402327648031697359 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G032082P07AtanSeries.hi) = N3.frac (840910234278080323836713074719033143789065579685620473092656377261608645315585992627969017557863407751207344336904288004723225857960324369402327648031697359) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G032082P07AtanShifted.lo = N3.frac (840910234260914890625235721823227371603513835225263025481153681691012152853997185625943457568924504685422465247010112718054332566960001318809751713128158769) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2f14b28027188c2a
  have hBridge17 : q11EdgeS000G032082P07AtanShifted.hi = N3.frac (840910234278080323836713074719033143789065579685620473092656377261608645315585992627969017557863407751207344336904288004723225857960324369402327648031697359) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ff19d109f037099d
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (840910234260914890625235721823227371603513835225263025481153681691012152853997185625943457568924504685422465247010112718054332566960001318809751713128158769 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (840910234260914890625235721823227371603513835225263025481153681691012152853997185625943457568924504685422465247010112718054332566960001318809751713128158769 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G032082P07AtanSeries.lo) = q11EdgeS000G032082P07AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (840910234278080323836713074719033143789065579685620473092656377261608645315585992627969017557863407751207344336904288004723225857960324369402327648031697359 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (840910234278080323836713074719033143789065579685620473092656377261608645315585992627969017557863407751207344336904288004723225857960324369402327648031697359 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G032082P07AtanSeries.hi) = q11EdgeS000G032082P07AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G032082P07AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_aa6e08e03055640e : q11EdgeS000G032082P07AtanPositive.lo = N3.frac (549424117625262370043348060015653169271099251215882215900491809861742807617966310934277469549140785258326320513541177231604960821733412890466508874599369643109525628226221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G032082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_82ce8caedcf6f7ff : q11EdgeS000G032082P07AtanPositive.hi = N3.frac (549424117625589774700823441410091380081336906618871812039463631184900362218961273954499091672453353634363988664014565923551760583131288234279510476398639498785333532587347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G032082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082P07AtanPositive_exact : atanP q11EdgeS000G032082P07AtanMagnitude = q11EdgeS000G032082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G032082P07AtanMagnitude q11EdgeS000G032082P07AtanReduced q11EdgeS000G032082P07AtanShifted q11EdgeS000G032082P07AtanPositive
    q11EdgeS000G032082P07AtanReduced_exact q11EdgeS000G032082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G032082P07AtanMagnitude = N3.frac (24425645969406959) (1089002343750000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1089002343750000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1089002343749999 rfl
  have hInt7 : (1 : Int) * 1089002343750000 < (24425645969406959 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23336643625656958 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G032082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G032082P07AtanShifted.lo = N3.frac (840910234260914890625235721823227371603513835225263025481153681691012152853997185625943457568924504685422465247010112718054332566960001318809751713128158769) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2f14b28027188c2a
  have hBridge24 : q11EdgeS000G032082P07AtanShifted.hi = N3.frac (840910234278080323836713074719033143789065579685620473092656377261608645315585992627969017557863407751207344336904288004723225857960324369402327648031697359) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ff19d109f037099d
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (840910234278080323836713074719033143789065579685620473092656377261608645315585992627969017557863407751207344336904288004723225857960324369402327648031697359 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (549424117625262370043348060015653169271099251215882215900491809861742807617966310934277469549140785258326320513541177231604960821733412890466508874599369643109525628226221 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G032082P07AtanShifted.hi) = N3.frac (549424117625262370043348060015653169271099251215882215900491809861742807617966310934277469549140785258326320513541177231604960821733412890466508874599369643109525628226221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (840910234260914890625235721823227371603513835225263025481153681691012152853997185625943457568924504685422465247010112718054332566960001318809751713128158769 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (549424117625589774700823441410091380081336906618871812039463631184900362218961273954499091672453353634363988664014565923551760583131288234279510476398639498785333532587347 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G032082P07AtanShifted.lo) = N3.frac (549424117625589774700823441410091380081336906618871812039463631184900362218961273954499091672453353634363988664014565923551760583131288234279510476398639498785333532587347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G032082P07AtanPositive.lo = N3.frac (549424117625262370043348060015653169271099251215882215900491809861742807617966310934277469549140785258326320513541177231604960821733412890466508874599369643109525628226221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_aa6e08e03055640e
  have hBridge46 : q11EdgeS000G032082P07AtanPositive.hi = N3.frac (549424117625589774700823441410091380081336906618871812039463631184900362218961273954499091672453353634363988664014565923551760583131288234279510476398639498785333532587347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_82ce8caedcf6f7ff
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (549424117625262370043348060015653169271099251215882215900491809861742807617966310934277469549140785258326320513541177231604960821733412890466508874599369643109525628226221 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (549424117625262370043348060015653169271099251215882215900491809861742807617966310934277469549140785258326320513541177231604960821733412890466508874599369643109525628226221 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G032082P07AtanShifted.hi) = q11EdgeS000G032082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (549424117625589774700823441410091380081336906618871812039463631184900362218961273954499091672453353634363988664014565923551760583131288234279510476398639498785333532587347 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (549424117625589774700823441410091380081336906618871812039463631184900362218961273954499091672453353634363988664014565923551760583131288234279510476398639498785333532587347 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G032082P07AtanShifted.lo) = q11EdgeS000G032082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G032082P07AtanValue_exact : atanI q11EdgeS000G032082P07AtanArgument = q11EdgeS000G032082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G032082P07AtanArgument q11EdgeS000G032082P07AtanMagnitude q11EdgeS000G032082P07AtanPositive q11EdgeS000G032082P07AtanValue
    q11EdgeS000G032082P07AtanMagnitude_exact q11EdgeS000G032082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G032082P07AtanArgument = N3.frac (24425645969406959) (1089002343750000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1089002343750000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1089002343749999 rfl
  have hInt7 : (0 : Int) * 1089002343750000 ≤ (24425645969406959 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24425645969406959 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G032082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G032082P07AtanPositive.lo = N3.frac (549424117625262370043348060015653169271099251215882215900491809861742807617966310934277469549140785258326320513541177231604960821733412890466508874599369643109525628226221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_aa6e08e03055640e
  have hBridge10 : q11EdgeS000G032082P07AtanPositive.hi = N3.frac (549424117625589774700823441410091380081336906618871812039463631184900362218961273954499091672453353634363988664014565923551760583131288234279510476398639498785333532587347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_82ce8caedcf6f7ff
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1678120221281 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (549424117625262370043348060015653169271099251215882215900491809861742807617966310934277469549140785258326320513541177231604960821733412890466508874599369643109525628226221 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 148446954341656008697383123973775920229679694267873700899686383485811053468989082406707795456393554362410464392527268381415147349556381721860958263143505742201263275114496 rfl
  have hInt13 : (549424117625262370043348060015653169271099251215882215900491809861742807617966310934277469549140785258326320513541177231604960821733412890466508874599369643109525628226221 : Int) * 1099511627776 < ((1678120221281 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 211538104087742698662832036899269010950981050273165980355867473144780613667359954030589326879593634990279210135123960619098015055495882755890954640331694257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS000G032082P07AtanPositive.lo) = N3.frac (1678120221281) 1099511627776 := root129_rdn_cert (1678120221281 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1678120221283 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (549424117625589774700823441410091380081336906618871812039463631184900362218961273954499091672453353634363988664014565923551760583131288234279510476398639498785333532587347 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 148447123794457624982349844118175326599871057280585993664521510306789365873440991043986125496883746228027695518053267429408313408273158990919614782064447210190240871350271 rfl
  have hInt17 : (549424117625589774700823441410091380081336906618871812039463631184900362218961273954499091672453353634363988664014565923551760583131288234279510476398639498785333532587347 : Int) * 1099511627776 ≤ (1678120221283 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 211537934634941082377865316754869604580789687260453687591032346323802301262908045393310996839103443124661979009597961571104848996779105486832298121410752789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS000G032082P07AtanPositive.hi) = N3.frac (1678120221283) 1099511627776 := root129_rup_cert (1678120221283 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G032082P07AtanValue.lo = N3.frac (1678120221281) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G032082P07AtanValue.hi = N3.frac (1678120221283) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1678120221281 : Int) * 1099511627776 = (1678120221281 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G032082P07AtanPositive.lo) = q11EdgeS000G032082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1678120221283 : Int) * 1099511627776 = (1678120221283 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G032082P07AtanPositive.hi) = q11EdgeS000G032082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G032082P07 : EV := ⟨⟨((-240712805505 : Rat) / 274877906944), ((-962851222017 : Rat) / 1099511627776)⟩, ⟨((17022219307 : Rat) / 68719476736), ((544711017827 : Rat) / 2199023255552)⟩, ⟨((1678120221281 : Rat) / 1099511627776), ((1678120221283 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G032082P07AtU_exact : edge q11EdgeS000G032082P07U q11EdgeS000G032082Y = q11EdgeS000G032082P07 := by
  refine q11Edge082_exact q11EdgeS000G032082P07U q11EdgeS000G032082Y q11EdgeS000G032082P07LogArgument q11EdgeS000G032082P07AtanArgument q11EdgeS000G032082P07LogValue q11EdgeS000G032082P07AtanValue q11EdgeS000G032082P07
    q11EdgeS000G032082P07LogArgument_exact q11EdgeS000G032082P07AtanArgument_exact q11EdgeS000G032082P07LogValue_exact q11EdgeS000G032082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G032082P07U = N3.frac (24425645969406959) (19085342830205000) := rfl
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
  have hInt18 : (0 : Int) * 19085342830205000 ≤ (24425645969406959 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24425645969406959 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G032082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (3817068566041 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3817068566040 rfl
  have hInt22 : (0 : Int) * 3817068566041 ≤ (217800468750 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 217800468750 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G032082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G032082P07LogValue.lo = N3.frac (17022219307) (34359738368) := rfl
  have hBridge25 : q11EdgeS000G032082P07LogValue.hi = N3.frac (544711017827) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (17022219307 : Int) * (68719476736 : Int) = (17022219307 : Int) * 2 * 34359738368 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082P07LogValue.lo) = N3.frac (17022219307) (68719476736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (544711017827 : Int) * (2199023255552 : Int) = (544711017827 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082P07LogValue.hi) = N3.frac (544711017827) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G032082P07AtanValue.lo = N3.frac (1678120221281) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G032082P07AtanValue.hi = N3.frac (1678120221283) (1099511627776) := rfl
  have hInt38 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((17022219307 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-51697257429 : Int) * 68719476736 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082P07LogValue.lo) - (1 : Rat)) = N3.frac (-51697257429) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (19085342830205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1311534772618856895610880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (24425645969406959 : Int) * (-51697257429 : Int) * (1311534772618856895610880000 : Int) = (-1262738907550047817887048411 : Int) * 19085342830205000 * 68719476736 := rfl
  have hBridge47 : (q11EdgeS000G032082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082P07LogValue.lo) - (1 : Rat))) = N3.frac (-1262738907550047817887048411) (1311534772618856895610880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (3817068566041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2098455636190171032977408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (217800468750 : Int) * (1678120221281 : Int) * (2098455636190171032977408 : Int) = (182747685406927762734375 : Int) * 3817068566041 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G032082Y * q11EdgeS000G032082P07AtanValue.lo) = N3.frac (182747685406927762734375) (2098455636190171032977408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1311534772618856895610880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2098455636190171032977408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (327883693154714223902720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1262738907550047817887048411 : Int) * 2098455636190171032977408 + (182747685406927762734375 : Int) * 1311534772618856895610880000) * (327883693154714223902720000 : Int) = (-287130401042679491544516009 : Int) * 1311534772618856895610880000 * 2098455636190171032977408 := rfl
  have hBridge57 : ((q11EdgeS000G032082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS000G032082Y * q11EdgeS000G032082P07AtanValue.lo)) = N3.frac (-287130401042679491544516009) (327883693154714223902720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((544711017827 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1654312237725 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082P07LogValue.hi) - (1 : Rat)) = N3.frac (-1654312237725) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (19085342830205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1678764508952136826381926400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (24425645969406959 : Int) * (-1654312237725 : Int) * (1678764508952136826381926400 : Int) = (-1616305801661130129379093131 : Int) * 19085342830205000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G032082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082P07LogValue.hi) - (1 : Rat))) = N3.frac (-1616305801661130129379093131) (1678764508952136826381926400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (3817068566041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2098455636190171032977408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (217800468750 : Int) * (1678120221283 : Int) * (2098455636190171032977408 : Int) = (182747685407145563203125 : Int) * 3817068566041 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G032082Y * q11EdgeS000G032082P07AtanValue.hi) = N3.frac (182747685407145563203125) (2098455636190171032977408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1678764508952136826381926400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2098455636190171032977408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1678764508952136826381926400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1616305801661130129379093131 : Int) * 2098455636190171032977408 + (182747685407145563203125 : Int) * 1678764508952136826381926400) * (1678764508952136826381926400 : Int) = (-1470107653335413678816593131 : Int) * 1678764508952136826381926400 * 2098455636190171032977408 := rfl
  have hBridge77 : ((q11EdgeS000G032082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS000G032082Y * q11EdgeS000G032082P07AtanValue.hi)) = N3.frac (-1470107653335413678816593131) (1678764508952136826381926400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (327883693154714223902720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-962851222020 : Int) * 327883693154714223902720000 ≤ (-287130401042679491544516009 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35084011847020180213334016 rfl
  have hInt80 : (-287130401042679491544516009 : Int) * 1099511627776 < ((-962851222020 : Int)+1) * 327883693154714223902720000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 292799681307694043689385983 rfl
  have hBridge81 : (rdn ((q11EdgeS000G032082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS000G032082Y * q11EdgeS000G032082P07AtanValue.lo))) = N3.frac (-962851222020) 1099511627776 := root129_rdn_cert (-962851222020 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1678764508952136826381926400 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-962851222017 : Int)-1) * 1678764508952136826381926400 < (-1470107653335413678816593131 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 236434252209373004425068543 rfl
  have hInt84 : (-1470107653335413678816593131 : Int) * 1099511627776 ≤ (-962851222017 : Int) * 1678764508952136826381926400 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1442330256742763821956857856 rfl
  have hBridge85 : (rup ((q11EdgeS000G032082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS000G032082Y * q11EdgeS000G032082P07AtanValue.hi))) = N3.frac (-962851222017) 1099511627776 := root129_rup_cert (-962851222017 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G032082P07.g.lo = N3.frac (-240712805505) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-962851222020 : Int) * 274877906944 = (-240712805505 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G032082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS000G032082Y * q11EdgeS000G032082P07AtanValue.lo))) = q11EdgeS000G032082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G032082P07.g.hi = N3.frac (-962851222017) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-962851222017 : Int) * 1099511627776 = (-962851222017 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G032082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS000G032082Y * q11EdgeS000G032082P07AtanValue.hi))) = q11EdgeS000G032082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G032082P07.l.lo = N3.frac (17022219307) (68719476736) := rfl
  have hInt97 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (17022219307 : Int) * 68719476736 = (17022219307 : Int) * 68719476736 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082P07LogValue.lo) = q11EdgeS000G032082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G032082P07.l.hi = N3.frac (544711017827) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (544711017827 : Int) * 2199023255552 = (544711017827 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082P07LogValue.hi) = q11EdgeS000G032082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G032082P07.a.lo = N3.frac (1678120221281) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1678120221281 : Int) * 1099511627776 = (1678120221281 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G032082P07AtanValue.lo = q11EdgeS000G032082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G032082P07.a.hi = N3.frac (1678120221283) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1678120221283 : Int) * 1099511627776 = (1678120221283 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G032082P07AtanValue.hi = q11EdgeS000G032082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G032082P07_exact : edge (q11EdgeS000G032082X - pinnedEdge 7) q11EdgeS000G032082Y = q11EdgeS000G032082P07 := by
  rw [q11EdgeS000G032082P07U_exact]
  exact q11EdgeS000G032082P07AtU_exact

end Li2Lean.P0.Q11Data
end
