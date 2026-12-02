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
def q11EdgeS000G032082P01U : Rat := ((38739653092060709 : Rat) / 19085342830205000)
def q11EdgeS000G032082P01LogArgument : Rat := ((1501946647797901844827190641582681 : Rat) / 364250310946457399460342025000000)
def q11EdgeS000G032082P01AtanArgument : Rat := ((38739653092060709 : Rat) / 1089002343750000)
theorem q11EdgeS000G032082P01U_exact : q11EdgeS000G032082X - pinnedEdge 1 = q11EdgeS000G032082P01U := by
  have hBridge1 : q11EdgeS000G032082X = N3.frac (5737082081673448) (2385667853775625) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (2385667853775625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19085342830205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((5737082081673448 : Int) * 32 - (12 : Int) * 2385667853775625) * (19085342830205000 : Int) = (38739653092060709 : Int) * 2385667853775625 * 32 := rfl
  have hBridge7 : (q11EdgeS000G032082X - pinnedEdge 1) = N3.frac (38739653092060709) (19085342830205000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G032082P01U = N3.frac (38739653092060709) (19085342830205000) := rfl
  have hInt9 : (19085342830205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19085342830205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (38739653092060709 : Int) * 19085342830205000 = (38739653092060709 : Int) * 19085342830205000 := rfl
  have hBridge12 : (q11EdgeS000G032082X - pinnedEdge 1) = q11EdgeS000G032082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G032082P01LogArgument_exact : q11EdgeS000G032082P01U ^ 2 + q11EdgeS000G032082Y ^ 2 = q11EdgeS000G032082P01LogArgument := by
  have hBridge1 : q11EdgeS000G032082P01U = N3.frac (38739653092060709) (19085342830205000) := rfl
  have hInt2 : (19085342830205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (19085342830205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (364250310946457399460342025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (38739653092060709 : Int) * (38739653092060709 : Int) * (364250310946457399460342025000000 : Int) = (1500760721693208851663128141582681 : Int) * 19085342830205000 * 19085342830205000 := rfl
  have hBridge6 : (q11EdgeS000G032082P01U * q11EdgeS000G032082P01U) = N3.frac (1500760721693208851663128141582681) (364250310946457399460342025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P01U ^ 2) = (q11EdgeS000G032082P01U * q11EdgeS000G032082P01U) := pow_two q11EdgeS000G032082P01U
  have hBridge8 : (q11EdgeS000G032082P01U ^ 2) = N3.frac (1500760721693208851663128141582681) (364250310946457399460342025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1500760721693208851663128141582681 : Int) * 14570012437858295978413681 + (47437044187719726562500 : Int) * 364250310946457399460342025000000) * (364250310946457399460342025000000 : Int) = (1501946647797901844827190641582681 : Int) * 364250310946457399460342025000000 * 14570012437858295978413681 := rfl
  have hBridge21 : ((q11EdgeS000G032082P01U ^ 2) + (q11EdgeS000G032082Y ^ 2)) = N3.frac (1501946647797901844827190641582681) (364250310946457399460342025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G032082P01LogArgument = N3.frac (1501946647797901844827190641582681) (364250310946457399460342025000000) := rfl
  have hInt23 : (364250310946457399460342025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (364250310946457399460342025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1501946647797901844827190641582681 : Int) * 364250310946457399460342025000000 = (1501946647797901844827190641582681 : Int) * 364250310946457399460342025000000 := rfl
  have hBridge26 : ((q11EdgeS000G032082P01U ^ 2) + (q11EdgeS000G032082Y ^ 2)) = q11EdgeS000G032082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G032082P01AtanArgument_exact : q11EdgeS000G032082P01U / q11EdgeS000G032082Y = q11EdgeS000G032082P01AtanArgument := by
  have hBridge1 : q11EdgeS000G032082P01U = N3.frac (38739653092060709) (19085342830205000) := rfl
  have hBridge2 : q11EdgeS000G032082Y = N3.frac (217800468750) (3817068566041) := rfl
  have hInt3 : (19085342830205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3817068566041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1089002343750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (217800468750 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (38739653092060709 : Int) * 3817068566041 * (1089002343750000 : Int) = (38739653092060709 : Int) * 19085342830205000 * (217800468750 : Int) := rfl
  have hBridge8 : (q11EdgeS000G032082P01U / q11EdgeS000G032082Y) = N3.frac (38739653092060709) (1089002343750000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G032082P01AtanArgument = N3.frac (38739653092060709) (1089002343750000) := rfl
  have hInt10 : (1089002343750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1089002343750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (38739653092060709 : Int) * 1089002343750000 = (38739653092060709 : Int) * 1089002343750000 := rfl
  have hBridge13 : (q11EdgeS000G032082P01U / q11EdgeS000G032082Y) = q11EdgeS000G032082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G032082P01LogK : Int := 2
def q11EdgeS000G032082P01LogDown : Rat := ((1133429233911 : Rat) / 1099511627776)
def q11EdgeS000G032082P01LogUp : Rat := ((141678654239 : Rat) / 137438953472)
def q11EdgeS000G032082P01LogY : Rat := ((33917606135 : Rat) / 2232940861687)
theorem q11EdgeS000G032082P01LogK_exact : logRed q11EdgeS000G032082P01LogArgument = q11EdgeS000G032082P01LogK := by
  have hBridge1 : q11EdgeS000G032082P01LogArgument = N3.frac (1501946647797901844827190641582681) (364250310946457399460342025000000) := rfl
  have hInt2 : (364250310946457399460342025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (70606078308843169592565391527721 : Int) * 1501946647797901844827190641582681 + (-291136505428299702315708980364237 : Int) * 364250310946457399460342025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G032082P01LogArgument.num = (1501946647797901844827190641582681 : Int) ∧ q11EdgeS000G032082P01LogArgument.den = (364250310946457399460342025000000 : Nat) := N3.canonical hInt2 (70606078308843169592565391527721) (-291136505428299702315708980364237) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 110 ≤ 1501946647797901844827190641582681 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1501946647797901844827190641582681 : Nat) < 2 ^ (110 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1501946647797901844827190641582681 = 110 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 108 ≤ 364250310946457399460342025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (364250310946457399460342025000000 : Nat) < 2 ^ (108 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 364250310946457399460342025000000 = 108 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (364250310946457399460342025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1457001243785829597841368100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1501946647797901844827190641582681 : Int) * 1 * (1457001243785829597841368100000000 : Int) = (1501946647797901844827190641582681 : Int) * 364250310946457399460342025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G032082P01LogArgument / pow2z (2 : Int)) = N3.frac (1501946647797901844827190641582681) (1457001243785829597841368100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1457001243785829597841368100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1457001243785829597841368099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1501946647797901844827190641582681 : Int) * 3 ≤ (4 : Int) * 1457001243785829597841368100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1322165031749612856883900475251957 rfl
  have hBridge42 : (q11EdgeS000G032082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1457001243785829597841368100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1457001243785829597841368099999999 rfl
  have hInt45 : (2 : Int) * 1457001243785829597841368100000000 ≤ (1501946647797901844827190641582681 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1591837455822046338798835724748043 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G032082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (110 : Int) - 108 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G032082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G032082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1501946647797901844827190641582681 : Int) - (Nat.log2 364250310946457399460342025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G032082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS000G032082P01LogDown_exact : rdn (q11EdgeS000G032082P01LogArgument / pow2z q11EdgeS000G032082P01LogK) = q11EdgeS000G032082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G032082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G032082P01LogK]
  have hBridge8 : pow2z q11EdgeS000G032082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082P01LogArgument = N3.frac (1501946647797901844827190641582681) (364250310946457399460342025000000) := rfl
  have hInt10 : (364250310946457399460342025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1457001243785829597841368100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1501946647797901844827190641582681 : Int) * 1 * (1457001243785829597841368100000000 : Int) = (1501946647797901844827190641582681 : Int) * 364250310946457399460342025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G032082P01LogArgument / pow2z q11EdgeS000G032082P01LogK) = N3.frac (1501946647797901844827190641582681) (1457001243785829597841368100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1457001243785829597841368100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1133429233911 : Int) * 1457001243785829597841368100000000 ≤ (1501946647797901844827190641582681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1430632844486682864493740100147456 rfl
  have hInt18 : (1501946647797901844827190641582681 : Int) * 1099511627776 < ((1133429233911 : Int)+1) * 1457001243785829597841368100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26368399299146733347627999852543 rfl
  have hBridge19 : (rdn (q11EdgeS000G032082P01LogArgument / pow2z q11EdgeS000G032082P01LogK)) = N3.frac (1133429233911) 1099511627776 := root129_rdn_cert (1133429233911 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G032082P01LogDown = N3.frac (1133429233911) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1133429233911 : Int) * 1099511627776 = (1133429233911 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G032082P01LogArgument / pow2z q11EdgeS000G032082P01LogK)) = q11EdgeS000G032082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G032082P01LogUp_exact : rup (q11EdgeS000G032082P01LogArgument / pow2z q11EdgeS000G032082P01LogK) = q11EdgeS000G032082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G032082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G032082P01LogK]
  have hBridge8 : pow2z q11EdgeS000G032082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082P01LogArgument = N3.frac (1501946647797901844827190641582681) (364250310946457399460342025000000) := rfl
  have hInt10 : (364250310946457399460342025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1457001243785829597841368100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1501946647797901844827190641582681 : Int) * 1 * (1457001243785829597841368100000000 : Int) = (1501946647797901844827190641582681 : Int) * 364250310946457399460342025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G032082P01LogArgument / pow2z q11EdgeS000G032082P01LogK) = N3.frac (1501946647797901844827190641582681) (1457001243785829597841368100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1457001243785829597841368100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1133429233912 : Int)-1) * 1457001243785829597841368100000000 < (1501946647797901844827190641582681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1430632844486682864493740100147455 rfl
  have hInt18 : (1501946647797901844827190641582681 : Int) * 1099511627776 ≤ (1133429233912 : Int) * 1457001243785829597841368100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26368399299146733347627999852544 rfl
  have hBridge19 : (rup (q11EdgeS000G032082P01LogArgument / pow2z q11EdgeS000G032082P01LogK)) = N3.frac (1133429233912) 1099511627776 := root129_rup_cert (1133429233912 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G032082P01LogUp = N3.frac (141678654239) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1133429233912 : Int) * 137438953472 = (141678654239 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G032082P01LogArgument / pow2z q11EdgeS000G032082P01LogK)) = q11EdgeS000G032082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G032082P01LogY_exact : logCoordinate q11EdgeS000G032082P01LogDown = q11EdgeS000G032082P01LogY := by
  have hBridge1 : q11EdgeS000G032082P01LogDown = N3.frac (1133429233911) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1133429233911 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (33917606135 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G032082P01LogDown - (1 : Rat)) = N3.frac (33917606135) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1133429233911 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2232940861687 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G032082P01LogDown + (1 : Rat)) = N3.frac (2232940861687) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2232940861687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2232940861687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33917606135 : Int) * 1099511627776 * (2232940861687 : Int) = (33917606135 : Int) * 1099511627776 * (2232940861687 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G032082P01LogDown - (1 : Rat)) / (q11EdgeS000G032082P01LogDown + (1 : Rat))) = N3.frac (33917606135) (2232940861687) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G032082P01LogDown = ((q11EdgeS000G032082P01LogDown - (1 : Rat)) / (q11EdgeS000G032082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G032082P01LogDown = N3.frac (33917606135) (2232940861687) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G032082P01LogY = N3.frac (33917606135) (2232940861687) := rfl
  have hInt23 : (2232940861687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2232940861687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (33917606135 : Int) * 2232940861687 = (33917606135 : Int) * 2232940861687 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G032082P01LogDown = q11EdgeS000G032082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G032082P01LogH0 : Rat := ((305099018437071835825670697154280728212625153776907028385879946700912857951256637099041776220281473304962476173745882734293476 : Rat) / 305075552266566912673011345935713138915481287166545846449957870276964246555378859163463296267445927849109531293012938252684051)
def q11EdgeS000G032082P01LogH1 : Rat := ((20398199575090523624912557831069063817386805864326184849545732459300182829961565714992100719712272513 : Rat) / 61186127002457274847809372481148436269417341904393578402748145034576217992738458129560259014994732579)
def q11EdgeS000G032082P01LogH2 : Rat := ((12273547337332777493696368373609083907640527681137781410313286561565900966816 : Rat) / 61357622886307993002965590716225970889235730178663895896366021075154128563455)
def q11EdgeS000G032082P01LogH3 : Rat := ((2461625728922619275124260811338641782360861791023439 : Rat) / 17228287845544032478156778050069828606255445123189973)
def q11EdgeS000G032082P01LogH4 : Rat := ((54856627445759663616089684 : Rat) / 493616464287356724384110931)
def q11EdgeS000G032082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G032082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G032082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G032082P01LogP1 : Rat := ((1150404005928989638225 : Rat) / 4986024891791482064485969)
def q11EdgeS000G032082P01LogP2 : Rat := ((1323429376857466826698103930179416381150625 : Rat) / 24860444221564260430240660966911729590556197868961)
def q11EdgeS000G032082P01LogP3 : Rat := ((1522478456700936329611294981908851314829112191519882827982640625 : Rat) / 123954793709713117177708264073183779574213596320533123022961658737685108209)
def q11EdgeS000G032082P01LogP4 : Rat := ((1751465315529342951530793008288701377646188258607212754939948706737686345798937890625 : Rat) / 618041686893507826745549216981297336054720625296904832350991363985618363563014728581416757727219521)
def q11EdgeS000G032082P01LogP5 : Rat := ((2014892715230637956296784940475865367810672564860304807583757846312873387313212932478529512725963369140625 : Rat) / 3081571235015827400737488342784981201166477648146927741918766366433982288438170294580437336034807352011207386798110487400849)
def q11EdgeS000G032082P01LogP6 : Rat := ((2317940651118464858213134666603225727553498127745160182488616810208967465855237745181426914856267211949946652065676347900390625 : Rat) / 15364790883617534561987852869261125551815528690211039212300261323678501450257328196996905259003302436152130392106147949633324290955419917324039187681)
theorem q11EdgeS000G032082P01LogH6_exact : hsum (q11EdgeS000G032082P01LogY ^ 2) 6 0 = q11EdgeS000G032082P01LogH6 := by
  have hBridge1 : q11EdgeS000G032082P01LogY = N3.frac (33917606135) (2232940861687) := rfl
  have hInt2 : (2232940861687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2232940861687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4986024891791482064485969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (33917606135 : Int) * (33917606135 : Int) * (4986024891791482064485969 : Int) = (1150404005928989638225 : Int) * 2232940861687 * 2232940861687 := rfl
  have hBridge6 : (q11EdgeS000G032082P01LogY * q11EdgeS000G032082P01LogY) = N3.frac (1150404005928989638225) (4986024891791482064485969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P01LogY ^ 2) = (q11EdgeS000G032082P01LogY * q11EdgeS000G032082P01LogY) := pow_two q11EdgeS000G032082P01LogY
  have hBridge8 : (q11EdgeS000G032082P01LogY ^ 2) = N3.frac (1150404005928989638225) (4986024891791482064485969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G032082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G032082P01LogH5_exact : hsum (q11EdgeS000G032082P01LogY ^ 2) 5 1 = q11EdgeS000G032082P01LogH5 := by
  have hBridge1 : q11EdgeS000G032082P01LogY = N3.frac (33917606135) (2232940861687) := rfl
  have hInt2 : (2232940861687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2232940861687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4986024891791482064485969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (33917606135 : Int) * (33917606135 : Int) * (4986024891791482064485969 : Int) = (1150404005928989638225 : Int) * 2232940861687 * 2232940861687 := rfl
  have hBridge6 : (q11EdgeS000G032082P01LogY * q11EdgeS000G032082P01LogY) = N3.frac (1150404005928989638225) (4986024891791482064485969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P01LogY ^ 2) = (q11EdgeS000G032082P01LogY * q11EdgeS000G032082P01LogY) := pow_two q11EdgeS000G032082P01LogY
  have hBridge8 : (q11EdgeS000G032082P01LogY ^ 2) = N3.frac (1150404005928989638225) (4986024891791482064485969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G032082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4986024891791482064485969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1150404005928989638225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4986024891791482064485969 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G032082P01LogY ^ 2) * q11EdgeS000G032082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G032082P01LogY ^ 2) * q11EdgeS000G032082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G032082P01LogY ^ 2) * q11EdgeS000G032082P01LogH6)) = q11EdgeS000G032082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G032082P01LogY ^ 2) 5 0 q11EdgeS000G032082P01LogH6 q11EdgeS000G032082P01LogH5 q11EdgeS000G032082P01LogH6_exact hBridge32
theorem q11EdgeS000G032082P01LogH4_exact : hsum (q11EdgeS000G032082P01LogY ^ 2) 4 2 = q11EdgeS000G032082P01LogH4 := by
  have hBridge1 : q11EdgeS000G032082P01LogY = N3.frac (33917606135) (2232940861687) := rfl
  have hInt2 : (2232940861687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2232940861687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4986024891791482064485969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (33917606135 : Int) * (33917606135 : Int) * (4986024891791482064485969 : Int) = (1150404005928989638225 : Int) * 2232940861687 * 2232940861687 := rfl
  have hBridge6 : (q11EdgeS000G032082P01LogY * q11EdgeS000G032082P01LogY) = N3.frac (1150404005928989638225) (4986024891791482064485969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P01LogY ^ 2) = (q11EdgeS000G032082P01LogY * q11EdgeS000G032082P01LogY) := pow_two q11EdgeS000G032082P01LogY
  have hBridge8 : (q11EdgeS000G032082P01LogY ^ 2) = N3.frac (1150404005928989638225) (4986024891791482064485969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082P01LogH4 = N3.frac (54856627445759663616089684) (493616464287356724384110931) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G032082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4986024891791482064485969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54846273809706302709345659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1150404005928989638225 : Int) * (1 : Int) * (54846273809706302709345659 : Int) = (1150404005928989638225 : Int) * 4986024891791482064485969 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G032082P01LogY ^ 2) * q11EdgeS000G032082P01LogH5) = N3.frac (1150404005928989638225) (54846273809706302709345659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54846273809706302709345659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (493616464287356724384110931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 54846273809706302709345659 + (1150404005928989638225 : Int) * 9) * (493616464287356724384110931 : Int) = (54856627445759663616089684 : Int) * 9 * 54846273809706302709345659 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G032082P01LogY ^ 2) * q11EdgeS000G032082P01LogH5)) = N3.frac (54856627445759663616089684) (493616464287356724384110931) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (493616464287356724384110931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (493616464287356724384110931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (54856627445759663616089684 : Int) * 493616464287356724384110931 = (54856627445759663616089684 : Int) * 493616464287356724384110931 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G032082P01LogY ^ 2) * q11EdgeS000G032082P01LogH5)) = q11EdgeS000G032082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G032082P01LogY ^ 2) 4 1 q11EdgeS000G032082P01LogH5 q11EdgeS000G032082P01LogH4 q11EdgeS000G032082P01LogH5_exact hBridge32
theorem q11EdgeS000G032082P01LogH3_exact : hsum (q11EdgeS000G032082P01LogY ^ 2) 3 3 = q11EdgeS000G032082P01LogH3 := by
  have hBridge1 : q11EdgeS000G032082P01LogY = N3.frac (33917606135) (2232940861687) := rfl
  have hInt2 : (2232940861687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2232940861687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4986024891791482064485969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (33917606135 : Int) * (33917606135 : Int) * (4986024891791482064485969 : Int) = (1150404005928989638225 : Int) * 2232940861687 * 2232940861687 := rfl
  have hBridge6 : (q11EdgeS000G032082P01LogY * q11EdgeS000G032082P01LogY) = N3.frac (1150404005928989638225) (4986024891791482064485969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P01LogY ^ 2) = (q11EdgeS000G032082P01LogY * q11EdgeS000G032082P01LogY) := pow_two q11EdgeS000G032082P01LogY
  have hBridge8 : (q11EdgeS000G032082P01LogY ^ 2) = N3.frac (1150404005928989638225) (4986024891791482064485969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082P01LogH3 = N3.frac (2461625728922619275124260811338641782360861791023439) (17228287845544032478156778050069828606255445123189973) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G032082P01LogH4 = N3.frac (54856627445759663616089684) (493616464287356724384110931) := rfl
  have hInt19 : (4986024891791482064485969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (493616464287356724384110931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2461183977934861782593825435724261229465063589027139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1150404005928989638225 : Int) * (54856627445759663616089684 : Int) * (2461183977934861782593825435724261229465063589027139 : Int) = (63107283965356075776482230625793270828314570900 : Int) * 4986024891791482064485969 * 493616464287356724384110931 := rfl
  have hBridge23 : ((q11EdgeS000G032082P01LogY ^ 2) * q11EdgeS000G032082P01LogH4) = N3.frac (63107283965356075776482230625793270828314570900) (2461183977934861782593825435724261229465063589027139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2461183977934861782593825435724261229465063589027139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17228287845544032478156778050069828606255445123189973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2461183977934861782593825435724261229465063589027139 + (63107283965356075776482230625793270828314570900 : Int) * 7) * (17228287845544032478156778050069828606255445123189973 : Int) = (2461625728922619275124260811338641782360861791023439 : Int) * 7 * 2461183977934861782593825435724261229465063589027139 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G032082P01LogY ^ 2) * q11EdgeS000G032082P01LogH4)) = N3.frac (2461625728922619275124260811338641782360861791023439) (17228287845544032478156778050069828606255445123189973) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17228287845544032478156778050069828606255445123189973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17228287845544032478156778050069828606255445123189973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2461625728922619275124260811338641782360861791023439 : Int) * 17228287845544032478156778050069828606255445123189973 = (2461625728922619275124260811338641782360861791023439 : Int) * 17228287845544032478156778050069828606255445123189973 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G032082P01LogY ^ 2) * q11EdgeS000G032082P01LogH4)) = q11EdgeS000G032082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G032082P01LogY ^ 2) 3 2 q11EdgeS000G032082P01LogH4 q11EdgeS000G032082P01LogH3 q11EdgeS000G032082P01LogH4_exact hBridge32
theorem q11EdgeS000G032082P01LogH2_exact : hsum (q11EdgeS000G032082P01LogY ^ 2) 2 4 = q11EdgeS000G032082P01LogH2 := by
  have hBridge1 : q11EdgeS000G032082P01LogY = N3.frac (33917606135) (2232940861687) := rfl
  have hInt2 : (2232940861687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2232940861687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4986024891791482064485969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (33917606135 : Int) * (33917606135 : Int) * (4986024891791482064485969 : Int) = (1150404005928989638225 : Int) * 2232940861687 * 2232940861687 := rfl
  have hBridge6 : (q11EdgeS000G032082P01LogY * q11EdgeS000G032082P01LogY) = N3.frac (1150404005928989638225) (4986024891791482064485969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P01LogY ^ 2) = (q11EdgeS000G032082P01LogY * q11EdgeS000G032082P01LogY) := pow_two q11EdgeS000G032082P01LogY
  have hBridge8 : (q11EdgeS000G032082P01LogY ^ 2) = N3.frac (1150404005928989638225) (4986024891791482064485969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082P01LogH2 = N3.frac (12273547337332777493696368373609083907640527681137781410313286561565900966816) (61357622886307993002965590716225970889235730178663895896366021075154128563455) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G032082P01LogH3 = N3.frac (2461625728922619275124260811338641782360861791023439) (17228287845544032478156778050069828606255445123189973) := rfl
  have hInt19 : (4986024891791482064485969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17228287845544032478156778050069828606255445123189973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12271524577261598600593118143245194177847146035732779179273204215030825712691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1150404005928989638225 : Int) * (2461625728922619275124260811338641782360861791023439 : Int) * (12271524577261598600593118143245194177847146035732779179273204215030825712691 : Int) = (404552014235778620650046072777945958676329081000446208016469307015050825 : Int) * 4986024891791482064485969 * 17228287845544032478156778050069828606255445123189973 := rfl
  have hBridge23 : ((q11EdgeS000G032082P01LogY ^ 2) * q11EdgeS000G032082P01LogH3) = N3.frac (404552014235778620650046072777945958676329081000446208016469307015050825) (12271524577261598600593118143245194177847146035732779179273204215030825712691) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12271524577261598600593118143245194177847146035732779179273204215030825712691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (61357622886307993002965590716225970889235730178663895896366021075154128563455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12271524577261598600593118143245194177847146035732779179273204215030825712691 + (404552014235778620650046072777945958676329081000446208016469307015050825 : Int) * 5) * (61357622886307993002965590716225970889235730178663895896366021075154128563455 : Int) = (12273547337332777493696368373609083907640527681137781410313286561565900966816 : Int) * 5 * 12271524577261598600593118143245194177847146035732779179273204215030825712691 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G032082P01LogY ^ 2) * q11EdgeS000G032082P01LogH3)) = N3.frac (12273547337332777493696368373609083907640527681137781410313286561565900966816) (61357622886307993002965590716225970889235730178663895896366021075154128563455) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (61357622886307993002965590716225970889235730178663895896366021075154128563455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (61357622886307993002965590716225970889235730178663895896366021075154128563455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12273547337332777493696368373609083907640527681137781410313286561565900966816 : Int) * 61357622886307993002965590716225970889235730178663895896366021075154128563455 = (12273547337332777493696368373609083907640527681137781410313286561565900966816 : Int) * 61357622886307993002965590716225970889235730178663895896366021075154128563455 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G032082P01LogY ^ 2) * q11EdgeS000G032082P01LogH3)) = q11EdgeS000G032082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G032082P01LogY ^ 2) 2 3 q11EdgeS000G032082P01LogH3 q11EdgeS000G032082P01LogH2 q11EdgeS000G032082P01LogH3_exact hBridge32
theorem q11EdgeS000G032082P01LogH1_exact : hsum (q11EdgeS000G032082P01LogY ^ 2) 1 5 = q11EdgeS000G032082P01LogH1 := by
  have hBridge1 : q11EdgeS000G032082P01LogY = N3.frac (33917606135) (2232940861687) := rfl
  have hInt2 : (2232940861687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2232940861687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4986024891791482064485969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (33917606135 : Int) * (33917606135 : Int) * (4986024891791482064485969 : Int) = (1150404005928989638225 : Int) * 2232940861687 * 2232940861687 := rfl
  have hBridge6 : (q11EdgeS000G032082P01LogY * q11EdgeS000G032082P01LogY) = N3.frac (1150404005928989638225) (4986024891791482064485969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P01LogY ^ 2) = (q11EdgeS000G032082P01LogY * q11EdgeS000G032082P01LogY) := pow_two q11EdgeS000G032082P01LogY
  have hBridge8 : (q11EdgeS000G032082P01LogY ^ 2) = N3.frac (1150404005928989638225) (4986024891791482064485969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082P01LogH1 = N3.frac (20398199575090523624912557831069063817386805864326184849545732459300182829961565714992100719712272513) (61186127002457274847809372481148436269417341904393578402748145034576217992738458129560259014994732579) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G032082P01LogH2 = N3.frac (12273547337332777493696368373609083907640527681137781410313286561565900966816) (61357622886307993002965590716225970889235730178663895896366021075154128563455) := rfl
  have hInt19 : (4986024891791482064485969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (61357622886307993002965590716225970889235730178663895896366021075154128563455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (61186127002457274847809372481148436269417341904393578402748145034576217992738458129560259014994732579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1150404005928989638225 : Int) * (12273547337332777493696368373609083907640527681137781410313286561565900966816 : Int) * (61186127002457274847809372481148436269417341904393578402748145034576217992738458129560259014994732579 : Int) = (2823907604765342309433670686251727581025229528325381963017447774776832382079671805347714714028320 : Int) * 4986024891791482064485969 * 61357622886307993002965590716225970889235730178663895896366021075154128563455 := rfl
  have hBridge23 : ((q11EdgeS000G032082P01LogY ^ 2) * q11EdgeS000G032082P01LogH2) = N3.frac (2823907604765342309433670686251727581025229528325381963017447774776832382079671805347714714028320) (61186127002457274847809372481148436269417341904393578402748145034576217992738458129560259014994732579) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (61186127002457274847809372481148436269417341904393578402748145034576217992738458129560259014994732579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (61186127002457274847809372481148436269417341904393578402748145034576217992738458129560259014994732579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 61186127002457274847809372481148436269417341904393578402748145034576217992738458129560259014994732579 + (2823907604765342309433670686251727581025229528325381963017447774776832382079671805347714714028320 : Int) * 3) * (61186127002457274847809372481148436269417341904393578402748145034576217992738458129560259014994732579 : Int) = (20398199575090523624912557831069063817386805864326184849545732459300182829961565714992100719712272513 : Int) * 3 * 61186127002457274847809372481148436269417341904393578402748145034576217992738458129560259014994732579 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G032082P01LogY ^ 2) * q11EdgeS000G032082P01LogH2)) = N3.frac (20398199575090523624912557831069063817386805864326184849545732459300182829961565714992100719712272513) (61186127002457274847809372481148436269417341904393578402748145034576217992738458129560259014994732579) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (61186127002457274847809372481148436269417341904393578402748145034576217992738458129560259014994732579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (61186127002457274847809372481148436269417341904393578402748145034576217992738458129560259014994732579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (20398199575090523624912557831069063817386805864326184849545732459300182829961565714992100719712272513 : Int) * 61186127002457274847809372481148436269417341904393578402748145034576217992738458129560259014994732579 = (20398199575090523624912557831069063817386805864326184849545732459300182829961565714992100719712272513 : Int) * 61186127002457274847809372481148436269417341904393578402748145034576217992738458129560259014994732579 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G032082P01LogY ^ 2) * q11EdgeS000G032082P01LogH2)) = q11EdgeS000G032082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G032082P01LogY ^ 2) 1 4 q11EdgeS000G032082P01LogH2 q11EdgeS000G032082P01LogH1 q11EdgeS000G032082P01LogH2_exact hBridge32
theorem q11EdgeS000G032082P01LogH0_exact : hsum (q11EdgeS000G032082P01LogY ^ 2) 0 6 = q11EdgeS000G032082P01LogH0 := by
  have hBridge1 : q11EdgeS000G032082P01LogY = N3.frac (33917606135) (2232940861687) := rfl
  have hInt2 : (2232940861687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2232940861687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4986024891791482064485969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (33917606135 : Int) * (33917606135 : Int) * (4986024891791482064485969 : Int) = (1150404005928989638225 : Int) * 2232940861687 * 2232940861687 := rfl
  have hBridge6 : (q11EdgeS000G032082P01LogY * q11EdgeS000G032082P01LogY) = N3.frac (1150404005928989638225) (4986024891791482064485969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P01LogY ^ 2) = (q11EdgeS000G032082P01LogY * q11EdgeS000G032082P01LogY) := pow_two q11EdgeS000G032082P01LogY
  have hBridge8 : (q11EdgeS000G032082P01LogY ^ 2) = N3.frac (1150404005928989638225) (4986024891791482064485969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082P01LogH0 = N3.frac (305099018437071835825670697154280728212625153776907028385879946700912857951256637099041776220281473304962476173745882734293476) (305075552266566912673011345935713138915481287166545846449957870276964246555378859163463296267445927849109531293012938252684051) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G032082P01LogH1 = N3.frac (20398199575090523624912557831069063817386805864326184849545732459300182829961565714992100719712272513) (61186127002457274847809372481148436269417341904393578402748145034576217992738458129560259014994732579) := rfl
  have hInt19 : (4986024891791482064485969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (61186127002457274847809372481148436269417341904393578402748145034576217992738458129560259014994732579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (305075552266566912673011345935713138915481287166545846449957870276964246555378859163463296267445927849109531293012938252684051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1150404005928989638225 : Int) * (20398199575090523624912557831069063817386805864326184849545732459300182829961565714992100719712272513 : Int) * (305075552266566912673011345935713138915481287166545846449957870276964246555378859163463296267445927849109531293012938252684051 : Int) = (23466170504923152659351218567589297143866610361181935922076423948611395877777935578479952835545455852944880732944481609425 : Int) * 4986024891791482064485969 * 61186127002457274847809372481148436269417341904393578402748145034576217992738458129560259014994732579 := rfl
  have hBridge23 : ((q11EdgeS000G032082P01LogY ^ 2) * q11EdgeS000G032082P01LogH1) = N3.frac (23466170504923152659351218567589297143866610361181935922076423948611395877777935578479952835545455852944880732944481609425) (305075552266566912673011345935713138915481287166545846449957870276964246555378859163463296267445927849109531293012938252684051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (305075552266566912673011345935713138915481287166545846449957870276964246555378859163463296267445927849109531293012938252684051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (305075552266566912673011345935713138915481287166545846449957870276964246555378859163463296267445927849109531293012938252684051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 305075552266566912673011345935713138915481287166545846449957870276964246555378859163463296267445927849109531293012938252684051 + (23466170504923152659351218567589297143866610361181935922076423948611395877777935578479952835545455852944880732944481609425 : Int) * 1) * (305075552266566912673011345935713138915481287166545846449957870276964246555378859163463296267445927849109531293012938252684051 : Int) = (305099018437071835825670697154280728212625153776907028385879946700912857951256637099041776220281473304962476173745882734293476 : Int) * 1 * 305075552266566912673011345935713138915481287166545846449957870276964246555378859163463296267445927849109531293012938252684051 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G032082P01LogY ^ 2) * q11EdgeS000G032082P01LogH1)) = N3.frac (305099018437071835825670697154280728212625153776907028385879946700912857951256637099041776220281473304962476173745882734293476) (305075552266566912673011345935713138915481287166545846449957870276964246555378859163463296267445927849109531293012938252684051) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (305075552266566912673011345935713138915481287166545846449957870276964246555378859163463296267445927849109531293012938252684051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (305075552266566912673011345935713138915481287166545846449957870276964246555378859163463296267445927849109531293012938252684051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (305099018437071835825670697154280728212625153776907028385879946700912857951256637099041776220281473304962476173745882734293476 : Int) * 305075552266566912673011345935713138915481287166545846449957870276964246555378859163463296267445927849109531293012938252684051 = (305099018437071835825670697154280728212625153776907028385879946700912857951256637099041776220281473304962476173745882734293476 : Int) * 305075552266566912673011345935713138915481287166545846449957870276964246555378859163463296267445927849109531293012938252684051 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G032082P01LogY ^ 2) * q11EdgeS000G032082P01LogH1)) = q11EdgeS000G032082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G032082P01LogY ^ 2) 0 5 q11EdgeS000G032082P01LogH1 q11EdgeS000G032082P01LogH0 q11EdgeS000G032082P01LogH1_exact hBridge32
theorem q11EdgeS000G032082P01LogP0_exact : (q11EdgeS000G032082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G032082P01LogP0 := by
  have hBridge1 : q11EdgeS000G032082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G032082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G032082P01LogP1_exact : (q11EdgeS000G032082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G032082P01LogP1 := by
  have hBridge1 : q11EdgeS000G032082P01LogP1 = N3.frac (1150404005928989638225) (4986024891791482064485969) := rfl
  have hBridge2 : q11EdgeS000G032082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G032082P01LogY = N3.frac (33917606135) (2232940861687) := rfl
  have hInt4 : (2232940861687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2232940861687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4986024891791482064485969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (33917606135 : Int) * (33917606135 : Int) * (4986024891791482064485969 : Int) = (1150404005928989638225 : Int) * 2232940861687 * 2232940861687 := rfl
  have hBridge8 : (q11EdgeS000G032082P01LogY * q11EdgeS000G032082P01LogY) = N3.frac (1150404005928989638225) (4986024891791482064485969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082P01LogY ^ 2) = (q11EdgeS000G032082P01LogY * q11EdgeS000G032082P01LogY) := pow_two q11EdgeS000G032082P01LogY
  have hBridge10 : (q11EdgeS000G032082P01LogY ^ 2) = N3.frac (1150404005928989638225) (4986024891791482064485969) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4986024891791482064485969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4986024891791482064485969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1150404005928989638225 : Int) * (4986024891791482064485969 : Int) = (1150404005928989638225 : Int) * 1 * 4986024891791482064485969 := rfl
  have hBridge15 : (q11EdgeS000G032082P01LogP0 * (q11EdgeS000G032082P01LogY ^ 2)) = N3.frac (1150404005928989638225) (4986024891791482064485969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4986024891791482064485969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4986024891791482064485969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1150404005928989638225 : Int) * 4986024891791482064485969 = (1150404005928989638225 : Int) * 4986024891791482064485969 := rfl
  have hBridge19 : (q11EdgeS000G032082P01LogP0 * (q11EdgeS000G032082P01LogY ^ 2)) = q11EdgeS000G032082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082P01LogY ^ 2) 0 q11EdgeS000G032082P01LogP0 q11EdgeS000G032082P01LogP1 q11EdgeS000G032082P01LogP0_exact hBridge19
theorem q11EdgeS000G032082P01LogP2_exact : (q11EdgeS000G032082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G032082P01LogP2 := by
  have hBridge1 : q11EdgeS000G032082P01LogP2 = N3.frac (1323429376857466826698103930179416381150625) (24860444221564260430240660966911729590556197868961) := rfl
  have hBridge2 : q11EdgeS000G032082P01LogP1 = N3.frac (1150404005928989638225) (4986024891791482064485969) := rfl
  have hBridge3 : q11EdgeS000G032082P01LogY = N3.frac (33917606135) (2232940861687) := rfl
  have hInt4 : (2232940861687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2232940861687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4986024891791482064485969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (33917606135 : Int) * (33917606135 : Int) * (4986024891791482064485969 : Int) = (1150404005928989638225 : Int) * 2232940861687 * 2232940861687 := rfl
  have hBridge8 : (q11EdgeS000G032082P01LogY * q11EdgeS000G032082P01LogY) = N3.frac (1150404005928989638225) (4986024891791482064485969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082P01LogY ^ 2) = (q11EdgeS000G032082P01LogY * q11EdgeS000G032082P01LogY) := pow_two q11EdgeS000G032082P01LogY
  have hBridge10 : (q11EdgeS000G032082P01LogY ^ 2) = N3.frac (1150404005928989638225) (4986024891791482064485969) := hBridge9.trans hBridge8
  have hInt11 : (4986024891791482064485969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4986024891791482064485969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (24860444221564260430240660966911729590556197868961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1150404005928989638225 : Int) * (1150404005928989638225 : Int) * (24860444221564260430240660966911729590556197868961 : Int) = (1323429376857466826698103930179416381150625 : Int) * 4986024891791482064485969 * 4986024891791482064485969 := rfl
  have hBridge15 : (q11EdgeS000G032082P01LogP1 * (q11EdgeS000G032082P01LogY ^ 2)) = N3.frac (1323429376857466826698103930179416381150625) (24860444221564260430240660966911729590556197868961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (24860444221564260430240660966911729590556197868961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (24860444221564260430240660966911729590556197868961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1323429376857466826698103930179416381150625 : Int) * 24860444221564260430240660966911729590556197868961 = (1323429376857466826698103930179416381150625 : Int) * 24860444221564260430240660966911729590556197868961 := rfl
  have hBridge19 : (q11EdgeS000G032082P01LogP1 * (q11EdgeS000G032082P01LogY ^ 2)) = q11EdgeS000G032082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082P01LogY ^ 2) 1 q11EdgeS000G032082P01LogP1 q11EdgeS000G032082P01LogP2 q11EdgeS000G032082P01LogP1_exact hBridge19
theorem q11EdgeS000G032082P01LogP3_exact : (q11EdgeS000G032082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G032082P01LogP3 := by
  have hBridge1 : q11EdgeS000G032082P01LogP3 = N3.frac (1522478456700936329611294981908851314829112191519882827982640625) (123954793709713117177708264073183779574213596320533123022961658737685108209) := rfl
  have hBridge2 : q11EdgeS000G032082P01LogP2 = N3.frac (1323429376857466826698103930179416381150625) (24860444221564260430240660966911729590556197868961) := rfl
  have hBridge3 : q11EdgeS000G032082P01LogY = N3.frac (33917606135) (2232940861687) := rfl
  have hInt4 : (2232940861687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2232940861687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4986024891791482064485969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (33917606135 : Int) * (33917606135 : Int) * (4986024891791482064485969 : Int) = (1150404005928989638225 : Int) * 2232940861687 * 2232940861687 := rfl
  have hBridge8 : (q11EdgeS000G032082P01LogY * q11EdgeS000G032082P01LogY) = N3.frac (1150404005928989638225) (4986024891791482064485969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082P01LogY ^ 2) = (q11EdgeS000G032082P01LogY * q11EdgeS000G032082P01LogY) := pow_two q11EdgeS000G032082P01LogY
  have hBridge10 : (q11EdgeS000G032082P01LogY ^ 2) = N3.frac (1150404005928989638225) (4986024891791482064485969) := hBridge9.trans hBridge8
  have hInt11 : (24860444221564260430240660966911729590556197868961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4986024891791482064485969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (123954793709713117177708264073183779574213596320533123022961658737685108209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1323429376857466826698103930179416381150625 : Int) * (1150404005928989638225 : Int) * (123954793709713117177708264073183779574213596320533123022961658737685108209 : Int) = (1522478456700936329611294981908851314829112191519882827982640625 : Int) * 24860444221564260430240660966911729590556197868961 * 4986024891791482064485969 := rfl
  have hBridge15 : (q11EdgeS000G032082P01LogP2 * (q11EdgeS000G032082P01LogY ^ 2)) = N3.frac (1522478456700936329611294981908851314829112191519882827982640625) (123954793709713117177708264073183779574213596320533123022961658737685108209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (123954793709713117177708264073183779574213596320533123022961658737685108209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (123954793709713117177708264073183779574213596320533123022961658737685108209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1522478456700936329611294981908851314829112191519882827982640625 : Int) * 123954793709713117177708264073183779574213596320533123022961658737685108209 = (1522478456700936329611294981908851314829112191519882827982640625 : Int) * 123954793709713117177708264073183779574213596320533123022961658737685108209 := rfl
  have hBridge19 : (q11EdgeS000G032082P01LogP2 * (q11EdgeS000G032082P01LogY ^ 2)) = q11EdgeS000G032082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082P01LogY ^ 2) 2 q11EdgeS000G032082P01LogP2 q11EdgeS000G032082P01LogP3 q11EdgeS000G032082P01LogP2_exact hBridge19
theorem q11EdgeS000G032082P01LogP4_exact : (q11EdgeS000G032082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G032082P01LogP4 := by
  have hBridge1 : q11EdgeS000G032082P01LogP4 = N3.frac (1751465315529342951530793008288701377646188258607212754939948706737686345798937890625) (618041686893507826745549216981297336054720625296904832350991363985618363563014728581416757727219521) := rfl
  have hBridge2 : q11EdgeS000G032082P01LogP3 = N3.frac (1522478456700936329611294981908851314829112191519882827982640625) (123954793709713117177708264073183779574213596320533123022961658737685108209) := rfl
  have hBridge3 : q11EdgeS000G032082P01LogY = N3.frac (33917606135) (2232940861687) := rfl
  have hInt4 : (2232940861687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2232940861687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4986024891791482064485969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (33917606135 : Int) * (33917606135 : Int) * (4986024891791482064485969 : Int) = (1150404005928989638225 : Int) * 2232940861687 * 2232940861687 := rfl
  have hBridge8 : (q11EdgeS000G032082P01LogY * q11EdgeS000G032082P01LogY) = N3.frac (1150404005928989638225) (4986024891791482064485969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082P01LogY ^ 2) = (q11EdgeS000G032082P01LogY * q11EdgeS000G032082P01LogY) := pow_two q11EdgeS000G032082P01LogY
  have hBridge10 : (q11EdgeS000G032082P01LogY ^ 2) = N3.frac (1150404005928989638225) (4986024891791482064485969) := hBridge9.trans hBridge8
  have hInt11 : (123954793709713117177708264073183779574213596320533123022961658737685108209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4986024891791482064485969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (618041686893507826745549216981297336054720625296904832350991363985618363563014728581416757727219521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1522478456700936329611294981908851314829112191519882827982640625 : Int) * (1150404005928989638225 : Int) * (618041686893507826745549216981297336054720625296904832350991363985618363563014728581416757727219521 : Int) = (1751465315529342951530793008288701377646188258607212754939948706737686345798937890625 : Int) * 123954793709713117177708264073183779574213596320533123022961658737685108209 * 4986024891791482064485969 := rfl
  have hBridge15 : (q11EdgeS000G032082P01LogP3 * (q11EdgeS000G032082P01LogY ^ 2)) = N3.frac (1751465315529342951530793008288701377646188258607212754939948706737686345798937890625) (618041686893507826745549216981297336054720625296904832350991363985618363563014728581416757727219521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (618041686893507826745549216981297336054720625296904832350991363985618363563014728581416757727219521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (618041686893507826745549216981297336054720625296904832350991363985618363563014728581416757727219521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1751465315529342951530793008288701377646188258607212754939948706737686345798937890625 : Int) * 618041686893507826745549216981297336054720625296904832350991363985618363563014728581416757727219521 = (1751465315529342951530793008288701377646188258607212754939948706737686345798937890625 : Int) * 618041686893507826745549216981297336054720625296904832350991363985618363563014728581416757727219521 := rfl
  have hBridge19 : (q11EdgeS000G032082P01LogP3 * (q11EdgeS000G032082P01LogY ^ 2)) = q11EdgeS000G032082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082P01LogY ^ 2) 3 q11EdgeS000G032082P01LogP3 q11EdgeS000G032082P01LogP4 q11EdgeS000G032082P01LogP3_exact hBridge19
theorem q11EdgeS000G032082P01LogP5_exact : (q11EdgeS000G032082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G032082P01LogP5 := by
  have hBridge1 : q11EdgeS000G032082P01LogP5 = N3.frac (2014892715230637956296784940475865367810672564860304807583757846312873387313212932478529512725963369140625) (3081571235015827400737488342784981201166477648146927741918766366433982288438170294580437336034807352011207386798110487400849) := rfl
  have hBridge2 : q11EdgeS000G032082P01LogP4 = N3.frac (1751465315529342951530793008288701377646188258607212754939948706737686345798937890625) (618041686893507826745549216981297336054720625296904832350991363985618363563014728581416757727219521) := rfl
  have hBridge3 : q11EdgeS000G032082P01LogY = N3.frac (33917606135) (2232940861687) := rfl
  have hInt4 : (2232940861687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2232940861687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4986024891791482064485969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (33917606135 : Int) * (33917606135 : Int) * (4986024891791482064485969 : Int) = (1150404005928989638225 : Int) * 2232940861687 * 2232940861687 := rfl
  have hBridge8 : (q11EdgeS000G032082P01LogY * q11EdgeS000G032082P01LogY) = N3.frac (1150404005928989638225) (4986024891791482064485969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082P01LogY ^ 2) = (q11EdgeS000G032082P01LogY * q11EdgeS000G032082P01LogY) := pow_two q11EdgeS000G032082P01LogY
  have hBridge10 : (q11EdgeS000G032082P01LogY ^ 2) = N3.frac (1150404005928989638225) (4986024891791482064485969) := hBridge9.trans hBridge8
  have hInt11 : (618041686893507826745549216981297336054720625296904832350991363985618363563014728581416757727219521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4986024891791482064485969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3081571235015827400737488342784981201166477648146927741918766366433982288438170294580437336034807352011207386798110487400849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1751465315529342951530793008288701377646188258607212754939948706737686345798937890625 : Int) * (1150404005928989638225 : Int) * (3081571235015827400737488342784981201166477648146927741918766366433982288438170294580437336034807352011207386798110487400849 : Int) = (2014892715230637956296784940475865367810672564860304807583757846312873387313212932478529512725963369140625 : Int) * 618041686893507826745549216981297336054720625296904832350991363985618363563014728581416757727219521 * 4986024891791482064485969 := rfl
  have hBridge15 : (q11EdgeS000G032082P01LogP4 * (q11EdgeS000G032082P01LogY ^ 2)) = N3.frac (2014892715230637956296784940475865367810672564860304807583757846312873387313212932478529512725963369140625) (3081571235015827400737488342784981201166477648146927741918766366433982288438170294580437336034807352011207386798110487400849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3081571235015827400737488342784981201166477648146927741918766366433982288438170294580437336034807352011207386798110487400849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3081571235015827400737488342784981201166477648146927741918766366433982288438170294580437336034807352011207386798110487400849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2014892715230637956296784940475865367810672564860304807583757846312873387313212932478529512725963369140625 : Int) * 3081571235015827400737488342784981201166477648146927741918766366433982288438170294580437336034807352011207386798110487400849 = (2014892715230637956296784940475865367810672564860304807583757846312873387313212932478529512725963369140625 : Int) * 3081571235015827400737488342784981201166477648146927741918766366433982288438170294580437336034807352011207386798110487400849 := rfl
  have hBridge19 : (q11EdgeS000G032082P01LogP4 * (q11EdgeS000G032082P01LogY ^ 2)) = q11EdgeS000G032082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082P01LogY ^ 2) 4 q11EdgeS000G032082P01LogP4 q11EdgeS000G032082P01LogP5 q11EdgeS000G032082P01LogP4_exact hBridge19
theorem q11EdgeS000G032082P01LogP6_exact : (q11EdgeS000G032082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G032082P01LogP6 := by
  have hBridge1 : q11EdgeS000G032082P01LogP6 = N3.frac (2317940651118464858213134666603225727553498127745160182488616810208967465855237745181426914856267211949946652065676347900390625) (15364790883617534561987852869261125551815528690211039212300261323678501450257328196996905259003302436152130392106147949633324290955419917324039187681) := rfl
  have hBridge2 : q11EdgeS000G032082P01LogP5 = N3.frac (2014892715230637956296784940475865367810672564860304807583757846312873387313212932478529512725963369140625) (3081571235015827400737488342784981201166477648146927741918766366433982288438170294580437336034807352011207386798110487400849) := rfl
  have hBridge3 : q11EdgeS000G032082P01LogY = N3.frac (33917606135) (2232940861687) := rfl
  have hInt4 : (2232940861687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2232940861687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4986024891791482064485969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (33917606135 : Int) * (33917606135 : Int) * (4986024891791482064485969 : Int) = (1150404005928989638225 : Int) * 2232940861687 * 2232940861687 := rfl
  have hBridge8 : (q11EdgeS000G032082P01LogY * q11EdgeS000G032082P01LogY) = N3.frac (1150404005928989638225) (4986024891791482064485969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082P01LogY ^ 2) = (q11EdgeS000G032082P01LogY * q11EdgeS000G032082P01LogY) := pow_two q11EdgeS000G032082P01LogY
  have hBridge10 : (q11EdgeS000G032082P01LogY ^ 2) = N3.frac (1150404005928989638225) (4986024891791482064485969) := hBridge9.trans hBridge8
  have hInt11 : (3081571235015827400737488342784981201166477648146927741918766366433982288438170294580437336034807352011207386798110487400849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4986024891791482064485969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15364790883617534561987852869261125551815528690211039212300261323678501450257328196996905259003302436152130392106147949633324290955419917324039187681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2014892715230637956296784940475865367810672564860304807583757846312873387313212932478529512725963369140625 : Int) * (1150404005928989638225 : Int) * (15364790883617534561987852869261125551815528690211039212300261323678501450257328196996905259003302436152130392106147949633324290955419917324039187681 : Int) = (2317940651118464858213134666603225727553498127745160182488616810208967465855237745181426914856267211949946652065676347900390625 : Int) * 3081571235015827400737488342784981201166477648146927741918766366433982288438170294580437336034807352011207386798110487400849 * 4986024891791482064485969 := rfl
  have hBridge15 : (q11EdgeS000G032082P01LogP5 * (q11EdgeS000G032082P01LogY ^ 2)) = N3.frac (2317940651118464858213134666603225727553498127745160182488616810208967465855237745181426914856267211949946652065676347900390625) (15364790883617534561987852869261125551815528690211039212300261323678501450257328196996905259003302436152130392106147949633324290955419917324039187681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15364790883617534561987852869261125551815528690211039212300261323678501450257328196996905259003302436152130392106147949633324290955419917324039187681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15364790883617534561987852869261125551815528690211039212300261323678501450257328196996905259003302436152130392106147949633324290955419917324039187681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2317940651118464858213134666603225727553498127745160182488616810208967465855237745181426914856267211949946652065676347900390625 : Int) * 15364790883617534561987852869261125551815528690211039212300261323678501450257328196996905259003302436152130392106147949633324290955419917324039187681 = (2317940651118464858213134666603225727553498127745160182488616810208967465855237745181426914856267211949946652065676347900390625 : Int) * 15364790883617534561987852869261125551815528690211039212300261323678501450257328196996905259003302436152130392106147949633324290955419917324039187681 := rfl
  have hBridge19 : (q11EdgeS000G032082P01LogP5 * (q11EdgeS000G032082P01LogY ^ 2)) = q11EdgeS000G032082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082P01LogY ^ 2) 5 q11EdgeS000G032082P01LogP5 q11EdgeS000G032082P01LogP6 q11EdgeS000G032082P01LogP5_exact hBridge19
def q11EdgeS000G032082P01LogPositive : QI := ⟨((194706468523 : Rat) / 137438953472), ((778825874093 : Rat) / 549755813888)⟩
theorem q11EdgeS000G032082P01LogPositive_exact : logPos q11EdgeS000G032082P01LogArgument q11EdgeS000G032082P01LogK = q11EdgeS000G032082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G032082P01LogArgument q11EdgeS000G032082P01LogK q11EdgeS000G032082P01LogDown q11EdgeS000G032082P01LogUp q11EdgeS000G032082P01LogY q11EdgeS000G032082P01LogH0 q11EdgeS000G032082P01LogP6 q11EdgeS000G032082P01LogPositive
    q11EdgeS000G032082P01LogDown_exact q11EdgeS000G032082P01LogUp_exact q11EdgeS000G032082P01LogY_exact q11EdgeS000G032082P01LogH0_exact q11EdgeS000G032082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G032082P01LogDown = N3.frac (1133429233911) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G032082P01LogUp = N3.frac (141678654239) (137438953472) := rfl
  have hBridge6 : q11EdgeS000G032082P01LogY = N3.frac (33917606135) (2232940861687) := rfl
  have hBridge7 : q11EdgeS000G032082P01LogH0 = N3.frac (305099018437071835825670697154280728212625153776907028385879946700912857951256637099041776220281473304962476173745882734293476) (305075552266566912673011345935713138915481287166545846449957870276964246555378859163463296267445927849109531293012938252684051) := rfl
  have hBridge8 : q11EdgeS000G032082P01LogP6 = N3.frac (2317940651118464858213134666603225727553498127745160182488616810208967465855237745181426914856267211949946652065676347900390625) (15364790883617534561987852869261125551815528690211039212300261323678501450257328196996905259003302436152130392106147949633324290955419917324039187681) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1133429233911 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1133429233910 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G032082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2232940861687 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2232940861686 rfl
  have hInt15 : (0 : Int) * 2232940861687 ≤ (33917606135 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33917606135 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G032082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2232940861687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (305075552266566912673011345935713138915481287166545846449957870276964246555378859163463296267445927849109531293012938252684051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (681215666557745327905317235262818941716782318029990777051359716781091910049858391345206748754628080938069867321065001624388048980501854037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (33917606135 : Int) * (305099018437071835825670697154280728212625153776907028385879946700912857951256637099041776220281473304962476173745882734293476 : Int) * (681215666557745327905317235262818941716782318029990777051359716781091910049858391345206748754628080938069867321065001624388048980501854037 : Int) = (10348228339523705810236481228289759068736802500198940247305540827596354960947925645429927951750316010395234007815434678159662976468075260 : Int) * 2232940861687 * 305075552266566912673011345935713138915481287166545846449957870276964246555378859163463296267445927849109531293012938252684051 := rfl
  have hBridge21 : (q11EdgeS000G032082P01LogY * q11EdgeS000G032082P01LogH0) = N3.frac (10348228339523705810236481228289759068736802500198940247305540827596354960947925645429927951750316010395234007815434678159662976468075260) (681215666557745327905317235262818941716782318029990777051359716781091910049858391345206748754628080938069867321065001624388048980501854037) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (681215666557745327905317235262818941716782318029990777051359716781091910049858391345206748754628080938069867321065001624388048980501854037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (681215666557745327905317235262818941716782318029990777051359716781091910049858391345206748754628080938069867321065001624388048980501854037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (10348228339523705810236481228289759068736802500198940247305540827596354960947925645429927951750316010395234007815434678159662976468075260 : Int) * (681215666557745327905317235262818941716782318029990777051359716781091910049858391345206748754628080938069867321065001624388048980501854037 : Int) = (20696456679047411620472962456579518137473605000397880494611081655192709921895851290859855903500632020790468015630869356319325952936150520 : Int) * 1 * 681215666557745327905317235262818941716782318029990777051359716781091910049858391345206748754628080938069867321065001624388048980501854037 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G032082P01LogY * q11EdgeS000G032082P01LogH0)) = N3.frac (20696456679047411620472962456579518137473605000397880494611081655192709921895851290859855903500632020790468015630869356319325952936150520) (681215666557745327905317235262818941716782318029990777051359716781091910049858391345206748754628080938069867321065001624388048980501854037) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2232940861687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (15364790883617534561987852869261125551815528690211039212300261323678501450257328196996905259003302436152130392106147949633324290955419917324039187681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (34308669395305499756587660301514913044682460000787308380593491249469952244894477592088631714711136056560204338370283185424543417936303650692462362939767655277847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (33917606135 : Int) * (2317940651118464858213134666603225727553498127745160182488616810208967465855237745181426914856267211949946652065676347900390625 : Int) * (34308669395305499756587660301514913044682460000787308380593491249469952244894477592088631714711136056560204338370283185424543417936303650692462362939767655277847 : Int) = (78618998048941538286711721505562748547658366638320258722133629089607805551907014767849132215383051431232855879025494520470683431396484375 : Int) * 2232940861687 * 15364790883617534561987852869261125551815528690211039212300261323678501450257328196996905259003302436152130392106147949633324290955419917324039187681 := rfl
  have hBridge31 : (q11EdgeS000G032082P01LogY * q11EdgeS000G032082P01LogP6) = N3.frac (78618998048941538286711721505562748547658366638320258722133629089607805551907014767849132215383051431232855879025494520470683431396484375) (34308669395305499756587660301514913044682460000787308380593491249469952244894477592088631714711136056560204338370283185424543417936303650692462362939767655277847) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2232940861687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2232940861687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (4986024891791482064485969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (33917606135 : Int) * (33917606135 : Int) * (4986024891791482064485969 : Int) = (1150404005928989638225 : Int) * 2232940861687 * 2232940861687 := rfl
  have hBridge36 : (q11EdgeS000G032082P01LogY * q11EdgeS000G032082P01LogY) = N3.frac (1150404005928989638225) (4986024891791482064485969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G032082P01LogY ^ 2) = (q11EdgeS000G032082P01LogY * q11EdgeS000G032082P01LogY) := pow_two q11EdgeS000G032082P01LogY
  have hBridge38 : (q11EdgeS000G032082P01LogY ^ 2) = N3.frac (1150404005928989638225) (4986024891791482064485969) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (4986024891791482064485969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4986024891791482064485969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 4986024891791482064485969 - (1150404005928989638225 : Int) * 1) * (4986024891791482064485969 : Int) = (4984874487785553074847744 : Int) * 1 * 4986024891791482064485969 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G032082P01LogY ^ 2)) = N3.frac (4984874487785553074847744) (4986024891791482064485969) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (34308669395305499756587660301514913044682460000787308380593491249469952244894477592088631714711136056560204338370283185424543417936303650692462362939767655277847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (4986024891791482064485969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (34300753504076109685025832046247394673030121502445550440532171003656278879872949694329802670569634874790406256122393737511347484168606127553538118337285085724672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4984874487785553074847744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (78618998048941538286711721505562748547658366638320258722133629089607805551907014767849132215383051431232855879025494520470683431396484375 : Int) * 4986024891791482064485969 * (34300753504076109685025832046247394673030121502445550440532171003656278879872949694329802670569634874790406256122393737511347484168606127553538118337285085724672 : Int) = (78618998048941538286711721505562748547658366638320258722133629089607805551907014767849132215383051431232855879025494520470683431396484375 : Int) * 34308669395305499756587660301514913044682460000787308380593491249469952244894477592088631714711136056560204338370283185424543417936303650692462362939767655277847 * (4984874487785553074847744 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G032082P01LogY * q11EdgeS000G032082P01LogP6) / ((1 : Rat) - (q11EdgeS000G032082P01LogY ^ 2))) = N3.frac (78618998048941538286711721505562748547658366638320258722133629089607805551907014767849132215383051431232855879025494520470683431396484375) (34300753504076109685025832046247394673030121502445550440532171003656278879872949694329802670569634874790406256122393737511347484168606127553538118337285085724672) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (34300753504076109685025832046247394673030121502445550440532171003656278879872949694329802670569634874790406256122393737511347484168606127553538118337285085724672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (17150376752038054842512916023123697336515060751222775220266085501828139439936474847164901335284817437395203128061196868755673742084303063776769059168642542862336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (78618998048941538286711721505562748547658366638320258722133629089607805551907014767849132215383051431232855879025494520470683431396484375 : Int) * (17150376752038054842512916023123697336515060751222775220266085501828139439936474847164901335284817437395203128061196868755673742084303063776769059168642542862336 : Int) = (78618998048941538286711721505562748547658366638320258722133629089607805551907014767849132215383051431232855879025494520470683431396484375 : Int) * 1 * 34300753504076109685025832046247394673030121502445550440532171003656278879872949694329802670569634874790406256122393737511347484168606127553538118337285085724672 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G032082P01LogY * q11EdgeS000G032082P01LogP6) / ((1 : Rat) - (q11EdgeS000G032082P01LogY ^ 2)))) = N3.frac (78618998048941538286711721505562748547658366638320258722133629089607805551907014767849132215383051431232855879025494520470683431396484375) (17150376752038054842512916023123697336515060751222775220266085501828139439936474847164901335284817437395203128061196868755673742084303063776769059168642542862336) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS000G032082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G032082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G032082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G032082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((141678654239 : Int) * 1099511627776 - (1133429233911 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS000G032082P01LogUp - q11EdgeS000G032082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1133429233911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1133429233911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1133429233911 : Int) = (1 : Int) * 1099511627776 * (1133429233911 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G032082P01LogUp - q11EdgeS000G032082P01LogDown) / q11EdgeS000G032082P01LogDown) = N3.frac (1) (1133429233911) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (681215666557745327905317235262818941716782318029990777051359716781091910049858391345206748754628080938069867321065001624388048980501854037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (17150376752038054842512916023123697336515060751222775220266085501828139439936474847164901335284817437395203128061196868755673742084303063776769059168642542862336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (565962432817255809802926228763082012104997004790351582268780821560328601517903669956441744064398975434041703226019496668937233488782001104633378952565203914457088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((20696456679047411620472962456579518137473605000397880494611081655192709921895851290859855903500632020790468015630869356319325952936150520 : Int) * 17150376752038054842512916023123697336515060751222775220266085501828139439936474847164901335284817437395203128061196868755673742084303063776769059168642542862336 - (78618998048941538286711721505562748547658366638320258722133629089607805551907014767849132215383051431232855879025494520470683431396484375 : Int) * 681215666557745327905317235262818941716782318029990777051359716781091910049858391345206748754628080938069867321065001624388048980501854037) * (565962432817255809802926228763082012104997004790351582268780821560328601517903669956441744064398975434041703226019496668937233488782001104633378952565203914457088 : Int) = (17194873147823725805491042237104436789017337727443768321351339269488859962924771243438140701627810237466714997276869311862240008659392659794212178673197660420105 : Int) * 681215666557745327905317235262818941716782318029990777051359716781091910049858391345206748754628080938069867321065001624388048980501854037 * 17150376752038054842512916023123697336515060751222775220266085501828139439936474847164901335284817437395203128061196868755673742084303063776769059168642542862336 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G032082P01LogY * q11EdgeS000G032082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G032082P01LogY * q11EdgeS000G032082P01LogP6) / ((1 : Rat) - (q11EdgeS000G032082P01LogY ^ 2))))) = N3.frac (17194873147823725805491042237104436789017337727443768321351339269488859962924771243438140701627810237466714997276869311862240008659392659794212178673197660420105) (565962432817255809802926228763082012104997004790351582268780821560328601517903669956441744064398975434041703226019496668937233488782001104633378952565203914457088) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G032082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (565962432817255809802926228763082012104997004790351582268780821560328601517903669956441744064398975434041703226019496668937233488782001104633378952565203914457088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (269871918114307312871420969373265272190569403071571150907888804226078320273353419283123847992133605687161304104814289411991707558051109840695085026056863744000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((17194873147823725805491042237104436789017337727443768321351339269488859962924771243438140701627810237466714997276869311862240008659392659794212178673197660420105 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 565962432817255809802926228763082012104997004790351582268780821560328601517903669956441744064398975434041703226019496668937233488782001104633378952565203914457088) * (269871918114307312871420969373265272190569403071571150907888804226078320273353419283123847992133605687161304104814289411991707558051109840695085026056863744000000000000000000000 : Int) = (382321072753944580429569789667756874228078927132873594244013544165685089096922585938277105734151280048564574781134619507598429814952051209219579363987824306088717222175801982621 : Int) * 565962432817255809802926228763082012104997004790351582268780821560328601517903669956441744064398975434041703226019496668937233488782001104633378952565203914457088 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G032082P01LogY * q11EdgeS000G032082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G032082P01LogY * q11EdgeS000G032082P01LogP6) / ((1 : Rat) - (q11EdgeS000G032082P01LogY ^ 2))))) + ((q11EdgeS000G032082P01LogK : Rat) * L2.lo)) = N3.frac (382321072753944580429569789667756874228078927132873594244013544165685089096922585938277105734151280048564574781134619507598429814952051209219579363987824306088717222175801982621) (269871918114307312871420969373265272190569403071571150907888804226078320273353419283123847992133605687161304104814289411991707558051109840695085026056863744000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (681215666557745327905317235262818941716782318029990777051359716781091910049858391345206748754628080938069867321065001624388048980501854037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (17150376752038054842512916023123697336515060751222775220266085501828139439936474847164901335284817437395203128061196868755673742084303063776769059168642542862336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (565962432817255809802926228763082012104997004790351582268780821560328601517903669956441744064398975434041703226019496668937233488782001104633378952565203914457088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((20696456679047411620472962456579518137473605000397880494611081655192709921895851290859855903500632020790468015630869356319325952936150520 : Int) * 17150376752038054842512916023123697336515060751222775220266085501828139439936474847164901335284817437395203128061196868755673742084303063776769059168642542862336 + (78618998048941538286711721505562748547658366638320258722133629089607805551907014767849132215383051431232855879025494520470683431396484375 : Int) * 681215666557745327905317235262818941716782318029990777051359716781091910049858391345206748754628080938069867321065001624388048980501854037) * (565962432817255809802926228763082012104997004790351582268780821560328601517903669956441744064398975434041703226019496668937233488782001104633378952565203914457088 : Int) = (17194873147823725805496231090975666930544260701063135462755484721686989100000432062958054816794236100441393040003084593256701377147408342432563243779669828388855 : Int) * 681215666557745327905317235262818941716782318029990777051359716781091910049858391345206748754628080938069867321065001624388048980501854037 * 17150376752038054842512916023123697336515060751222775220266085501828139439936474847164901335284817437395203128061196868755673742084303063776769059168642542862336 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G032082P01LogY * q11EdgeS000G032082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G032082P01LogY * q11EdgeS000G032082P01LogP6) / ((1 : Rat) - (q11EdgeS000G032082P01LogY ^ 2))))) = N3.frac (17194873147823725805496231090975666930544260701063135462755484721686989100000432062958054816794236100441393040003084593256701377147408342432563243779669828388855) (565962432817255809802926228763082012104997004790351582268780821560328601517903669956441744064398975434041703226019496668937233488782001104633378952565203914457088) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (565962432817255809802926228763082012104997004790351582268780821560328601517903669956441744064398975434041703226019496668937233488782001104633378952565203914457088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1133429233911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (565962432817255809802926228763082012104997004790351582268780821560328601517903669956441744064398975434041703226019496668937233488782001104633378952565203914457088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((17194873147823725805496231090975666930544260701063135462755484721686989100000432062958054816794236100441393040003084593256701377147408342432563243779669828388855 : Int) * 1133429233911 + (1 : Int) * 565962432817255809802926228763082012104997004790351582268780821560328601517903669956441744064398975434041703226019496668937233488782001104633378952565203914457088) * (565962432817255809802926228763082012104997004790351582268780821560328601517903669956441744064398975434041703226019496668937233488782001104633378952565203914457088 : Int) = (17194873148323062169765177365766089750377254035581392128404957836928327518501827202343111332251743502213700894726882111167235062714031667682184850991408379676663 : Int) * 565962432817255809802926228763082012104997004790351582268780821560328601517903669956441744064398975434041703226019496668937233488782001104633378952565203914457088 * 1133429233911 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G032082P01LogY * q11EdgeS000G032082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G032082P01LogY * q11EdgeS000G032082P01LogP6) / ((1 : Rat) - (q11EdgeS000G032082P01LogY ^ 2))))) + ((q11EdgeS000G032082P01LogUp - q11EdgeS000G032082P01LogDown) / q11EdgeS000G032082P01LogDown)) = N3.frac (17194873148323062169765177365766089750377254035581392128404957836928327518501827202343111332251743502213700894726882111167235062714031667682184850991408379676663) (565962432817255809802926228763082012104997004790351582268780821560328601517903669956441744064398975434041703226019496668937233488782001104633378952565203914457088) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G032082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (565962432817255809802926228763082012104997004790351582268780821560328601517903669956441744064398975434041703226019496668937233488782001104633378952565203914457088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (269871918114307312871420969373265272190569403071571150907888804226078320273353419283123847992133605687161304104814289411991707558051109840695085026056863744000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((17194873148323062169765177365766089750377254035581392128404957836928327518501827202343111332251743502213700894726882111167235062714031667682184850991408379676663 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 565962432817255809802926228763082012104997004790351582268780821560328601517903669956441744064398975434041703226019496668937233488782001104633378952565203914457088) * (269871918114307312871420969373265272190569403071571150907888804226078320273353419283123847992133605687161304104814289411991707558051109840695085026056863744000000000000000000000 : Int) = (382321072754182682563037492530637659493508313636886554597513725638949864716484075807407062853930743151219923265926761779676504489799977349635651799031051845850176934159068053859 : Int) * 565962432817255809802926228763082012104997004790351582268780821560328601517903669956441744064398975434041703226019496668937233488782001104633378952565203914457088 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G032082P01LogY * q11EdgeS000G032082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G032082P01LogY * q11EdgeS000G032082P01LogP6) / ((1 : Rat) - (q11EdgeS000G032082P01LogY ^ 2))))) + ((q11EdgeS000G032082P01LogUp - q11EdgeS000G032082P01LogDown) / q11EdgeS000G032082P01LogDown)) + ((q11EdgeS000G032082P01LogK : Rat) * L2.hi)) = N3.frac (382321072754182682563037492530637659493508313636886554597513725638949864716484075807407062853930743151219923265926761779676504489799977349635651799031051845850176934159068053859) (269871918114307312871420969373265272190569403071571150907888804226078320273353419283123847992133605687161304104814289411991707558051109840695085026056863744000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (269871918114307312871420969373265272190569403071571150907888804226078320273353419283123847992133605687161304104814289411991707558051109840695085026056863744000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1557651748184 : Int) * 269871918114307312871420969373265272190569403071571150907888804226078320273353419283123847992133605687161304104814289411991707558051109840695085026056863744000000000000000000000 ≤ (382321072753944580429569789667756874228078927132873594244013544165685089096922585938277105734151280048564574781134619507598429814952051209219579363987824306088717222175801982621 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 236046116625315004526732945111734764455395764469201429571057418877739998822510917182748261329138006593371357733348475270023381059023908574276494398415699926281082349863772880896 rfl
  have hInt114 : (382321072753944580429569789667756874228078927132873594244013544165685089096922585938277105734151280048564574781134619507598429814952051209219579363987824306088717222175801982621 : Int) * 1099511627776 < ((1557651748184 : Int)+1) * 269871918114307312871420969373265272190569403071571150907888804226078320273353419283123847992133605687161304104814289411991707558051109840695085026056863744000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33825801488992308344688024261530507735173638602369721336831385348338321450842502100375586662995599093789946371465814141968326499027201266418590627641163817718917650136227119103 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G032082P01LogY * q11EdgeS000G032082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G032082P01LogY * q11EdgeS000G032082P01LogP6) / ((1 : Rat) - (q11EdgeS000G032082P01LogY ^ 2))))) + ((q11EdgeS000G032082P01LogK : Rat) * L2.lo))) = N3.frac (1557651748184) 1099511627776 := root129_rdn_cert (1557651748184 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (269871918114307312871420969373265272190569403071571150907888804226078320273353419283123847992133605687161304104814289411991707558051109840695085026056863744000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1557651748186 : Int)-1) * 269871918114307312871420969373265272190569403071571150907888804226078320273353419283123847992133605687161304104814289411991707558051109840695085026056863744000000000000000000000 < (382321072754182682563037492530637659493508313636886554597513725638949864716484075807407062853930743151219923265926761779676504489799977349635651799031051845850176934159068053859 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 227970262857020073944859511563850466877162355875167189443919881159114311879969863553422495472918001332553584215277145760156869407669743700684546540233166854846093609669528387583 rfl
  have hInt118 : (382321072754182682563037492530637659493508313636886554597513725638949864716484075807407062853930743151219923265926761779676504489799977349635651799031051845850176934159068053859 : Int) * 1099511627776 ≤ (1557651748186 : Int) * 269871918114307312871420969373265272190569403071571150907888804226078320273353419283123847992133605687161304104814289411991707558051109840695085026056863744000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41901655257287238926561457809414805313407047196403961463968923066964008393383555729701352519215604354607719889537143651834838150381366140010538485823696889153906390330471612416 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G032082P01LogY * q11EdgeS000G032082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G032082P01LogY * q11EdgeS000G032082P01LogP6) / ((1 : Rat) - (q11EdgeS000G032082P01LogY ^ 2))))) + ((q11EdgeS000G032082P01LogUp - q11EdgeS000G032082P01LogDown) / q11EdgeS000G032082P01LogDown)) + ((q11EdgeS000G032082P01LogK : Rat) * L2.hi))) = N3.frac (1557651748186) 1099511627776 := root129_rup_cert (1557651748186 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G032082P01LogPositive.lo = N3.frac (194706468523) (137438953472) := rfl
  have hBridge121 : q11EdgeS000G032082P01LogPositive.hi = N3.frac (778825874093) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1557651748184 : Int) * 137438953472 = (194706468523 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G032082P01LogY * q11EdgeS000G032082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G032082P01LogY * q11EdgeS000G032082P01LogP6) / ((1 : Rat) - (q11EdgeS000G032082P01LogY ^ 2))))) + ((q11EdgeS000G032082P01LogK : Rat) * L2.lo))) = q11EdgeS000G032082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1557651748186 : Int) * 549755813888 = (778825874093 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G032082P01LogY * q11EdgeS000G032082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G032082P01LogY * q11EdgeS000G032082P01LogP6) / ((1 : Rat) - (q11EdgeS000G032082P01LogY ^ 2))))) + ((q11EdgeS000G032082P01LogUp - q11EdgeS000G032082P01LogDown) / q11EdgeS000G032082P01LogDown)) + ((q11EdgeS000G032082P01LogK : Rat) * L2.hi))) = q11EdgeS000G032082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G032082P01LogValue : QI := ⟨((194706468523 : Rat) / 137438953472), ((778825874093 : Rat) / 549755813888)⟩
theorem q11EdgeS000G032082P01LogValue_exact : logI q11EdgeS000G032082P01LogArgument = q11EdgeS000G032082P01LogValue := by
  refine q11LogI082_exact q11EdgeS000G032082P01LogArgument q11EdgeS000G032082P01LogK q11EdgeS000G032082P01LogPositive q11EdgeS000G032082P01LogValue q11EdgeS000G032082P01LogK_exact q11EdgeS000G032082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G032082P01LogArgument = N3.frac (1501946647797901844827190641582681) (364250310946457399460342025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (364250310946457399460342025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 364250310946457399460342024999999 rfl
  have hInt7 : (0 : Int) * 364250310946457399460342025000000 < (1501946647797901844827190641582681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1501946647797901844827190641582680 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G032082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G032082P01LogPositive.lo = N3.frac (194706468523) (137438953472) := rfl
  have hBridge10 : q11EdgeS000G032082P01LogPositive.hi = N3.frac (778825874093) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G032082P01LogValue.lo = N3.frac (194706468523) (137438953472) := rfl
  have hBridge12 : q11EdgeS000G032082P01LogValue.hi = N3.frac (778825874093) (549755813888) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (194706468523 : Int) * 137438953472 = (194706468523 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS000G032082P01LogPositive.lo = q11EdgeS000G032082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (778825874093 : Int) * 549755813888 = (778825874093 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G032082P01LogPositive.hi = q11EdgeS000G032082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G032082P01AtanMagnitude : Rat := ((38739653092060709 : Rat) / 1089002343750000)
def q11EdgeS000G032082P01AtanReduced : Rat := ((1089002343750000 : Rat) / 38739653092060709)
def q11EdgeS000G032082P01AtanRatio : Rat := ((1089002343750000 : Rat) / 38739653092060709)
def q11EdgeS000G032082P01AtanDown : Rat := ((30908143053 : Rat) / 1099511627776)
def q11EdgeS000G032082P01AtanUp : Rat := ((15454071527 : Rat) / 549755813888)
def q11EdgeS000G032082P01AtanIndex : Nat := 0
theorem q11EdgeS000G032082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G032082P01AtanArgument = q11EdgeS000G032082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS000G032082P01AtanArgument = N3.frac (38739653092060709) (1089002343750000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1089002343750000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1089002343749999 rfl
  have hInt5 : (0 : Int) * 1089002343750000 ≤ (38739653092060709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38739653092060709 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G032082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G032082P01AtanMagnitude = N3.frac (38739653092060709) (1089002343750000) := rfl
  have hInt8 : (1089002343750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1089002343750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (38739653092060709 : Int) * 1089002343750000 = (38739653092060709 : Int) * 1089002343750000 := rfl
  have hBridge11 : q11EdgeS000G032082P01AtanArgument = q11EdgeS000G032082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G032082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS000G032082P01AtanMagnitude = q11EdgeS000G032082P01AtanReduced := by
  have hBridge1 : q11EdgeS000G032082P01AtanMagnitude = N3.frac (38739653092060709) (1089002343750000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1089002343750000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1089002343749999 rfl
  have hInt5 : (1 : Int) * 1089002343750000 < (38739653092060709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37650650748310708 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G032082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1089002343750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (38739653092060709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (38739653092060709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1089002343750000 * (38739653092060709 : Int) = (1089002343750000 : Int) * 1 * (38739653092060709 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G032082P01AtanMagnitude) = N3.frac (1089002343750000) (38739653092060709) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G032082P01AtanReduced = N3.frac (1089002343750000) (38739653092060709) := rfl
  have hInt14 : (38739653092060709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (38739653092060709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1089002343750000 : Int) * 38739653092060709 = (1089002343750000 : Int) * 38739653092060709 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G032082P01AtanMagnitude) = q11EdgeS000G032082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G032082P01AtanIndex_exact : atIdx q11EdgeS000G032082P01AtanReduced = q11EdgeS000G032082P01AtanIndex := by
  have hBridge1 : q11EdgeS000G032082P01AtanReduced = N3.frac (1089002343750000) (38739653092060709) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (38739653092060709 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38739653092060708 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1089002343750000 : Int) * 8 < (1 : Int) * 38739653092060709 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30027634342060708 rfl
  have hBridge13 : q11EdgeS000G032082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G032082P01AtanIndex]
theorem q11EdgeS000G032082P01AtanRatio_exact : (q11EdgeS000G032082P01AtanReduced - (q11EdgeS000G032082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS000G032082P01AtanReduced * ((q11EdgeS000G032082P01AtanIndex : Rat) / 4)) = q11EdgeS000G032082P01AtanRatio := by
  have hBridge1 : q11EdgeS000G032082P01AtanReduced = N3.frac (1089002343750000) (38739653092060709) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G032082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G032082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G032082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G032082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (38739653092060709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (38739653092060709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1089002343750000 : Int) * 1 - (0 : Int) * 38739653092060709) * (38739653092060709 : Int) = (1089002343750000 : Int) * 38739653092060709 * 1 := rfl
  have hBridge16 : (q11EdgeS000G032082P01AtanReduced - ((q11EdgeS000G032082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (1089002343750000) (38739653092060709) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (38739653092060709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1089002343750000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 38739653092060709 * 1 := rfl
  have hBridge22 : (q11EdgeS000G032082P01AtanReduced * ((q11EdgeS000G032082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G032082P01AtanReduced * ((q11EdgeS000G032082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (38739653092060709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (38739653092060709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1089002343750000 : Int) * 1 * (38739653092060709 : Int) = (1089002343750000 : Int) * 38739653092060709 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G032082P01AtanReduced - ((q11EdgeS000G032082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G032082P01AtanReduced * ((q11EdgeS000G032082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1089002343750000) (38739653092060709) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G032082P01AtanRatio = N3.frac (1089002343750000) (38739653092060709) := rfl
  have hInt35 : (38739653092060709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (38739653092060709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1089002343750000 : Int) * 38739653092060709 = (1089002343750000 : Int) * 38739653092060709 := rfl
  have hBridge38 : ((q11EdgeS000G032082P01AtanReduced - ((q11EdgeS000G032082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G032082P01AtanReduced * ((q11EdgeS000G032082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G032082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G032082P01AtanDown_exact : rdn q11EdgeS000G032082P01AtanRatio = q11EdgeS000G032082P01AtanDown := by
  have hBridge1 : q11EdgeS000G032082P01AtanRatio = N3.frac (1089002343750000) (38739653092060709) := rfl
  have hInt2 : 0 < (38739653092060709 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (30908143053 : Int) * 38739653092060709 ≤ (1089002343750000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35435427667395423 rfl
  have hInt4 : (1089002343750000 : Int) * 1099511627776 < ((30908143053 : Int)+1) * 38739653092060709 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3304225424665285 rfl
  have hBridge5 : (rdn q11EdgeS000G032082P01AtanRatio) = N3.frac (30908143053) 1099511627776 := root129_rdn_cert (30908143053 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G032082P01AtanDown = N3.frac (30908143053) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (30908143053 : Int) * 1099511627776 = (30908143053 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G032082P01AtanRatio) = q11EdgeS000G032082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G032082P01AtanUp_exact : rup q11EdgeS000G032082P01AtanRatio = q11EdgeS000G032082P01AtanUp := by
  have hBridge1 : q11EdgeS000G032082P01AtanRatio = N3.frac (1089002343750000) (38739653092060709) := rfl
  have hInt2 : 0 < (38739653092060709 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((30908143054 : Int)-1) * 38739653092060709 < (1089002343750000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35435427667395422 rfl
  have hInt4 : (1089002343750000 : Int) * 1099511627776 ≤ (30908143054 : Int) * 38739653092060709 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3304225424665286 rfl
  have hBridge5 : (rup q11EdgeS000G032082P01AtanRatio) = N3.frac (30908143054) 1099511627776 := root129_rup_cert (30908143054 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G032082P01AtanUp = N3.frac (15454071527) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (30908143054 : Int) * 549755813888 = (15454071527 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G032082P01AtanRatio) = q11EdgeS000G032082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G032082P01AtanH0 : Rat := ((993904458258984210394007563426988687449489545804867708105715550127646376077904608997915945846807108094843481209125143937797 : Rat) / (385 * 2 ^ 400))
def q11EdgeS000G032082P01AtanH1 : Rat := ((821965325601139087118694927048627042642105884133025498395079923010683872098866093889897185986442121 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS000G032082P01AtanH2 : Rat := ((135970480595964554385594917885743888442757513450188544742280557755164891957 : Rat) / (385 * 2 ^ 240))
def q11EdgeS000G032082P01AtanH3 : Rat := ((16066643562888654210828962453865424257666488476151 : Rat) / (77 * 2 ^ 160))
def q11EdgeS000G032082P01AtanH4 : Rat := ((13289586195998058512320655 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G032082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G032082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G032082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G032082P01AtanP1 : Rat := ((955313306984712160809 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G032082P01AtanP2 : Rat := ((912623514502066896571356888753129875534481 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G032082P01AtanP3 : Rat := ((871841387670979943767177055720076274625415510603558009296355129 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G032082P01AtanP4 : Rat := ((832881679222104307076123719756770506632772504887050861739573411132838842725419939361 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G032082P01AtanP5 : Rat := ((795662951304648691914757674842773405508157079083428795260432152966070318311735645867791616626104060703049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G032082P01AtanP6 : Rat := ((760107405256059939096529383604939249854920168662790752235473637204306144861215640058192896903830330875080684320182684484606641 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G032082P01AtanH6_exact : hsum (-q11EdgeS000G032082P01AtanDown ^ 2) 6 0 = q11EdgeS000G032082P01AtanH6 := by
  have hBridge1 : q11EdgeS000G032082P01AtanDown = N3.frac (30908143053) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30908143053 : Int) * (30908143053 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (955313306984712160809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G032082P01AtanDown * q11EdgeS000G032082P01AtanDown) = N3.frac (955313306984712160809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P01AtanDown ^ 2) = (q11EdgeS000G032082P01AtanDown * q11EdgeS000G032082P01AtanDown) := pow_two q11EdgeS000G032082P01AtanDown
  have hBridge8 : (q11EdgeS000G032082P01AtanDown ^ 2) = N3.frac (955313306984712160809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G032082P01AtanDown ^ 2)) = N3.frac (-955313306984712160809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (955313306984712160809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G032082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G032082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G032082P01AtanH5_exact : hsum (-q11EdgeS000G032082P01AtanDown ^ 2) 5 1 = q11EdgeS000G032082P01AtanH5 := by
  have hBridge1 : q11EdgeS000G032082P01AtanDown = N3.frac (30908143053) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30908143053 : Int) * (30908143053 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (955313306984712160809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G032082P01AtanDown * q11EdgeS000G032082P01AtanDown) = N3.frac (955313306984712160809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P01AtanDown ^ 2) = (q11EdgeS000G032082P01AtanDown * q11EdgeS000G032082P01AtanDown) := pow_two q11EdgeS000G032082P01AtanDown
  have hBridge8 : (q11EdgeS000G032082P01AtanDown ^ 2) = N3.frac (955313306984712160809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G032082P01AtanDown ^ 2)) = N3.frac (-955313306984712160809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (955313306984712160809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G032082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G032082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-955313306984712160809 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G032082P01AtanDown ^ 2)) * q11EdgeS000G032082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G032082P01AtanDown ^ 2)) * q11EdgeS000G032082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G032082P01AtanDown ^ 2)) * q11EdgeS000G032082P01AtanH6)) = q11EdgeS000G032082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G032082P01AtanDown ^ 2) 5 0 q11EdgeS000G032082P01AtanH6 q11EdgeS000G032082P01AtanH5 q11EdgeS000G032082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_0d705208d2447862 : q11EdgeS000G032082P01AtanH4 = N3.frac (13289586195998058512320655) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G032082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082P01AtanH4_exact : hsum (-q11EdgeS000G032082P01AtanDown ^ 2) 4 2 = q11EdgeS000G032082P01AtanH4 := by
  have hBridge1 : q11EdgeS000G032082P01AtanDown = N3.frac (30908143053) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30908143053 : Int) * (30908143053 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (955313306984712160809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G032082P01AtanDown * q11EdgeS000G032082P01AtanDown) = N3.frac (955313306984712160809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P01AtanDown ^ 2) = (q11EdgeS000G032082P01AtanDown * q11EdgeS000G032082P01AtanDown) := pow_two q11EdgeS000G032082P01AtanDown
  have hBridge8 : (q11EdgeS000G032082P01AtanDown ^ 2) = N3.frac (955313306984712160809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G032082P01AtanDown ^ 2)) = N3.frac (-955313306984712160809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (955313306984712160809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G032082P01AtanH4 = N3.frac (13289586195998058512320655) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0d705208d2447862
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G032082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-955313306984712160809 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-955313306984712160809 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G032082P01AtanDown ^ 2)) * q11EdgeS000G032082P01AtanH5) = N3.frac (-955313306984712160809) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-955313306984712160809 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13289586195998058512320655 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G032082P01AtanDown ^ 2)) * q11EdgeS000G032082P01AtanH5)) = N3.frac (13289586195998058512320655) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13289586195998058512320655 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13289586195998058512320655 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G032082P01AtanDown ^ 2)) * q11EdgeS000G032082P01AtanH5)) = q11EdgeS000G032082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G032082P01AtanDown ^ 2) 4 1 q11EdgeS000G032082P01AtanH5 q11EdgeS000G032082P01AtanH4 q11EdgeS000G032082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_3f2417be7e393452 : q11EdgeS000G032082P01AtanH3 = N3.frac (16066643562888654210828962453865424257666488476151) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G032082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082P01AtanH3_exact : hsum (-q11EdgeS000G032082P01AtanDown ^ 2) 3 3 = q11EdgeS000G032082P01AtanH3 := by
  have hBridge1 : q11EdgeS000G032082P01AtanDown = N3.frac (30908143053) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30908143053 : Int) * (30908143053 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (955313306984712160809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G032082P01AtanDown * q11EdgeS000G032082P01AtanDown) = N3.frac (955313306984712160809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P01AtanDown ^ 2) = (q11EdgeS000G032082P01AtanDown * q11EdgeS000G032082P01AtanDown) := pow_two q11EdgeS000G032082P01AtanDown
  have hBridge8 : (q11EdgeS000G032082P01AtanDown ^ 2) = N3.frac (955313306984712160809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G032082P01AtanDown ^ 2)) = N3.frac (-955313306984712160809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (955313306984712160809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G032082P01AtanH3 = N3.frac (16066643562888654210828962453865424257666488476151) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3f2417be7e393452
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G032082P01AtanH4 = N3.frac (13289586195998058512320655) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0d705208d2447862
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-955313306984712160809 : Int) * (13289586195998058512320655 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-1410635393039698487367243716241279792681356655 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G032082P01AtanDown ^ 2)) * q11EdgeS000G032082P01AtanH4) = N3.frac (-1410635393039698487367243716241279792681356655) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-1410635393039698487367243716241279792681356655 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16066643562888654210828962453865424257666488476151 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G032082P01AtanDown ^ 2)) * q11EdgeS000G032082P01AtanH4)) = N3.frac (16066643562888654210828962453865424257666488476151) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16066643562888654210828962453865424257666488476151 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16066643562888654210828962453865424257666488476151 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G032082P01AtanDown ^ 2)) * q11EdgeS000G032082P01AtanH4)) = q11EdgeS000G032082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G032082P01AtanDown ^ 2) 3 2 q11EdgeS000G032082P01AtanH4 q11EdgeS000G032082P01AtanH3 q11EdgeS000G032082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a96969b118f75f7a : q11EdgeS000G032082P01AtanH2 = N3.frac (135970480595964554385594917885743888442757513450188544742280557755164891957) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G032082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082P01AtanH2_exact : hsum (-q11EdgeS000G032082P01AtanDown ^ 2) 2 4 = q11EdgeS000G032082P01AtanH2 := by
  have hBridge1 : q11EdgeS000G032082P01AtanDown = N3.frac (30908143053) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30908143053 : Int) * (30908143053 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (955313306984712160809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G032082P01AtanDown * q11EdgeS000G032082P01AtanDown) = N3.frac (955313306984712160809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P01AtanDown ^ 2) = (q11EdgeS000G032082P01AtanDown * q11EdgeS000G032082P01AtanDown) := pow_two q11EdgeS000G032082P01AtanDown
  have hBridge8 : (q11EdgeS000G032082P01AtanDown ^ 2) = N3.frac (955313306984712160809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G032082P01AtanDown ^ 2)) = N3.frac (-955313306984712160809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (955313306984712160809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G032082P01AtanH2 = N3.frac (135970480595964554385594917885743888442757513450188544742280557755164891957) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a96969b118f75f7a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G032082P01AtanH3 = N3.frac (16066643562888654210828962453865424257666488476151) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3f2417be7e393452
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-955313306984712160809 : Int) * (16066643562888654210828962453865424257666488476151 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-15348678394207798463797934292167455191749321846823006616623948873366159 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G032082P01AtanDown ^ 2)) * q11EdgeS000G032082P01AtanH3) = N3.frac (-15348678394207798463797934292167455191749321846823006616623948873366159) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-15348678394207798463797934292167455191749321846823006616623948873366159 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135970480595964554385594917885743888442757513450188544742280557755164891957 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G032082P01AtanDown ^ 2)) * q11EdgeS000G032082P01AtanH3)) = N3.frac (135970480595964554385594917885743888442757513450188544742280557755164891957) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135970480595964554385594917885743888442757513450188544742280557755164891957 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135970480595964554385594917885743888442757513450188544742280557755164891957 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G032082P01AtanDown ^ 2)) * q11EdgeS000G032082P01AtanH3)) = q11EdgeS000G032082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G032082P01AtanDown ^ 2) 2 3 q11EdgeS000G032082P01AtanH3 q11EdgeS000G032082P01AtanH2 q11EdgeS000G032082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_da780a08132664a4 : q11EdgeS000G032082P01AtanH1 = N3.frac (821965325601139087118694927048627042642105884133025498395079923010683872098866093889897185986442121) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G032082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082P01AtanH1_exact : hsum (-q11EdgeS000G032082P01AtanDown ^ 2) 1 5 = q11EdgeS000G032082P01AtanH1 := by
  have hBridge1 : q11EdgeS000G032082P01AtanDown = N3.frac (30908143053) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30908143053 : Int) * (30908143053 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (955313306984712160809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G032082P01AtanDown * q11EdgeS000G032082P01AtanDown) = N3.frac (955313306984712160809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P01AtanDown ^ 2) = (q11EdgeS000G032082P01AtanDown * q11EdgeS000G032082P01AtanDown) := pow_two q11EdgeS000G032082P01AtanDown
  have hBridge8 : (q11EdgeS000G032082P01AtanDown ^ 2) = N3.frac (955313306984712160809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G032082P01AtanDown ^ 2)) = N3.frac (-955313306984712160809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (955313306984712160809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G032082P01AtanH1 = N3.frac (821965325601139087118694927048627042642105884133025498395079923010683872098866093889897185986442121) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_da780a08132664a4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G032082P01AtanH2 = N3.frac (135970480595964554385594917885743888442757513450188544742280557755164891957) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a96969b118f75f7a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-955313306984712160809 : Int) * (135970480595964554385594917885743888442757513450188544742280557755164891957 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-129894409470431534462809942216840493311785658095272678177032000290240775560172622981072494713213 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G032082P01AtanDown ^ 2)) * q11EdgeS000G032082P01AtanH2) = N3.frac (-129894409470431534462809942216840493311785658095272678177032000290240775560172622981072494713213) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-129894409470431534462809942216840493311785658095272678177032000290240775560172622981072494713213 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (821965325601139087118694927048627042642105884133025498395079923010683872098866093889897185986442121 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G032082P01AtanDown ^ 2)) * q11EdgeS000G032082P01AtanH2)) = N3.frac (821965325601139087118694927048627042642105884133025498395079923010683872098866093889897185986442121) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (821965325601139087118694927048627042642105884133025498395079923010683872098866093889897185986442121 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (821965325601139087118694927048627042642105884133025498395079923010683872098866093889897185986442121 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G032082P01AtanDown ^ 2)) * q11EdgeS000G032082P01AtanH2)) = q11EdgeS000G032082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G032082P01AtanDown ^ 2) 1 4 q11EdgeS000G032082P01AtanH2 q11EdgeS000G032082P01AtanH1 q11EdgeS000G032082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_68a201e40dfbb2b3 : q11EdgeS000G032082P01AtanH0 = N3.frac (993904458258984210394007563426988687449489545804867708105715550127646376077904608997915945846807108094843481209125143937797) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G032082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082P01AtanH0_exact : hsum (-q11EdgeS000G032082P01AtanDown ^ 2) 0 6 = q11EdgeS000G032082P01AtanH0 := by
  have hBridge1 : q11EdgeS000G032082P01AtanDown = N3.frac (30908143053) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30908143053 : Int) * (30908143053 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (955313306984712160809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G032082P01AtanDown * q11EdgeS000G032082P01AtanDown) = N3.frac (955313306984712160809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P01AtanDown ^ 2) = (q11EdgeS000G032082P01AtanDown * q11EdgeS000G032082P01AtanDown) := pow_two q11EdgeS000G032082P01AtanDown
  have hBridge8 : (q11EdgeS000G032082P01AtanDown ^ 2) = N3.frac (955313306984712160809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G032082P01AtanDown ^ 2)) = N3.frac (-955313306984712160809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (955313306984712160809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G032082P01AtanH0 = N3.frac (993904458258984210394007563426988687449489545804867708105715550127646376077904608997915945846807108094843481209125143937797) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_68a201e40dfbb2b3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G032082P01AtanH1 = N3.frac (821965325601139087118694927048627042642105884133025498395079923010683872098866093889897185986442121) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_da780a08132664a4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-955313306984712160809 : Int) * (821965325601139087118694927048627042642105884133025498395079923010683872098866093889897185986442121 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-261744804475596623521317794170884167447184434383344334088302140502958398579250934497515166045957007979240000382641011963 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G032082P01AtanDown ^ 2)) * q11EdgeS000G032082P01AtanH1) = N3.frac (-261744804475596623521317794170884167447184434383344334088302140502958398579250934497515166045957007979240000382641011963) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-261744804475596623521317794170884167447184434383344334088302140502958398579250934497515166045957007979240000382641011963 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (993904458258984210394007563426988687449489545804867708105715550127646376077904608997915945846807108094843481209125143937797 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G032082P01AtanDown ^ 2)) * q11EdgeS000G032082P01AtanH1)) = N3.frac (993904458258984210394007563426988687449489545804867708105715550127646376077904608997915945846807108094843481209125143937797) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (993904458258984210394007563426988687449489545804867708105715550127646376077904608997915945846807108094843481209125143937797 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (993904458258984210394007563426988687449489545804867708105715550127646376077904608997915945846807108094843481209125143937797 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G032082P01AtanDown ^ 2)) * q11EdgeS000G032082P01AtanH1)) = q11EdgeS000G032082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G032082P01AtanDown ^ 2) 0 5 q11EdgeS000G032082P01AtanH1 q11EdgeS000G032082P01AtanH0 q11EdgeS000G032082P01AtanH1_exact hBridge33
theorem q11EdgeS000G032082P01AtanP0_exact : (q11EdgeS000G032082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G032082P01AtanP0 := by
  have hBridge1 : q11EdgeS000G032082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G032082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f433213347a4a21f : q11EdgeS000G032082P01AtanP1 = N3.frac (955313306984712160809) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G032082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082P01AtanP1_exact : (q11EdgeS000G032082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G032082P01AtanP1 := by
  have hBridge1 : q11EdgeS000G032082P01AtanP1 = N3.frac (955313306984712160809) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f433213347a4a21f
  have hBridge2 : q11EdgeS000G032082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G032082P01AtanDown = N3.frac (30908143053) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30908143053 : Int) * (30908143053 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (955313306984712160809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G032082P01AtanDown * q11EdgeS000G032082P01AtanDown) = N3.frac (955313306984712160809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082P01AtanDown ^ 2) = (q11EdgeS000G032082P01AtanDown * q11EdgeS000G032082P01AtanDown) := pow_two q11EdgeS000G032082P01AtanDown
  have hBridge10 : (q11EdgeS000G032082P01AtanDown ^ 2) = N3.frac (955313306984712160809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (955313306984712160809 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (955313306984712160809 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G032082P01AtanP0 * (q11EdgeS000G032082P01AtanDown ^ 2)) = N3.frac (955313306984712160809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (955313306984712160809 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (955313306984712160809 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G032082P01AtanP0 * (q11EdgeS000G032082P01AtanDown ^ 2)) = q11EdgeS000G032082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082P01AtanDown ^ 2) 0 q11EdgeS000G032082P01AtanP0 q11EdgeS000G032082P01AtanP1 q11EdgeS000G032082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b992ca3114219545 : q11EdgeS000G032082P01AtanP2 = N3.frac (912623514502066896571356888753129875534481) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G032082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082P01AtanP2_exact : (q11EdgeS000G032082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G032082P01AtanP2 := by
  have hBridge1 : q11EdgeS000G032082P01AtanP2 = N3.frac (912623514502066896571356888753129875534481) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b992ca3114219545
  have hBridge2 : q11EdgeS000G032082P01AtanP1 = N3.frac (955313306984712160809) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f433213347a4a21f
  have hBridge3 : q11EdgeS000G032082P01AtanDown = N3.frac (30908143053) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30908143053 : Int) * (30908143053 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (955313306984712160809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G032082P01AtanDown * q11EdgeS000G032082P01AtanDown) = N3.frac (955313306984712160809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082P01AtanDown ^ 2) = (q11EdgeS000G032082P01AtanDown * q11EdgeS000G032082P01AtanDown) := pow_two q11EdgeS000G032082P01AtanDown
  have hBridge10 : (q11EdgeS000G032082P01AtanDown ^ 2) = N3.frac (955313306984712160809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (955313306984712160809 : Int) * (955313306984712160809 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (912623514502066896571356888753129875534481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G032082P01AtanP1 * (q11EdgeS000G032082P01AtanDown ^ 2)) = N3.frac (912623514502066896571356888753129875534481) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (912623514502066896571356888753129875534481 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (912623514502066896571356888753129875534481 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G032082P01AtanP1 * (q11EdgeS000G032082P01AtanDown ^ 2)) = q11EdgeS000G032082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082P01AtanDown ^ 2) 1 q11EdgeS000G032082P01AtanP1 q11EdgeS000G032082P01AtanP2 q11EdgeS000G032082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_82838e9e298f3042 : q11EdgeS000G032082P01AtanP3 = N3.frac (871841387670979943767177055720076274625415510603558009296355129) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G032082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082P01AtanP3_exact : (q11EdgeS000G032082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G032082P01AtanP3 := by
  have hBridge1 : q11EdgeS000G032082P01AtanP3 = N3.frac (871841387670979943767177055720076274625415510603558009296355129) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_82838e9e298f3042
  have hBridge2 : q11EdgeS000G032082P01AtanP2 = N3.frac (912623514502066896571356888753129875534481) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b992ca3114219545
  have hBridge3 : q11EdgeS000G032082P01AtanDown = N3.frac (30908143053) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30908143053 : Int) * (30908143053 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (955313306984712160809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G032082P01AtanDown * q11EdgeS000G032082P01AtanDown) = N3.frac (955313306984712160809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082P01AtanDown ^ 2) = (q11EdgeS000G032082P01AtanDown * q11EdgeS000G032082P01AtanDown) := pow_two q11EdgeS000G032082P01AtanDown
  have hBridge10 : (q11EdgeS000G032082P01AtanDown ^ 2) = N3.frac (955313306984712160809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (912623514502066896571356888753129875534481 : Int) * (955313306984712160809 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (871841387670979943767177055720076274625415510603558009296355129 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G032082P01AtanP2 * (q11EdgeS000G032082P01AtanDown ^ 2)) = N3.frac (871841387670979943767177055720076274625415510603558009296355129) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (871841387670979943767177055720076274625415510603558009296355129 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (871841387670979943767177055720076274625415510603558009296355129 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G032082P01AtanP2 * (q11EdgeS000G032082P01AtanDown ^ 2)) = q11EdgeS000G032082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082P01AtanDown ^ 2) 2 q11EdgeS000G032082P01AtanP2 q11EdgeS000G032082P01AtanP3 q11EdgeS000G032082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_26f272ca5dfaad68 : q11EdgeS000G032082P01AtanP4 = N3.frac (832881679222104307076123719756770506632772504887050861739573411132838842725419939361) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G032082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082P01AtanP4_exact : (q11EdgeS000G032082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G032082P01AtanP4 := by
  have hBridge1 : q11EdgeS000G032082P01AtanP4 = N3.frac (832881679222104307076123719756770506632772504887050861739573411132838842725419939361) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_26f272ca5dfaad68
  have hBridge2 : q11EdgeS000G032082P01AtanP3 = N3.frac (871841387670979943767177055720076274625415510603558009296355129) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_82838e9e298f3042
  have hBridge3 : q11EdgeS000G032082P01AtanDown = N3.frac (30908143053) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30908143053 : Int) * (30908143053 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (955313306984712160809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G032082P01AtanDown * q11EdgeS000G032082P01AtanDown) = N3.frac (955313306984712160809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082P01AtanDown ^ 2) = (q11EdgeS000G032082P01AtanDown * q11EdgeS000G032082P01AtanDown) := pow_two q11EdgeS000G032082P01AtanDown
  have hBridge10 : (q11EdgeS000G032082P01AtanDown ^ 2) = N3.frac (955313306984712160809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (871841387670979943767177055720076274625415510603558009296355129 : Int) * (955313306984712160809 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (832881679222104307076123719756770506632772504887050861739573411132838842725419939361 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G032082P01AtanP3 * (q11EdgeS000G032082P01AtanDown ^ 2)) = N3.frac (832881679222104307076123719756770506632772504887050861739573411132838842725419939361) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (832881679222104307076123719756770506632772504887050861739573411132838842725419939361 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (832881679222104307076123719756770506632772504887050861739573411132838842725419939361 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G032082P01AtanP3 * (q11EdgeS000G032082P01AtanDown ^ 2)) = q11EdgeS000G032082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082P01AtanDown ^ 2) 3 q11EdgeS000G032082P01AtanP3 q11EdgeS000G032082P01AtanP4 q11EdgeS000G032082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f4387d9130ebf2cf : q11EdgeS000G032082P01AtanP5 = N3.frac (795662951304648691914757674842773405508157079083428795260432152966070318311735645867791616626104060703049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G032082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082P01AtanP5_exact : (q11EdgeS000G032082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G032082P01AtanP5 := by
  have hBridge1 : q11EdgeS000G032082P01AtanP5 = N3.frac (795662951304648691914757674842773405508157079083428795260432152966070318311735645867791616626104060703049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f4387d9130ebf2cf
  have hBridge2 : q11EdgeS000G032082P01AtanP4 = N3.frac (832881679222104307076123719756770506632772504887050861739573411132838842725419939361) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_26f272ca5dfaad68
  have hBridge3 : q11EdgeS000G032082P01AtanDown = N3.frac (30908143053) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30908143053 : Int) * (30908143053 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (955313306984712160809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G032082P01AtanDown * q11EdgeS000G032082P01AtanDown) = N3.frac (955313306984712160809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082P01AtanDown ^ 2) = (q11EdgeS000G032082P01AtanDown * q11EdgeS000G032082P01AtanDown) := pow_two q11EdgeS000G032082P01AtanDown
  have hBridge10 : (q11EdgeS000G032082P01AtanDown ^ 2) = N3.frac (955313306984712160809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (832881679222104307076123719756770506632772504887050861739573411132838842725419939361 : Int) * (955313306984712160809 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (795662951304648691914757674842773405508157079083428795260432152966070318311735645867791616626104060703049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G032082P01AtanP4 * (q11EdgeS000G032082P01AtanDown ^ 2)) = N3.frac (795662951304648691914757674842773405508157079083428795260432152966070318311735645867791616626104060703049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (795662951304648691914757674842773405508157079083428795260432152966070318311735645867791616626104060703049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (795662951304648691914757674842773405508157079083428795260432152966070318311735645867791616626104060703049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G032082P01AtanP4 * (q11EdgeS000G032082P01AtanDown ^ 2)) = q11EdgeS000G032082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082P01AtanDown ^ 2) 4 q11EdgeS000G032082P01AtanP4 q11EdgeS000G032082P01AtanP5 q11EdgeS000G032082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e741f0a24d8e30a1 : q11EdgeS000G032082P01AtanP6 = N3.frac (760107405256059939096529383604939249854920168662790752235473637204306144861215640058192896903830330875080684320182684484606641) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G032082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082P01AtanP6_exact : (q11EdgeS000G032082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G032082P01AtanP6 := by
  have hBridge1 : q11EdgeS000G032082P01AtanP6 = N3.frac (760107405256059939096529383604939249854920168662790752235473637204306144861215640058192896903830330875080684320182684484606641) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e741f0a24d8e30a1
  have hBridge2 : q11EdgeS000G032082P01AtanP5 = N3.frac (795662951304648691914757674842773405508157079083428795260432152966070318311735645867791616626104060703049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f4387d9130ebf2cf
  have hBridge3 : q11EdgeS000G032082P01AtanDown = N3.frac (30908143053) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30908143053 : Int) * (30908143053 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (955313306984712160809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G032082P01AtanDown * q11EdgeS000G032082P01AtanDown) = N3.frac (955313306984712160809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082P01AtanDown ^ 2) = (q11EdgeS000G032082P01AtanDown * q11EdgeS000G032082P01AtanDown) := pow_two q11EdgeS000G032082P01AtanDown
  have hBridge10 : (q11EdgeS000G032082P01AtanDown ^ 2) = N3.frac (955313306984712160809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (795662951304648691914757674842773405508157079083428795260432152966070318311735645867791616626104060703049 : Int) * (955313306984712160809 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (760107405256059939096529383604939249854920168662790752235473637204306144861215640058192896903830330875080684320182684484606641 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G032082P01AtanP5 * (q11EdgeS000G032082P01AtanDown ^ 2)) = N3.frac (760107405256059939096529383604939249854920168662790752235473637204306144861215640058192896903830330875080684320182684484606641) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (760107405256059939096529383604939249854920168662790752235473637204306144861215640058192896903830330875080684320182684484606641 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (760107405256059939096529383604939249854920168662790752235473637204306144861215640058192896903830330875080684320182684484606641 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G032082P01AtanP5 * (q11EdgeS000G032082P01AtanDown ^ 2)) = q11EdgeS000G032082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082P01AtanDown ^ 2) 5 q11EdgeS000G032082P01AtanP5 q11EdgeS000G032082P01AtanP6 q11EdgeS000G032082P01AtanP5_exact hBridge19
def q11EdgeS000G032082P01AtanSeries : QI := ⟨((482792547647965577300983709044764768017144329379212678973984548663589150720113150579709737638781736611048109971312027387254534240401661568511597894439861796803 : Rat) / (5005 * 2 ^ 520)), ((482792547663589928813405251644149849565667385017979531560378323466711038005028750146841770898476461909368566429639454038269208065185090846487150702473441656893 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G032082P01AtanShifted : QI := ⟨((482792547647965577300983709044764768017144329379212678973984548663589150720113150579709737638781736611048109971312027387254534240401661568511597894439861796803 : Rat) / (5005 * 2 ^ 520)), ((482792547663589928813405251644149849565667385017979531560378323466711038005028750146841770898476461909368566429639454038269208065185090846487150702473441656893 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G032082P01AtanPositive : QI := ⟨((505488640241940034080320375769993531709546752416511159344978306025463237144933315805934566845506631294972354670860487571077521060757901083877580625195440635236001400270562423 : Rat) / (95462799072265625 * 2 ^ 520)), ((505488640242238044936916699228126644342436196565285740972203754328612746502766488100554911815102691030280124140352520132764381983019507939540213408758673712586519293661076361 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS000G032082P01AtanValue : QI := ⟨((1696208820643 : Rat) / 1099511627776), ((1696208820645 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_f57af30ad2bd154e : q11EdgeS000G032082P01AtanSeries.lo = N3.frac (482792547647965577300983709044764768017144329379212678973984548663589150720113150579709737638781736611048109971312027387254534240401661568511597894439861796803) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G032082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e5fd0c937d6813b3 : q11EdgeS000G032082P01AtanSeries.hi = N3.frac (482792547663589928813405251644149849565667385017979531560378323466711038005028750146841770898476461909368566429639454038269208065185090846487150702473441656893) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G032082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082P01AtanSeries_exact : atser q11EdgeS000G032082P01AtanRatio = q11EdgeS000G032082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G032082P01AtanRatio q11EdgeS000G032082P01AtanDown q11EdgeS000G032082P01AtanUp q11EdgeS000G032082P01AtanH0 q11EdgeS000G032082P01AtanP6 q11EdgeS000G032082P01AtanSeries
    q11EdgeS000G032082P01AtanDown_exact q11EdgeS000G032082P01AtanUp_exact q11EdgeS000G032082P01AtanH0_exact q11EdgeS000G032082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G032082P01AtanDown = N3.frac (30908143053) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G032082P01AtanUp = N3.frac (15454071527) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G032082P01AtanH0 = N3.frac (993904458258984210394007563426988687449489545804867708105715550127646376077904608997915945846807108094843481209125143937797) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_68a201e40dfbb2b3
  have hBridge7 : q11EdgeS000G032082P01AtanP6 = N3.frac (760107405256059939096529383604939249854920168662790752235473637204306144861215640058192896903830330875080684320182684484606641) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e741f0a24d8e30a1
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (30908143053 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30908143053 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G032082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (30908143053 : Int) * (993904458258984210394007563426988687449489545804867708105715550127646376077904608997915945846807108094843481209125143937797 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (30719741176883151297326235264365337272701528593564847145871703870271886602012912727395617033102915320292656608856157357808645409674241 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G032082P01AtanDown * q11EdgeS000G032082P01AtanH0) = N3.frac (30719741176883151297326235264365337272701528593564847145871703870271886602012912727395617033102915320292656608856157357808645409674241) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (30908143053 : Int) * (760107405256059939096529383604939249854920168662790752235473637204306144861215640058192896903830330875080684320182684484606641 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (23493508417298944692737997764279375171890382068924424288299498719920917312977393834399583302172068650327316463885340467143785636461814973 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G032082P01AtanDown * q11EdgeS000G032082P01AtanP6) = N3.frac (23493508417298944692737997764279375171890382068924424288299498719920917312977393834399583302172068650327316463885340467143785636461814973) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (23493508417298944692737997764279375171890382068924424288299498719920917312977393834399583302172068650327316463885340467143785636461814973 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (23493508417298944692737997764279375171890382068924424288299498719920917312977393834399583302172068650327316463885340467143785636461814973 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G032082P01AtanDown * q11EdgeS000G032082P01AtanP6) / (13 : Rat)) = N3.frac (23493508417298944692737997764279375171890382068924424288299498719920917312977393834399583302172068650327316463885340467143785636461814973) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((30719741176883151297326235264365337272701528593564847145871703870271886602012912727395617033102915320292656608856157357808645409674241 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (23493508417298944692737997764279375171890382068924424288299498719920917312977393834399583302172068650327316463885340467143785636461814973 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (482792547647965577300983709044764768017144329379212678973984548663589150720113150579709737638781736611048109971312027387254534240401661568511597894439861796803 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G032082P01AtanDown * q11EdgeS000G032082P01AtanH0) - ((q11EdgeS000G032082P01AtanDown * q11EdgeS000G032082P01AtanP6) / (13 : Rat))) = N3.frac (482792547647965577300983709044764768017144329379212678973984548663589150720113150579709737638781736611048109971312027387254534240401661568511597894439861796803) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((30719741176883151297326235264365337272701528593564847145871703870271886602012912727395617033102915320292656608856157357808645409674241 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (23493508417298944692737997764279375171890382068924424288299498719920917312977393834399583302172068650327316463885340467143785636461814973 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (482792547647965577319073710526084955430552587657707797856340142856660957422103764594048843969774329863535789113984520248006567917593373728212312834515459326013 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G032082P01AtanDown * q11EdgeS000G032082P01AtanH0) + ((q11EdgeS000G032082P01AtanDown * q11EdgeS000G032082P01AtanP6) / (13 : Rat))) = N3.frac (482792547647965577319073710526084955430552587657707797856340142856660957422103764594048843969774329863535789113984520248006567917593373728212312834515459326013) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((15454071527 : Int) * 1099511627776 - (30908143053 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G032082P01AtanUp - q11EdgeS000G032082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((482792547647965577319073710526084955430552587657707797856340142856660957422103764594048843969774329863535789113984520248006567917593373728212312834515459326013 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (482792547663589928813405251644149849565667385017979531560378323466711038005028750146841770898476461909368566429639454038269208065185090846487150702473441656893 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G032082P01AtanDown * q11EdgeS000G032082P01AtanH0) + ((q11EdgeS000G032082P01AtanDown * q11EdgeS000G032082P01AtanP6) / (13 : Rat))) + (q11EdgeS000G032082P01AtanUp - q11EdgeS000G032082P01AtanDown)) = N3.frac (482792547663589928813405251644149849565667385017979531560378323466711038005028750146841770898476461909368566429639454038269208065185090846487150702473441656893) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G032082P01AtanSeries.lo = N3.frac (482792547647965577300983709044764768017144329379212678973984548663589150720113150579709737638781736611048109971312027387254534240401661568511597894439861796803) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f57af30ad2bd154e
  have hBridge52 : q11EdgeS000G032082P01AtanSeries.hi = N3.frac (482792547663589928813405251644149849565667385017979531560378323466711038005028750146841770898476461909368566429639454038269208065185090846487150702473441656893) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e5fd0c937d6813b3
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (482792547647965577300983709044764768017144329379212678973984548663589150720113150579709737638781736611048109971312027387254534240401661568511597894439861796803 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (482792547647965577300983709044764768017144329379212678973984548663589150720113150579709737638781736611048109971312027387254534240401661568511597894439861796803 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G032082P01AtanDown * q11EdgeS000G032082P01AtanH0) - ((q11EdgeS000G032082P01AtanDown * q11EdgeS000G032082P01AtanP6) / (13 : Rat))) = q11EdgeS000G032082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (482792547663589928813405251644149849565667385017979531560378323466711038005028750146841770898476461909368566429639454038269208065185090846487150702473441656893 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (482792547663589928813405251644149849565667385017979531560378323466711038005028750146841770898476461909368566429639454038269208065185090846487150702473441656893 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G032082P01AtanDown * q11EdgeS000G032082P01AtanH0) + ((q11EdgeS000G032082P01AtanDown * q11EdgeS000G032082P01AtanP6) / (13 : Rat))) + (q11EdgeS000G032082P01AtanUp - q11EdgeS000G032082P01AtanDown)) = q11EdgeS000G032082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f58bb4f51174d1ba : q11EdgeS000G032082P01AtanShifted.lo = N3.frac (482792547647965577300983709044764768017144329379212678973984548663589150720113150579709737638781736611048109971312027387254534240401661568511597894439861796803) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G032082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ba0af11f2d77d612 : q11EdgeS000G032082P01AtanShifted.hi = N3.frac (482792547663589928813405251644149849565667385017979531560378323466711038005028750146841770898476461909368566429639454038269208065185090846487150702473441656893) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G032082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082P01AtanShifted_exact : atanS q11EdgeS000G032082P01AtanReduced = q11EdgeS000G032082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G032082P01AtanReduced q11EdgeS000G032082P01AtanRatio q11EdgeS000G032082P01AtanIndex q11EdgeS000G032082P01AtanSeries q11EdgeS000G032082P01AtanShifted
    q11EdgeS000G032082P01AtanIndex_exact q11EdgeS000G032082P01AtanRatio_exact q11EdgeS000G032082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G032082P01AtanSeries.lo = N3.frac (482792547647965577300983709044764768017144329379212678973984548663589150720113150579709737638781736611048109971312027387254534240401661568511597894439861796803) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f57af30ad2bd154e
  have hBridge5 : q11EdgeS000G032082P01AtanSeries.hi = N3.frac (482792547663589928813405251644149849565667385017979531560378323466711038005028750146841770898476461909368566429639454038269208065185090846487150702473441656893) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e5fd0c937d6813b3
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (482792547647965577300983709044764768017144329379212678973984548663589150720113150579709737638781736611048109971312027387254534240401661568511597894439861796803 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (482792547647965577300983709044764768017144329379212678973984548663589150720113150579709737638781736611048109971312027387254534240401661568511597894439861796803 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G032082P01AtanSeries.lo) = N3.frac (482792547647965577300983709044764768017144329379212678973984548663589150720113150579709737638781736611048109971312027387254534240401661568511597894439861796803) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (482792547663589928813405251644149849565667385017979531560378323466711038005028750146841770898476461909368566429639454038269208065185090846487150702473441656893 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (482792547663589928813405251644149849565667385017979531560378323466711038005028750146841770898476461909368566429639454038269208065185090846487150702473441656893 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G032082P01AtanSeries.hi) = N3.frac (482792547663589928813405251644149849565667385017979531560378323466711038005028750146841770898476461909368566429639454038269208065185090846487150702473441656893) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G032082P01AtanShifted.lo = N3.frac (482792547647965577300983709044764768017144329379212678973984548663589150720113150579709737638781736611048109971312027387254534240401661568511597894439861796803) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f58bb4f51174d1ba
  have hBridge17 : q11EdgeS000G032082P01AtanShifted.hi = N3.frac (482792547663589928813405251644149849565667385017979531560378323466711038005028750146841770898476461909368566429639454038269208065185090846487150702473441656893) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ba0af11f2d77d612
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (482792547647965577300983709044764768017144329379212678973984548663589150720113150579709737638781736611048109971312027387254534240401661568511597894439861796803 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (482792547647965577300983709044764768017144329379212678973984548663589150720113150579709737638781736611048109971312027387254534240401661568511597894439861796803 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G032082P01AtanSeries.lo) = q11EdgeS000G032082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (482792547663589928813405251644149849565667385017979531560378323466711038005028750146841770898476461909368566429639454038269208065185090846487150702473441656893 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (482792547663589928813405251644149849565667385017979531560378323466711038005028750146841770898476461909368566429639454038269208065185090846487150702473441656893 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G032082P01AtanSeries.hi) = q11EdgeS000G032082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G032082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_4c634a67380ca111 : q11EdgeS000G032082P01AtanPositive.lo = N3.frac (505488640241940034080320375769993531709546752416511159344978306025463237144933315805934566845506631294972354670860487571077521060757901083877580625195440635236001400270562423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G032082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_10bb0a76c6d5c678 : q11EdgeS000G032082P01AtanPositive.hi = N3.frac (505488640242238044936916699228126644342436196565285740972203754328612746502766488100554911815102691030280124140352520132764381983019507939540213408758673712586519293661076361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G032082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082P01AtanPositive_exact : atanP q11EdgeS000G032082P01AtanMagnitude = q11EdgeS000G032082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G032082P01AtanMagnitude q11EdgeS000G032082P01AtanReduced q11EdgeS000G032082P01AtanShifted q11EdgeS000G032082P01AtanPositive
    q11EdgeS000G032082P01AtanReduced_exact q11EdgeS000G032082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G032082P01AtanMagnitude = N3.frac (38739653092060709) (1089002343750000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1089002343750000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1089002343749999 rfl
  have hInt7 : (1 : Int) * 1089002343750000 < (38739653092060709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37650650748310708 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G032082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G032082P01AtanShifted.lo = N3.frac (482792547647965577300983709044764768017144329379212678973984548663589150720113150579709737638781736611048109971312027387254534240401661568511597894439861796803) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f58bb4f51174d1ba
  have hBridge24 : q11EdgeS000G032082P01AtanShifted.hi = N3.frac (482792547663589928813405251644149849565667385017979531560378323466711038005028750146841770898476461909368566429639454038269208065185090846487150702473441656893) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ba0af11f2d77d612
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (482792547663589928813405251644149849565667385017979531560378323466711038005028750146841770898476461909368566429639454038269208065185090846487150702473441656893 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (505488640241940034080320375769993531709546752416511159344978306025463237144933315805934566845506631294972354670860487571077521060757901083877580625195440635236001400270562423 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G032082P01AtanShifted.hi) = N3.frac (505488640241940034080320375769993531709546752416511159344978306025463237144933315805934566845506631294972354670860487571077521060757901083877580625195440635236001400270562423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (482792547647965577300983709044764768017144329379212678973984548663589150720113150579709737638781736611048109971312027387254534240401661568511597894439861796803 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (505488640242238044936916699228126644342436196565285740972203754328612746502766488100554911815102691030280124140352520132764381983019507939540213408758673712586519293661076361 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G032082P01AtanShifted.lo) = N3.frac (505488640242238044936916699228126644342436196565285740972203754328612746502766488100554911815102691030280124140352520132764381983019507939540213408758673712586519293661076361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G032082P01AtanPositive.lo = N3.frac (505488640241940034080320375769993531709546752416511159344978306025463237144933315805934566845506631294972354670860487571077521060757901083877580625195440635236001400270562423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4c634a67380ca111
  have hBridge46 : q11EdgeS000G032082P01AtanPositive.hi = N3.frac (505488640242238044936916699228126644342436196565285740972203754328612746502766488100554911815102691030280124140352520132764381983019507939540213408758673712586519293661076361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_10bb0a76c6d5c678
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (505488640241940034080320375769993531709546752416511159344978306025463237144933315805934566845506631294972354670860487571077521060757901083877580625195440635236001400270562423 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (505488640241940034080320375769993531709546752416511159344978306025463237144933315805934566845506631294972354670860487571077521060757901083877580625195440635236001400270562423 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G032082P01AtanShifted.hi) = q11EdgeS000G032082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (505488640242238044936916699228126644342436196565285740972203754328612746502766488100554911815102691030280124140352520132764381983019507939540213408758673712586519293661076361 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (505488640242238044936916699228126644342436196565285740972203754328612746502766488100554911815102691030280124140352520132764381983019507939540213408758673712586519293661076361 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G032082P01AtanShifted.lo) = q11EdgeS000G032082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G032082P01AtanValue_exact : atanI q11EdgeS000G032082P01AtanArgument = q11EdgeS000G032082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G032082P01AtanArgument q11EdgeS000G032082P01AtanMagnitude q11EdgeS000G032082P01AtanPositive q11EdgeS000G032082P01AtanValue
    q11EdgeS000G032082P01AtanMagnitude_exact q11EdgeS000G032082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G032082P01AtanArgument = N3.frac (38739653092060709) (1089002343750000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1089002343750000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1089002343749999 rfl
  have hInt7 : (0 : Int) * 1089002343750000 ≤ (38739653092060709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38739653092060709 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G032082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G032082P01AtanPositive.lo = N3.frac (505488640241940034080320375769993531709546752416511159344978306025463237144933315805934566845506631294972354670860487571077521060757901083877580625195440635236001400270562423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4c634a67380ca111
  have hBridge10 : q11EdgeS000G032082P01AtanPositive.hi = N3.frac (505488640242238044936916699228126644342436196565285740972203754328612746502766488100554911815102691030280124140352520132764381983019507939540213408758673712586519293661076361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_10bb0a76c6d5c678
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1696208820643 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (505488640241940034080320375769993531709546752416511159344978306025463237144933315805934566845506631294972354670860487571077521060757901083877580625195440635236001400270562423 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 101242094868972729136451711853663668597663871260869834152413962616456131646852675729380605061717096754683708366319755219992557028222035662203102079405684728901416527748661248 rfl
  have hInt13 : (505488640241940034080320375769993531709546752416511159344978306025463237144933315805934566845506631294972354670860487571077521060757901083877580625195440635236001400270562423 : Int) * 1099511627776 < ((1696208820643 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 226424304981431072051868576798779006539221997548040951274863503329966861373255247214434731180105909376120048714849007888030090352021092182435083532290852871098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS000G032082P01AtanPositive.lo) = N3.frac (1696208820643) 1099511627776 := root129_rdn_cert (1696208820643 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1696208820645 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (505488640242238044936916699228126644342436196565285740972203754328612746502766488100554911815102691030280124140352520132764381983019507939540213408758673712586519293661076361 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 101242097049712640337083480275042843727756963095994551052390638196928864534625298232782137583871400364820645048266577139553858826961362770917214770662793407319828135344603135 rfl
  have hInt17 : (505488640242238044936916699228126644342436196565285740972203754328612746502766488100554911815102691030280124140352520132764381983019507939540213408758673712586519293661076361 : Int) * 1099511627776 ≤ (1696208820645 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 226424302800691160851236808377399831409128905712916234374886827749494128485482624711033198657951605765983112032902185968468788553281765073720970841033744192680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS000G032082P01AtanPositive.hi) = N3.frac (1696208820645) 1099511627776 := root129_rup_cert (1696208820645 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G032082P01AtanValue.lo = N3.frac (1696208820643) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G032082P01AtanValue.hi = N3.frac (1696208820645) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1696208820643 : Int) * 1099511627776 = (1696208820643 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G032082P01AtanPositive.lo) = q11EdgeS000G032082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1696208820645 : Int) * 1099511627776 = (1696208820645 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G032082P01AtanPositive.hi) = q11EdgeS000G032082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G032082P01 : EV := ⟨⟨((-277073342675 : Rat) / 549755813888), ((-554146685347 : Rat) / 1099511627776)⟩, ⟨((194706468523 : Rat) / 274877906944), ((778825874093 : Rat) / 1099511627776)⟩, ⟨((1696208820643 : Rat) / 1099511627776), ((1696208820645 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G032082P01AtU_exact : edge q11EdgeS000G032082P01U q11EdgeS000G032082Y = q11EdgeS000G032082P01 := by
  refine q11Edge082_exact q11EdgeS000G032082P01U q11EdgeS000G032082Y q11EdgeS000G032082P01LogArgument q11EdgeS000G032082P01AtanArgument q11EdgeS000G032082P01LogValue q11EdgeS000G032082P01AtanValue q11EdgeS000G032082P01
    q11EdgeS000G032082P01LogArgument_exact q11EdgeS000G032082P01AtanArgument_exact q11EdgeS000G032082P01LogValue_exact q11EdgeS000G032082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G032082P01U = N3.frac (38739653092060709) (19085342830205000) := rfl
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
  have hInt18 : (0 : Int) * 19085342830205000 ≤ (38739653092060709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38739653092060709 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G032082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (3817068566041 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3817068566040 rfl
  have hInt22 : (0 : Int) * 3817068566041 ≤ (217800468750 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 217800468750 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G032082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G032082P01LogValue.lo = N3.frac (194706468523) (137438953472) := rfl
  have hBridge25 : q11EdgeS000G032082P01LogValue.hi = N3.frac (778825874093) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (194706468523 : Int) * (274877906944 : Int) = (194706468523 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082P01LogValue.lo) = N3.frac (194706468523) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (778825874093 : Int) * (1099511627776 : Int) = (778825874093 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082P01LogValue.hi) = N3.frac (778825874093) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G032082P01AtanValue.lo = N3.frac (1696208820643) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G032082P01AtanValue.hi = N3.frac (1696208820645) (1099511627776) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((194706468523 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-80171438421 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082P01LogValue.lo) - (1 : Rat)) = N3.frac (-80171438421) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (19085342830205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5246139090475427582443520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (38739653092060709 : Int) * (-80171438421 : Int) * (5246139090475427582443520000 : Int) = (-3105813712321047375587100489 : Int) * 19085342830205000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS000G032082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082P01LogValue.lo) - (1 : Rat))) = N3.frac (-3105813712321047375587100489) (5246139090475427582443520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (3817068566041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2098455636190171032977408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (217800468750 : Int) * (1696208820643 : Int) * (2098455636190171032977408 : Int) = (184717538116965038203125 : Int) * 3817068566041 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G032082Y * q11EdgeS000G032082P01AtanValue.lo) = N3.frac (184717538116965038203125) (2098455636190171032977408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5246139090475427582443520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2098455636190171032977408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5246139090475427582443520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-3105813712321047375587100489 : Int) * 2098455636190171032977408 + (184717538116965038203125 : Int) * 5246139090475427582443520000) * (5246139090475427582443520000 : Int) = (-2644019867028634780079287989 : Int) * 5246139090475427582443520000 * 2098455636190171032977408 := rfl
  have hBridge57 : ((q11EdgeS000G032082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G032082Y * q11EdgeS000G032082P01AtanValue.lo)) = N3.frac (-2644019867028634780079287989) (5246139090475427582443520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((778825874093 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-320685753683 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082P01LogValue.hi) - (1 : Rat)) = N3.frac (-320685753683) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (19085342830205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (20984556361901710329774080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (38739653092060709 : Int) * (-320685753683 : Int) * (20984556361901710329774080000 : Int) = (-12423254849245449849256341247 : Int) * 19085342830205000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G032082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082P01LogValue.hi) - (1 : Rat))) = N3.frac (-12423254849245449849256341247) (20984556361901710329774080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (3817068566041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2098455636190171032977408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (217800468750 : Int) * (1696208820645 : Int) * (2098455636190171032977408 : Int) = (184717538117182838671875 : Int) * 3817068566041 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G032082Y * q11EdgeS000G032082P01AtanValue.hi) = N3.frac (184717538117182838671875) (2098455636190171032977408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (20984556361901710329774080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2098455636190171032977408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (20984556361901710329774080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-12423254849245449849256341247 : Int) * 2098455636190171032977408 + (184717538117182838671875 : Int) * 20984556361901710329774080000) * (20984556361901710329774080000 : Int) = (-10576079468073621462537591247 : Int) * 20984556361901710329774080000 * 2098455636190171032977408 := rfl
  have hBridge77 : ((q11EdgeS000G032082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G032082Y * q11EdgeS000G032082P01AtanValue.hi)) = N3.frac (-10576079468073621462537591247) (20984556361901710329774080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5246139090475427582443520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-554146685350 : Int) * 5246139090475427582443520000 ≤ (-2644019867028634780079287989 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3284650987054746457956417536 rfl
  have hInt80 : (-2644019867028634780079287989 : Int) * 1099511627776 < ((-554146685350 : Int)+1) * 5246139090475427582443520000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1961488103420681124487102463 rfl
  have hBridge81 : (rdn ((q11EdgeS000G032082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G032082Y * q11EdgeS000G032082P01AtanValue.lo))) = N3.frac (-554146685350) 1099511627776 := root129_rdn_cert (-554146685350 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (20984556361901710329774080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-554146685347 : Int)-1) * 20984556361901710329774080000 < (-10576079468073621462537591247 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16158931734401670107080163327 rfl
  have hInt84 : (-10576079468073621462537591247 : Int) * 1099511627776 ≤ (-554146685347 : Int) * 20984556361901710329774080000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4825624627500040222693916672 rfl
  have hBridge85 : (rup ((q11EdgeS000G032082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G032082Y * q11EdgeS000G032082P01AtanValue.hi))) = N3.frac (-554146685347) 1099511627776 := root129_rup_cert (-554146685347 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G032082P01.g.lo = N3.frac (-277073342675) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-554146685350 : Int) * 549755813888 = (-277073342675 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G032082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G032082Y * q11EdgeS000G032082P01AtanValue.lo))) = q11EdgeS000G032082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G032082P01.g.hi = N3.frac (-554146685347) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-554146685347 : Int) * 1099511627776 = (-554146685347 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G032082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G032082Y * q11EdgeS000G032082P01AtanValue.hi))) = q11EdgeS000G032082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G032082P01.l.lo = N3.frac (194706468523) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (194706468523 : Int) * 274877906944 = (194706468523 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082P01LogValue.lo) = q11EdgeS000G032082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G032082P01.l.hi = N3.frac (778825874093) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (778825874093 : Int) * 1099511627776 = (778825874093 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082P01LogValue.hi) = q11EdgeS000G032082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G032082P01.a.lo = N3.frac (1696208820643) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1696208820643 : Int) * 1099511627776 = (1696208820643 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G032082P01AtanValue.lo = q11EdgeS000G032082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G032082P01.a.hi = N3.frac (1696208820645) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1696208820645 : Int) * 1099511627776 = (1696208820645 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G032082P01AtanValue.hi = q11EdgeS000G032082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G032082P01_exact : edge (q11EdgeS000G032082X - pinnedEdge 1) q11EdgeS000G032082Y = q11EdgeS000G032082P01 := by
  rw [q11EdgeS000G032082P01U_exact]
  exact q11EdgeS000G032082P01AtU_exact

end Li2Lean.P0.Q11Data
end
