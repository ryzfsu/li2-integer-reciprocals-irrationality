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
def q11EdgeS000G032082P00U : Rat := ((20562660472918167 : Rat) / 9542671415102500)
def q11EdgeS000G032082P00LogArgument : Rat := ((423119487250684423631048303639889 : Rat) / 91062577736614349865085506250000)
def q11EdgeS000G032082P00AtanArgument : Rat := ((6854220157639389 : Rat) / 181500390625000)
theorem q11EdgeS000G032082P00U_exact : q11EdgeS000G032082X - pinnedEdge 0 = q11EdgeS000G032082P00U := by
  have hBridge1 : q11EdgeS000G032082X = N3.frac (5737082081673448) (2385667853775625) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (2385667853775625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9542671415102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((5737082081673448 : Int) * 32 - (8 : Int) * 2385667853775625) * (9542671415102500 : Int) = (20562660472918167 : Int) * 2385667853775625 * 32 := rfl
  have hBridge7 : (q11EdgeS000G032082X - pinnedEdge 0) = N3.frac (20562660472918167) (9542671415102500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G032082P00U = N3.frac (20562660472918167) (9542671415102500) := rfl
  have hInt9 : (9542671415102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9542671415102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (20562660472918167 : Int) * 9542671415102500 = (20562660472918167 : Int) * 9542671415102500 := rfl
  have hBridge12 : (q11EdgeS000G032082X - pinnedEdge 0) = q11EdgeS000G032082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G032082P00LogArgument_exact : q11EdgeS000G032082P00U ^ 2 + q11EdgeS000G032082Y ^ 2 = q11EdgeS000G032082P00LogArgument := by
  have hBridge1 : q11EdgeS000G032082P00U = N3.frac (20562660472918167) (9542671415102500) := rfl
  have hInt2 : (9542671415102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (9542671415102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (91062577736614349865085506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (20562660472918167 : Int) * (20562660472918167 : Int) * (91062577736614349865085506250000 : Int) = (422823005724511175340032678639889 : Int) * 9542671415102500 * 9542671415102500 := rfl
  have hBridge6 : (q11EdgeS000G032082P00U * q11EdgeS000G032082P00U) = N3.frac (422823005724511175340032678639889) (91062577736614349865085506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P00U ^ 2) = (q11EdgeS000G032082P00U * q11EdgeS000G032082P00U) := pow_two q11EdgeS000G032082P00U
  have hBridge8 : (q11EdgeS000G032082P00U ^ 2) = N3.frac (422823005724511175340032678639889) (91062577736614349865085506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082Y = N3.frac (217800468750) (3817068566041) := rfl
  have hInt10 : (3817068566041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3817068566041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14570012437858295978413681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (217800468750 : Int) * (217800468750 : Int) * (14570012437858295978413681 : Int) = (47437044187719726562500 : Int) * 3817068566041 * 3817068566041 := rfl
  have hBridge14 : (q11EdgeS000G032082Y * q11EdgeS000G032082Y) = N3.frac (47437044187719726562500) (14570012437858295978413681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G032082Y ^ 2) = (q11EdgeS000G032082Y * q11EdgeS000G032082Y) := pow_two q11EdgeS000G032082Y
  have hBridge16 : (q11EdgeS000G032082Y ^ 2) = N3.frac (47437044187719726562500) (14570012437858295978413681) := hBridge15.trans hBridge14
  have hInt17 : (91062577736614349865085506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14570012437858295978413681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (91062577736614349865085506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((422823005724511175340032678639889 : Int) * 14570012437858295978413681 + (47437044187719726562500 : Int) * 91062577736614349865085506250000) * (91062577736614349865085506250000 : Int) = (423119487250684423631048303639889 : Int) * 91062577736614349865085506250000 * 14570012437858295978413681 := rfl
  have hBridge21 : ((q11EdgeS000G032082P00U ^ 2) + (q11EdgeS000G032082Y ^ 2)) = N3.frac (423119487250684423631048303639889) (91062577736614349865085506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G032082P00LogArgument = N3.frac (423119487250684423631048303639889) (91062577736614349865085506250000) := rfl
  have hInt23 : (91062577736614349865085506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (91062577736614349865085506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (423119487250684423631048303639889 : Int) * 91062577736614349865085506250000 = (423119487250684423631048303639889 : Int) * 91062577736614349865085506250000 := rfl
  have hBridge26 : ((q11EdgeS000G032082P00U ^ 2) + (q11EdgeS000G032082Y ^ 2)) = q11EdgeS000G032082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G032082P00AtanArgument_exact : q11EdgeS000G032082P00U / q11EdgeS000G032082Y = q11EdgeS000G032082P00AtanArgument := by
  have hBridge1 : q11EdgeS000G032082P00U = N3.frac (20562660472918167) (9542671415102500) := rfl
  have hBridge2 : q11EdgeS000G032082Y = N3.frac (217800468750) (3817068566041) := rfl
  have hInt3 : (9542671415102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3817068566041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (181500390625000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (217800468750 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (20562660472918167 : Int) * 3817068566041 * (181500390625000 : Int) = (6854220157639389 : Int) * 9542671415102500 * (217800468750 : Int) := rfl
  have hBridge8 : (q11EdgeS000G032082P00U / q11EdgeS000G032082Y) = N3.frac (6854220157639389) (181500390625000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G032082P00AtanArgument = N3.frac (6854220157639389) (181500390625000) := rfl
  have hInt10 : (181500390625000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (181500390625000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6854220157639389 : Int) * 181500390625000 = (6854220157639389 : Int) * 181500390625000 := rfl
  have hBridge13 : (q11EdgeS000G032082P00U / q11EdgeS000G032082Y) = q11EdgeS000G032082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G032082P00LogK : Int := 2
def q11EdgeS000G032082P00LogDown : Rat := ((1277211802405 : Rat) / 1099511627776)
def q11EdgeS000G032082P00LogUp : Rat := ((638605901203 : Rat) / 549755813888)
def q11EdgeS000G032082P00LogY : Rat := ((177700174629 : Rat) / 2376723430181)
theorem q11EdgeS000G032082P00LogK_exact : logRed q11EdgeS000G032082P00LogArgument = q11EdgeS000G032082P00LogK := by
  have hBridge1 : q11EdgeS000G032082P00LogArgument = N3.frac (423119487250684423631048303639889) (91062577736614349865085506250000) := rfl
  have hInt2 : (91062577736614349865085506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (19848841694747847189600577919009 : Int) * 423119487250684423631048303639889 + (-92227036935995741528578107308999 : Int) * 91062577736614349865085506250000 = 1 := rfl
  have hBridge4 : q11EdgeS000G032082P00LogArgument.num = (423119487250684423631048303639889 : Int) ∧ q11EdgeS000G032082P00LogArgument.den = (91062577736614349865085506250000 : Nat) := N3.canonical hInt2 (19848841694747847189600577919009) (-92227036935995741528578107308999) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 108 ≤ 423119487250684423631048303639889 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (423119487250684423631048303639889 : Nat) < 2 ^ (108 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 423119487250684423631048303639889 = 108 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 106 ≤ 91062577736614349865085506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (91062577736614349865085506250000 : Nat) < 2 ^ (106 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 91062577736614349865085506250000 = 106 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (91062577736614349865085506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (364250310946457399460342025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (423119487250684423631048303639889 : Int) * 1 * (364250310946457399460342025000000 : Int) = (423119487250684423631048303639889 : Int) * 91062577736614349865085506250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G032082P00LogArgument / pow2z (2 : Int)) = N3.frac (423119487250684423631048303639889) (364250310946457399460342025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (364250310946457399460342025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 364250310946457399460342024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (423119487250684423631048303639889 : Int) * 3 ≤ (4 : Int) * 364250310946457399460342025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 187642782033776326948223189080333 rfl
  have hBridge42 : (q11EdgeS000G032082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (364250310946457399460342025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 364250310946457399460342024999999 rfl
  have hInt45 : (2 : Int) * 364250310946457399460342025000000 ≤ (423119487250684423631048303639889 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 540857839859138471972460860919667 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G032082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (108 : Int) - 106 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G032082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G032082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 423119487250684423631048303639889 : Int) - (Nat.log2 91062577736614349865085506250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G032082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS000G032082P00LogDown_exact : rdn (q11EdgeS000G032082P00LogArgument / pow2z q11EdgeS000G032082P00LogK) = q11EdgeS000G032082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G032082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G032082P00LogK]
  have hBridge8 : pow2z q11EdgeS000G032082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082P00LogArgument = N3.frac (423119487250684423631048303639889) (91062577736614349865085506250000) := rfl
  have hInt10 : (91062577736614349865085506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (364250310946457399460342025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (423119487250684423631048303639889 : Int) * 1 * (364250310946457399460342025000000 : Int) = (423119487250684423631048303639889 : Int) * 91062577736614349865085506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G032082P00LogArgument / pow2z q11EdgeS000G032082P00LogK) = N3.frac (423119487250684423631048303639889) (364250310946457399460342025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (364250310946457399460342025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1277211802405 : Int) * 364250310946457399460342025000000 ≤ (423119487250684423631048303639889 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 239952982369768720360289988956864 rfl
  have hInt18 : (423119487250684423631048303639889 : Int) * 1099511627776 < ((1277211802405 : Int)+1) * 364250310946457399460342025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 124297328576688679100052036043135 rfl
  have hBridge19 : (rdn (q11EdgeS000G032082P00LogArgument / pow2z q11EdgeS000G032082P00LogK)) = N3.frac (1277211802405) 1099511627776 := root129_rdn_cert (1277211802405 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G032082P00LogDown = N3.frac (1277211802405) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1277211802405 : Int) * 1099511627776 = (1277211802405 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G032082P00LogArgument / pow2z q11EdgeS000G032082P00LogK)) = q11EdgeS000G032082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G032082P00LogUp_exact : rup (q11EdgeS000G032082P00LogArgument / pow2z q11EdgeS000G032082P00LogK) = q11EdgeS000G032082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G032082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G032082P00LogK]
  have hBridge8 : pow2z q11EdgeS000G032082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082P00LogArgument = N3.frac (423119487250684423631048303639889) (91062577736614349865085506250000) := rfl
  have hInt10 : (91062577736614349865085506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (364250310946457399460342025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (423119487250684423631048303639889 : Int) * 1 * (364250310946457399460342025000000 : Int) = (423119487250684423631048303639889 : Int) * 91062577736614349865085506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G032082P00LogArgument / pow2z q11EdgeS000G032082P00LogK) = N3.frac (423119487250684423631048303639889) (364250310946457399460342025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (364250310946457399460342025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1277211802406 : Int)-1) * 364250310946457399460342025000000 < (423119487250684423631048303639889 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 239952982369768720360289988956863 rfl
  have hInt18 : (423119487250684423631048303639889 : Int) * 1099511627776 ≤ (1277211802406 : Int) * 364250310946457399460342025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 124297328576688679100052036043136 rfl
  have hBridge19 : (rup (q11EdgeS000G032082P00LogArgument / pow2z q11EdgeS000G032082P00LogK)) = N3.frac (1277211802406) 1099511627776 := root129_rup_cert (1277211802406 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G032082P00LogUp = N3.frac (638605901203) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1277211802406 : Int) * 549755813888 = (638605901203 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G032082P00LogArgument / pow2z q11EdgeS000G032082P00LogK)) = q11EdgeS000G032082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G032082P00LogY_exact : logCoordinate q11EdgeS000G032082P00LogDown = q11EdgeS000G032082P00LogY := by
  have hBridge1 : q11EdgeS000G032082P00LogDown = N3.frac (1277211802405) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1277211802405 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (177700174629 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G032082P00LogDown - (1 : Rat)) = N3.frac (177700174629) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1277211802405 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2376723430181 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G032082P00LogDown + (1 : Rat)) = N3.frac (2376723430181) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2376723430181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2376723430181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (177700174629 : Int) * 1099511627776 * (2376723430181 : Int) = (177700174629 : Int) * 1099511627776 * (2376723430181 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G032082P00LogDown - (1 : Rat)) / (q11EdgeS000G032082P00LogDown + (1 : Rat))) = N3.frac (177700174629) (2376723430181) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G032082P00LogDown = ((q11EdgeS000G032082P00LogDown - (1 : Rat)) / (q11EdgeS000G032082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G032082P00LogDown = N3.frac (177700174629) (2376723430181) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G032082P00LogY = N3.frac (177700174629) (2376723430181) := rfl
  have hInt23 : (2376723430181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2376723430181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (177700174629 : Int) * 2376723430181 = (177700174629 : Int) * 2376723430181 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G032082P00LogDown = q11EdgeS000G032082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G032082P00LogH0 : Rat := ((2218494823886489520569983814958962605051168407874700042055697978751102206268471064882591873787712556348045171622402299099221932 : Rat) / 2214354785242162449632581998585250591778972024666203829448889833710256982064054296246617256911842736367916034201842216047923385)
def q11EdgeS000G032082P00LogH1 : Rat := ((393323541129483370720752462529635695304104533951524204945061029232967614067165426425849977024498288001 : Rat) / 1176010406036355633004272029791193695930509529589150234911132404294998787271223139823746966555348440355)
def q11EdgeS000G032082P00LogH2 : Rat := ((13934802049024237041066592792514773012801354790744458020918224547009906020192 : Rat) / 69395708619201372984534907480483542746202087488507142010917405471328699226185)
def q11EdgeS000G032082P00LogH3 : Rat := ((352533202103851682387744827151387144741977850353351 : Rat) / 2457000898993179499528926145847016989724662184840317)
def q11EdgeS000G032082P00LogH4 : Rat := ((62421153067853320456209140 : Rat) / 559232612093562539387583339)
def q11EdgeS000G032082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G032082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G032082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G032082P00LogP1 : Rat := ((31577352063177095287641 : Rat) / 5648814263571338781692761)
def q11EdgeS000G032082P00LogP2 : Rat := ((997129163321834756462107582247670648527344881 : Rat) / 31909102584327006487388651244766454412008599803121)
def q11EdgeS000G032082P00LogP3 : Rat := ((31486698642674789555907545436867953056014740088761022657754703915721 : Rat) / 180248593816107462297493266183074137003122305164953615612772481743710907081)
def q11EdgeS000G032082P00LogP4 : Rat := ((994266568346902211774317959872171083101878614652836497316995229819931085071598399516904161 : Rat) / 1018190827737104444159542882936098438035073185791472064858123293761903711923136917596317719961340641)
def q11EdgeS000G032082P00LogP5 : Rat := ((31396305473337062980544246753652924703356205545136418305123923962164456162686251819838163771368715520834124774201 : Rat) / 5751570870758863505539174022299352186438888375756373582984129438208459693672868301939265602368422691864716971952836924799801)
def q11EdgeS000G032082P00LogP6 : Rat := ((991412191414618434951715128913928850833074585362387300002834157005639342772303904289981401949232168708631377454846176981798610270949841 : Rat) / 32489555572684093297878807330601580161024430264989307244346471659150240260173813999128534828656062545630420209250433068226612540675589233243815940561)
theorem q11EdgeS000G032082P00LogH6_exact : hsum (q11EdgeS000G032082P00LogY ^ 2) 6 0 = q11EdgeS000G032082P00LogH6 := by
  have hBridge1 : q11EdgeS000G032082P00LogY = N3.frac (177700174629) (2376723430181) := rfl
  have hInt2 : (2376723430181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2376723430181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5648814263571338781692761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (177700174629 : Int) * (177700174629 : Int) * (5648814263571338781692761 : Int) = (31577352063177095287641 : Int) * 2376723430181 * 2376723430181 := rfl
  have hBridge6 : (q11EdgeS000G032082P00LogY * q11EdgeS000G032082P00LogY) = N3.frac (31577352063177095287641) (5648814263571338781692761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P00LogY ^ 2) = (q11EdgeS000G032082P00LogY * q11EdgeS000G032082P00LogY) := pow_two q11EdgeS000G032082P00LogY
  have hBridge8 : (q11EdgeS000G032082P00LogY ^ 2) = N3.frac (31577352063177095287641) (5648814263571338781692761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G032082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G032082P00LogH5_exact : hsum (q11EdgeS000G032082P00LogY ^ 2) 5 1 = q11EdgeS000G032082P00LogH5 := by
  have hBridge1 : q11EdgeS000G032082P00LogY = N3.frac (177700174629) (2376723430181) := rfl
  have hInt2 : (2376723430181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2376723430181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5648814263571338781692761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (177700174629 : Int) * (177700174629 : Int) * (5648814263571338781692761 : Int) = (31577352063177095287641 : Int) * 2376723430181 * 2376723430181 := rfl
  have hBridge6 : (q11EdgeS000G032082P00LogY * q11EdgeS000G032082P00LogY) = N3.frac (31577352063177095287641) (5648814263571338781692761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P00LogY ^ 2) = (q11EdgeS000G032082P00LogY * q11EdgeS000G032082P00LogY) := pow_two q11EdgeS000G032082P00LogY
  have hBridge8 : (q11EdgeS000G032082P00LogY ^ 2) = N3.frac (31577352063177095287641) (5648814263571338781692761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G032082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5648814263571338781692761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31577352063177095287641 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5648814263571338781692761 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G032082P00LogY ^ 2) * q11EdgeS000G032082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G032082P00LogY ^ 2) * q11EdgeS000G032082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G032082P00LogY ^ 2) * q11EdgeS000G032082P00LogH6)) = q11EdgeS000G032082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G032082P00LogY ^ 2) 5 0 q11EdgeS000G032082P00LogH6 q11EdgeS000G032082P00LogH5 q11EdgeS000G032082P00LogH6_exact hBridge32
theorem q11EdgeS000G032082P00LogH4_exact : hsum (q11EdgeS000G032082P00LogY ^ 2) 4 2 = q11EdgeS000G032082P00LogH4 := by
  have hBridge1 : q11EdgeS000G032082P00LogY = N3.frac (177700174629) (2376723430181) := rfl
  have hInt2 : (2376723430181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2376723430181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5648814263571338781692761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (177700174629 : Int) * (177700174629 : Int) * (5648814263571338781692761 : Int) = (31577352063177095287641 : Int) * 2376723430181 * 2376723430181 := rfl
  have hBridge6 : (q11EdgeS000G032082P00LogY * q11EdgeS000G032082P00LogY) = N3.frac (31577352063177095287641) (5648814263571338781692761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P00LogY ^ 2) = (q11EdgeS000G032082P00LogY * q11EdgeS000G032082P00LogY) := pow_two q11EdgeS000G032082P00LogY
  have hBridge8 : (q11EdgeS000G032082P00LogY ^ 2) = N3.frac (31577352063177095287641) (5648814263571338781692761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082P00LogH4 = N3.frac (62421153067853320456209140) (559232612093562539387583339) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G032082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5648814263571338781692761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (62136956899284726598620371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31577352063177095287641 : Int) * (1 : Int) * (62136956899284726598620371 : Int) = (31577352063177095287641 : Int) * 5648814263571338781692761 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G032082P00LogY ^ 2) * q11EdgeS000G032082P00LogH5) = N3.frac (31577352063177095287641) (62136956899284726598620371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (62136956899284726598620371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (559232612093562539387583339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 62136956899284726598620371 + (31577352063177095287641 : Int) * 9) * (559232612093562539387583339 : Int) = (62421153067853320456209140 : Int) * 9 * 62136956899284726598620371 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G032082P00LogY ^ 2) * q11EdgeS000G032082P00LogH5)) = N3.frac (62421153067853320456209140) (559232612093562539387583339) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (559232612093562539387583339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (559232612093562539387583339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (62421153067853320456209140 : Int) * 559232612093562539387583339 = (62421153067853320456209140 : Int) * 559232612093562539387583339 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G032082P00LogY ^ 2) * q11EdgeS000G032082P00LogH5)) = q11EdgeS000G032082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G032082P00LogY ^ 2) 4 1 q11EdgeS000G032082P00LogH5 q11EdgeS000G032082P00LogH4 q11EdgeS000G032082P00LogH5_exact hBridge32
theorem q11EdgeS000G032082P00LogH3_exact : hsum (q11EdgeS000G032082P00LogY ^ 2) 3 3 = q11EdgeS000G032082P00LogH3 := by
  have hBridge1 : q11EdgeS000G032082P00LogY = N3.frac (177700174629) (2376723430181) := rfl
  have hInt2 : (2376723430181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2376723430181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5648814263571338781692761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (177700174629 : Int) * (177700174629 : Int) * (5648814263571338781692761 : Int) = (31577352063177095287641 : Int) * 2376723430181 * 2376723430181 := rfl
  have hBridge6 : (q11EdgeS000G032082P00LogY * q11EdgeS000G032082P00LogY) = N3.frac (31577352063177095287641) (5648814263571338781692761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P00LogY ^ 2) = (q11EdgeS000G032082P00LogY * q11EdgeS000G032082P00LogY) := pow_two q11EdgeS000G032082P00LogY
  have hBridge8 : (q11EdgeS000G032082P00LogY ^ 2) = N3.frac (31577352063177095287641) (5648814263571338781692761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082P00LogH3 = N3.frac (352533202103851682387744827151387144741977850353351) (2457000898993179499528926145847016989724662184840317) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G032082P00LogH4 = N3.frac (62421153067853320456209140) (559232612093562539387583339) := rfl
  have hInt19 : (5648814263571338781692761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (559232612093562539387583339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (351000128427597071361275163692430998532094597834331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31577352063177095287641 : Int) * (62421153067853320456209140 : Int) * (351000128427597071361275163692430998532094597834331 : Int) = (219010525179230146638523351279449458554750359860 : Int) * 5648814263571338781692761 * 559232612093562539387583339 := rfl
  have hBridge23 : ((q11EdgeS000G032082P00LogY ^ 2) * q11EdgeS000G032082P00LogH4) = N3.frac (219010525179230146638523351279449458554750359860) (351000128427597071361275163692430998532094597834331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (351000128427597071361275163692430998532094597834331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2457000898993179499528926145847016989724662184840317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 351000128427597071361275163692430998532094597834331 + (219010525179230146638523351279449458554750359860 : Int) * 7) * (2457000898993179499528926145847016989724662184840317 : Int) = (352533202103851682387744827151387144741977850353351 : Int) * 7 * 351000128427597071361275163692430998532094597834331 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G032082P00LogY ^ 2) * q11EdgeS000G032082P00LogH4)) = N3.frac (352533202103851682387744827151387144741977850353351) (2457000898993179499528926145847016989724662184840317) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2457000898993179499528926145847016989724662184840317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2457000898993179499528926145847016989724662184840317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (352533202103851682387744827151387144741977850353351 : Int) * 2457000898993179499528926145847016989724662184840317 = (352533202103851682387744827151387144741977850353351 : Int) * 2457000898993179499528926145847016989724662184840317 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G032082P00LogY ^ 2) * q11EdgeS000G032082P00LogH4)) = q11EdgeS000G032082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G032082P00LogY ^ 2) 3 2 q11EdgeS000G032082P00LogH4 q11EdgeS000G032082P00LogH3 q11EdgeS000G032082P00LogH4_exact hBridge32
theorem q11EdgeS000G032082P00LogH2_exact : hsum (q11EdgeS000G032082P00LogY ^ 2) 2 4 = q11EdgeS000G032082P00LogH2 := by
  have hBridge1 : q11EdgeS000G032082P00LogY = N3.frac (177700174629) (2376723430181) := rfl
  have hInt2 : (2376723430181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2376723430181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5648814263571338781692761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (177700174629 : Int) * (177700174629 : Int) * (5648814263571338781692761 : Int) = (31577352063177095287641 : Int) * 2376723430181 * 2376723430181 := rfl
  have hBridge6 : (q11EdgeS000G032082P00LogY * q11EdgeS000G032082P00LogY) = N3.frac (31577352063177095287641) (5648814263571338781692761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P00LogY ^ 2) = (q11EdgeS000G032082P00LogY * q11EdgeS000G032082P00LogY) := pow_two q11EdgeS000G032082P00LogY
  have hBridge8 : (q11EdgeS000G032082P00LogY ^ 2) = N3.frac (31577352063177095287641) (5648814263571338781692761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082P00LogH2 = N3.frac (13934802049024237041066592792514773012801354790744458020918224547009906020192) (69395708619201372984534907480483542746202087488507142010917405471328699226185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G032082P00LogH3 = N3.frac (352533202103851682387744827151387144741977850353351) (2457000898993179499528926145847016989724662184840317) := rfl
  have hInt19 : (5648814263571338781692761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2457000898993179499528926145847016989724662184840317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13879141723840274596906981496096708549240417497701428402183481094265739845237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31577352063177095287641 : Int) * (352533202103851682387744827151387144741977850353351 : Int) * (13879141723840274596906981496096708549240417497701428402183481094265739845237 : Int) = (11132065036792488831922259283612892712187458608605923746948690548833234991 : Int) * 5648814263571338781692761 * 2457000898993179499528926145847016989724662184840317 := rfl
  have hBridge23 : ((q11EdgeS000G032082P00LogY ^ 2) * q11EdgeS000G032082P00LogH3) = N3.frac (11132065036792488831922259283612892712187458608605923746948690548833234991) (13879141723840274596906981496096708549240417497701428402183481094265739845237) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13879141723840274596906981496096708549240417497701428402183481094265739845237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (69395708619201372984534907480483542746202087488507142010917405471328699226185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13879141723840274596906981496096708549240417497701428402183481094265739845237 + (11132065036792488831922259283612892712187458608605923746948690548833234991 : Int) * 5) * (69395708619201372984534907480483542746202087488507142010917405471328699226185 : Int) = (13934802049024237041066592792514773012801354790744458020918224547009906020192 : Int) * 5 * 13879141723840274596906981496096708549240417497701428402183481094265739845237 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G032082P00LogY ^ 2) * q11EdgeS000G032082P00LogH3)) = N3.frac (13934802049024237041066592792514773012801354790744458020918224547009906020192) (69395708619201372984534907480483542746202087488507142010917405471328699226185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (69395708619201372984534907480483542746202087488507142010917405471328699226185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (69395708619201372984534907480483542746202087488507142010917405471328699226185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13934802049024237041066592792514773012801354790744458020918224547009906020192 : Int) * 69395708619201372984534907480483542746202087488507142010917405471328699226185 = (13934802049024237041066592792514773012801354790744458020918224547009906020192 : Int) * 69395708619201372984534907480483542746202087488507142010917405471328699226185 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G032082P00LogY ^ 2) * q11EdgeS000G032082P00LogH3)) = q11EdgeS000G032082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G032082P00LogY ^ 2) 2 3 q11EdgeS000G032082P00LogH3 q11EdgeS000G032082P00LogH2 q11EdgeS000G032082P00LogH3_exact hBridge32
theorem q11EdgeS000G032082P00LogH1_exact : hsum (q11EdgeS000G032082P00LogY ^ 2) 1 5 = q11EdgeS000G032082P00LogH1 := by
  have hBridge1 : q11EdgeS000G032082P00LogY = N3.frac (177700174629) (2376723430181) := rfl
  have hInt2 : (2376723430181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2376723430181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5648814263571338781692761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (177700174629 : Int) * (177700174629 : Int) * (5648814263571338781692761 : Int) = (31577352063177095287641 : Int) * 2376723430181 * 2376723430181 := rfl
  have hBridge6 : (q11EdgeS000G032082P00LogY * q11EdgeS000G032082P00LogY) = N3.frac (31577352063177095287641) (5648814263571338781692761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P00LogY ^ 2) = (q11EdgeS000G032082P00LogY * q11EdgeS000G032082P00LogY) := pow_two q11EdgeS000G032082P00LogY
  have hBridge8 : (q11EdgeS000G032082P00LogY ^ 2) = N3.frac (31577352063177095287641) (5648814263571338781692761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082P00LogH1 = N3.frac (393323541129483370720752462529635695304104533951524204945061029232967614067165426425849977024498288001) (1176010406036355633004272029791193695930509529589150234911132404294998787271223139823746966555348440355) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G032082P00LogH2 = N3.frac (13934802049024237041066592792514773012801354790744458020918224547009906020192) (69395708619201372984534907480483542746202087488507142010917405471328699226185) := rfl
  have hInt19 : (5648814263571338781692761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (69395708619201372984534907480483542746202087488507142010917405471328699226185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (392003468678785211001424009930397898643503176529716744970377468098332929090407713274582322185116146785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31577352063177095287641 : Int) * (13934802049024237041066592792514773012801354790744458020918224547009906020192 : Int) * (392003468678785211001424009930397898643503176529716744970377468098332929090407713274582322185116146785 : Int) = (440024150232719906442817533079265553533785807269153324894520378211561658919237717089218279794047072 : Int) * 5648814263571338781692761 * 69395708619201372984534907480483542746202087488507142010917405471328699226185 := rfl
  have hBridge23 : ((q11EdgeS000G032082P00LogY ^ 2) * q11EdgeS000G032082P00LogH2) = N3.frac (440024150232719906442817533079265553533785807269153324894520378211561658919237717089218279794047072) (392003468678785211001424009930397898643503176529716744970377468098332929090407713274582322185116146785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (392003468678785211001424009930397898643503176529716744970377468098332929090407713274582322185116146785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1176010406036355633004272029791193695930509529589150234911132404294998787271223139823746966555348440355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 392003468678785211001424009930397898643503176529716744970377468098332929090407713274582322185116146785 + (440024150232719906442817533079265553533785807269153324894520378211561658919237717089218279794047072 : Int) * 3) * (1176010406036355633004272029791193695930509529589150234911132404294998787271223139823746966555348440355 : Int) = (393323541129483370720752462529635695304104533951524204945061029232967614067165426425849977024498288001 : Int) * 3 * 392003468678785211001424009930397898643503176529716744970377468098332929090407713274582322185116146785 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G032082P00LogY ^ 2) * q11EdgeS000G032082P00LogH2)) = N3.frac (393323541129483370720752462529635695304104533951524204945061029232967614067165426425849977024498288001) (1176010406036355633004272029791193695930509529589150234911132404294998787271223139823746966555348440355) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1176010406036355633004272029791193695930509529589150234911132404294998787271223139823746966555348440355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1176010406036355633004272029791193695930509529589150234911132404294998787271223139823746966555348440355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (393323541129483370720752462529635695304104533951524204945061029232967614067165426425849977024498288001 : Int) * 1176010406036355633004272029791193695930509529589150234911132404294998787271223139823746966555348440355 = (393323541129483370720752462529635695304104533951524204945061029232967614067165426425849977024498288001 : Int) * 1176010406036355633004272029791193695930509529589150234911132404294998787271223139823746966555348440355 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G032082P00LogY ^ 2) * q11EdgeS000G032082P00LogH2)) = q11EdgeS000G032082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G032082P00LogY ^ 2) 1 4 q11EdgeS000G032082P00LogH2 q11EdgeS000G032082P00LogH1 q11EdgeS000G032082P00LogH2_exact hBridge32
theorem q11EdgeS000G032082P00LogH0_exact : hsum (q11EdgeS000G032082P00LogY ^ 2) 0 6 = q11EdgeS000G032082P00LogH0 := by
  have hBridge1 : q11EdgeS000G032082P00LogY = N3.frac (177700174629) (2376723430181) := rfl
  have hInt2 : (2376723430181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2376723430181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5648814263571338781692761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (177700174629 : Int) * (177700174629 : Int) * (5648814263571338781692761 : Int) = (31577352063177095287641 : Int) * 2376723430181 * 2376723430181 := rfl
  have hBridge6 : (q11EdgeS000G032082P00LogY * q11EdgeS000G032082P00LogY) = N3.frac (31577352063177095287641) (5648814263571338781692761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P00LogY ^ 2) = (q11EdgeS000G032082P00LogY * q11EdgeS000G032082P00LogY) := pow_two q11EdgeS000G032082P00LogY
  have hBridge8 : (q11EdgeS000G032082P00LogY ^ 2) = N3.frac (31577352063177095287641) (5648814263571338781692761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082P00LogH0 = N3.frac (2218494823886489520569983814958962605051168407874700042055697978751102206268471064882591873787712556348045171622402299099221932) (2214354785242162449632581998585250591778972024666203829448889833710256982064054296246617256911842736367916034201842216047923385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G032082P00LogH1 = N3.frac (393323541129483370720752462529635695304104533951524204945061029232967614067165426425849977024498288001) (1176010406036355633004272029791193695930509529589150234911132404294998787271223139823746966555348440355) := rfl
  have hInt19 : (5648814263571338781692761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1176010406036355633004272029791193695930509529589150234911132404294998787271223139823746966555348440355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2214354785242162449632581998585250591778972024666203829448889833710256982064054296246617256911842736367916034201842216047923385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31577352063177095287641 : Int) * (393323541129483370720752462529635695304104533951524204945061029232967614067165426425849977024498288001 : Int) * (2214354785242162449632581998585250591778972024666203829448889833710256982064054296246617256911842736367916034201842216047923385 : Int) = (4140038644327070937401816373712013272196383208496212606808145040845224204416768635974616875869819980129137420560083051298547 : Int) * 5648814263571338781692761 * 1176010406036355633004272029791193695930509529589150234911132404294998787271223139823746966555348440355 := rfl
  have hBridge23 : ((q11EdgeS000G032082P00LogY ^ 2) * q11EdgeS000G032082P00LogH1) = N3.frac (4140038644327070937401816373712013272196383208496212606808145040845224204416768635974616875869819980129137420560083051298547) (2214354785242162449632581998585250591778972024666203829448889833710256982064054296246617256911842736367916034201842216047923385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2214354785242162449632581998585250591778972024666203829448889833710256982064054296246617256911842736367916034201842216047923385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2214354785242162449632581998585250591778972024666203829448889833710256982064054296246617256911842736367916034201842216047923385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2214354785242162449632581998585250591778972024666203829448889833710256982064054296246617256911842736367916034201842216047923385 + (4140038644327070937401816373712013272196383208496212606808145040845224204416768635974616875869819980129137420560083051298547 : Int) * 1) * (2214354785242162449632581998585250591778972024666203829448889833710256982064054296246617256911842736367916034201842216047923385 : Int) = (2218494823886489520569983814958962605051168407874700042055697978751102206268471064882591873787712556348045171622402299099221932 : Int) * 1 * 2214354785242162449632581998585250591778972024666203829448889833710256982064054296246617256911842736367916034201842216047923385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G032082P00LogY ^ 2) * q11EdgeS000G032082P00LogH1)) = N3.frac (2218494823886489520569983814958962605051168407874700042055697978751102206268471064882591873787712556348045171622402299099221932) (2214354785242162449632581998585250591778972024666203829448889833710256982064054296246617256911842736367916034201842216047923385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2214354785242162449632581998585250591778972024666203829448889833710256982064054296246617256911842736367916034201842216047923385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2214354785242162449632581998585250591778972024666203829448889833710256982064054296246617256911842736367916034201842216047923385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2218494823886489520569983814958962605051168407874700042055697978751102206268471064882591873787712556348045171622402299099221932 : Int) * 2214354785242162449632581998585250591778972024666203829448889833710256982064054296246617256911842736367916034201842216047923385 = (2218494823886489520569983814958962605051168407874700042055697978751102206268471064882591873787712556348045171622402299099221932 : Int) * 2214354785242162449632581998585250591778972024666203829448889833710256982064054296246617256911842736367916034201842216047923385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G032082P00LogY ^ 2) * q11EdgeS000G032082P00LogH1)) = q11EdgeS000G032082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G032082P00LogY ^ 2) 0 5 q11EdgeS000G032082P00LogH1 q11EdgeS000G032082P00LogH0 q11EdgeS000G032082P00LogH1_exact hBridge32
theorem q11EdgeS000G032082P00LogP0_exact : (q11EdgeS000G032082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G032082P00LogP0 := by
  have hBridge1 : q11EdgeS000G032082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G032082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G032082P00LogP1_exact : (q11EdgeS000G032082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G032082P00LogP1 := by
  have hBridge1 : q11EdgeS000G032082P00LogP1 = N3.frac (31577352063177095287641) (5648814263571338781692761) := rfl
  have hBridge2 : q11EdgeS000G032082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G032082P00LogY = N3.frac (177700174629) (2376723430181) := rfl
  have hInt4 : (2376723430181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2376723430181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5648814263571338781692761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (177700174629 : Int) * (177700174629 : Int) * (5648814263571338781692761 : Int) = (31577352063177095287641 : Int) * 2376723430181 * 2376723430181 := rfl
  have hBridge8 : (q11EdgeS000G032082P00LogY * q11EdgeS000G032082P00LogY) = N3.frac (31577352063177095287641) (5648814263571338781692761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082P00LogY ^ 2) = (q11EdgeS000G032082P00LogY * q11EdgeS000G032082P00LogY) := pow_two q11EdgeS000G032082P00LogY
  have hBridge10 : (q11EdgeS000G032082P00LogY ^ 2) = N3.frac (31577352063177095287641) (5648814263571338781692761) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5648814263571338781692761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5648814263571338781692761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (31577352063177095287641 : Int) * (5648814263571338781692761 : Int) = (31577352063177095287641 : Int) * 1 * 5648814263571338781692761 := rfl
  have hBridge15 : (q11EdgeS000G032082P00LogP0 * (q11EdgeS000G032082P00LogY ^ 2)) = N3.frac (31577352063177095287641) (5648814263571338781692761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5648814263571338781692761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5648814263571338781692761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31577352063177095287641 : Int) * 5648814263571338781692761 = (31577352063177095287641 : Int) * 5648814263571338781692761 := rfl
  have hBridge19 : (q11EdgeS000G032082P00LogP0 * (q11EdgeS000G032082P00LogY ^ 2)) = q11EdgeS000G032082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082P00LogY ^ 2) 0 q11EdgeS000G032082P00LogP0 q11EdgeS000G032082P00LogP1 q11EdgeS000G032082P00LogP0_exact hBridge19
theorem q11EdgeS000G032082P00LogP2_exact : (q11EdgeS000G032082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G032082P00LogP2 := by
  have hBridge1 : q11EdgeS000G032082P00LogP2 = N3.frac (997129163321834756462107582247670648527344881) (31909102584327006487388651244766454412008599803121) := rfl
  have hBridge2 : q11EdgeS000G032082P00LogP1 = N3.frac (31577352063177095287641) (5648814263571338781692761) := rfl
  have hBridge3 : q11EdgeS000G032082P00LogY = N3.frac (177700174629) (2376723430181) := rfl
  have hInt4 : (2376723430181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2376723430181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5648814263571338781692761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (177700174629 : Int) * (177700174629 : Int) * (5648814263571338781692761 : Int) = (31577352063177095287641 : Int) * 2376723430181 * 2376723430181 := rfl
  have hBridge8 : (q11EdgeS000G032082P00LogY * q11EdgeS000G032082P00LogY) = N3.frac (31577352063177095287641) (5648814263571338781692761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082P00LogY ^ 2) = (q11EdgeS000G032082P00LogY * q11EdgeS000G032082P00LogY) := pow_two q11EdgeS000G032082P00LogY
  have hBridge10 : (q11EdgeS000G032082P00LogY ^ 2) = N3.frac (31577352063177095287641) (5648814263571338781692761) := hBridge9.trans hBridge8
  have hInt11 : (5648814263571338781692761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5648814263571338781692761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (31909102584327006487388651244766454412008599803121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31577352063177095287641 : Int) * (31577352063177095287641 : Int) * (31909102584327006487388651244766454412008599803121 : Int) = (997129163321834756462107582247670648527344881 : Int) * 5648814263571338781692761 * 5648814263571338781692761 := rfl
  have hBridge15 : (q11EdgeS000G032082P00LogP1 * (q11EdgeS000G032082P00LogY ^ 2)) = N3.frac (997129163321834756462107582247670648527344881) (31909102584327006487388651244766454412008599803121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (31909102584327006487388651244766454412008599803121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (31909102584327006487388651244766454412008599803121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (997129163321834756462107582247670648527344881 : Int) * 31909102584327006487388651244766454412008599803121 = (997129163321834756462107582247670648527344881 : Int) * 31909102584327006487388651244766454412008599803121 := rfl
  have hBridge19 : (q11EdgeS000G032082P00LogP1 * (q11EdgeS000G032082P00LogY ^ 2)) = q11EdgeS000G032082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082P00LogY ^ 2) 1 q11EdgeS000G032082P00LogP1 q11EdgeS000G032082P00LogP2 q11EdgeS000G032082P00LogP1_exact hBridge19
theorem q11EdgeS000G032082P00LogP3_exact : (q11EdgeS000G032082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G032082P00LogP3 := by
  have hBridge1 : q11EdgeS000G032082P00LogP3 = N3.frac (31486698642674789555907545436867953056014740088761022657754703915721) (180248593816107462297493266183074137003122305164953615612772481743710907081) := rfl
  have hBridge2 : q11EdgeS000G032082P00LogP2 = N3.frac (997129163321834756462107582247670648527344881) (31909102584327006487388651244766454412008599803121) := rfl
  have hBridge3 : q11EdgeS000G032082P00LogY = N3.frac (177700174629) (2376723430181) := rfl
  have hInt4 : (2376723430181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2376723430181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5648814263571338781692761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (177700174629 : Int) * (177700174629 : Int) * (5648814263571338781692761 : Int) = (31577352063177095287641 : Int) * 2376723430181 * 2376723430181 := rfl
  have hBridge8 : (q11EdgeS000G032082P00LogY * q11EdgeS000G032082P00LogY) = N3.frac (31577352063177095287641) (5648814263571338781692761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082P00LogY ^ 2) = (q11EdgeS000G032082P00LogY * q11EdgeS000G032082P00LogY) := pow_two q11EdgeS000G032082P00LogY
  have hBridge10 : (q11EdgeS000G032082P00LogY ^ 2) = N3.frac (31577352063177095287641) (5648814263571338781692761) := hBridge9.trans hBridge8
  have hInt11 : (31909102584327006487388651244766454412008599803121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5648814263571338781692761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (180248593816107462297493266183074137003122305164953615612772481743710907081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (997129163321834756462107582247670648527344881 : Int) * (31577352063177095287641 : Int) * (180248593816107462297493266183074137003122305164953615612772481743710907081 : Int) = (31486698642674789555907545436867953056014740088761022657754703915721 : Int) * 31909102584327006487388651244766454412008599803121 * 5648814263571338781692761 := rfl
  have hBridge15 : (q11EdgeS000G032082P00LogP2 * (q11EdgeS000G032082P00LogY ^ 2)) = N3.frac (31486698642674789555907545436867953056014740088761022657754703915721) (180248593816107462297493266183074137003122305164953615612772481743710907081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (180248593816107462297493266183074137003122305164953615612772481743710907081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (180248593816107462297493266183074137003122305164953615612772481743710907081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31486698642674789555907545436867953056014740088761022657754703915721 : Int) * 180248593816107462297493266183074137003122305164953615612772481743710907081 = (31486698642674789555907545436867953056014740088761022657754703915721 : Int) * 180248593816107462297493266183074137003122305164953615612772481743710907081 := rfl
  have hBridge19 : (q11EdgeS000G032082P00LogP2 * (q11EdgeS000G032082P00LogY ^ 2)) = q11EdgeS000G032082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082P00LogY ^ 2) 2 q11EdgeS000G032082P00LogP2 q11EdgeS000G032082P00LogP3 q11EdgeS000G032082P00LogP2_exact hBridge19
theorem q11EdgeS000G032082P00LogP4_exact : (q11EdgeS000G032082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G032082P00LogP4 := by
  have hBridge1 : q11EdgeS000G032082P00LogP4 = N3.frac (994266568346902211774317959872171083101878614652836497316995229819931085071598399516904161) (1018190827737104444159542882936098438035073185791472064858123293761903711923136917596317719961340641) := rfl
  have hBridge2 : q11EdgeS000G032082P00LogP3 = N3.frac (31486698642674789555907545436867953056014740088761022657754703915721) (180248593816107462297493266183074137003122305164953615612772481743710907081) := rfl
  have hBridge3 : q11EdgeS000G032082P00LogY = N3.frac (177700174629) (2376723430181) := rfl
  have hInt4 : (2376723430181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2376723430181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5648814263571338781692761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (177700174629 : Int) * (177700174629 : Int) * (5648814263571338781692761 : Int) = (31577352063177095287641 : Int) * 2376723430181 * 2376723430181 := rfl
  have hBridge8 : (q11EdgeS000G032082P00LogY * q11EdgeS000G032082P00LogY) = N3.frac (31577352063177095287641) (5648814263571338781692761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082P00LogY ^ 2) = (q11EdgeS000G032082P00LogY * q11EdgeS000G032082P00LogY) := pow_two q11EdgeS000G032082P00LogY
  have hBridge10 : (q11EdgeS000G032082P00LogY ^ 2) = N3.frac (31577352063177095287641) (5648814263571338781692761) := hBridge9.trans hBridge8
  have hInt11 : (180248593816107462297493266183074137003122305164953615612772481743710907081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5648814263571338781692761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1018190827737104444159542882936098438035073185791472064858123293761903711923136917596317719961340641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31486698642674789555907545436867953056014740088761022657754703915721 : Int) * (31577352063177095287641 : Int) * (1018190827737104444159542882936098438035073185791472064858123293761903711923136917596317719961340641 : Int) = (994266568346902211774317959872171083101878614652836497316995229819931085071598399516904161 : Int) * 180248593816107462297493266183074137003122305164953615612772481743710907081 * 5648814263571338781692761 := rfl
  have hBridge15 : (q11EdgeS000G032082P00LogP3 * (q11EdgeS000G032082P00LogY ^ 2)) = N3.frac (994266568346902211774317959872171083101878614652836497316995229819931085071598399516904161) (1018190827737104444159542882936098438035073185791472064858123293761903711923136917596317719961340641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1018190827737104444159542882936098438035073185791472064858123293761903711923136917596317719961340641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1018190827737104444159542882936098438035073185791472064858123293761903711923136917596317719961340641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (994266568346902211774317959872171083101878614652836497316995229819931085071598399516904161 : Int) * 1018190827737104444159542882936098438035073185791472064858123293761903711923136917596317719961340641 = (994266568346902211774317959872171083101878614652836497316995229819931085071598399516904161 : Int) * 1018190827737104444159542882936098438035073185791472064858123293761903711923136917596317719961340641 := rfl
  have hBridge19 : (q11EdgeS000G032082P00LogP3 * (q11EdgeS000G032082P00LogY ^ 2)) = q11EdgeS000G032082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082P00LogY ^ 2) 3 q11EdgeS000G032082P00LogP3 q11EdgeS000G032082P00LogP4 q11EdgeS000G032082P00LogP3_exact hBridge19
theorem q11EdgeS000G032082P00LogP5_exact : (q11EdgeS000G032082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G032082P00LogP5 := by
  have hBridge1 : q11EdgeS000G032082P00LogP5 = N3.frac (31396305473337062980544246753652924703356205545136418305123923962164456162686251819838163771368715520834124774201) (5751570870758863505539174022299352186438888375756373582984129438208459693672868301939265602368422691864716971952836924799801) := rfl
  have hBridge2 : q11EdgeS000G032082P00LogP4 = N3.frac (994266568346902211774317959872171083101878614652836497316995229819931085071598399516904161) (1018190827737104444159542882936098438035073185791472064858123293761903711923136917596317719961340641) := rfl
  have hBridge3 : q11EdgeS000G032082P00LogY = N3.frac (177700174629) (2376723430181) := rfl
  have hInt4 : (2376723430181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2376723430181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5648814263571338781692761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (177700174629 : Int) * (177700174629 : Int) * (5648814263571338781692761 : Int) = (31577352063177095287641 : Int) * 2376723430181 * 2376723430181 := rfl
  have hBridge8 : (q11EdgeS000G032082P00LogY * q11EdgeS000G032082P00LogY) = N3.frac (31577352063177095287641) (5648814263571338781692761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082P00LogY ^ 2) = (q11EdgeS000G032082P00LogY * q11EdgeS000G032082P00LogY) := pow_two q11EdgeS000G032082P00LogY
  have hBridge10 : (q11EdgeS000G032082P00LogY ^ 2) = N3.frac (31577352063177095287641) (5648814263571338781692761) := hBridge9.trans hBridge8
  have hInt11 : (1018190827737104444159542882936098438035073185791472064858123293761903711923136917596317719961340641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5648814263571338781692761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5751570870758863505539174022299352186438888375756373582984129438208459693672868301939265602368422691864716971952836924799801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (994266568346902211774317959872171083101878614652836497316995229819931085071598399516904161 : Int) * (31577352063177095287641 : Int) * (5751570870758863505539174022299352186438888375756373582984129438208459693672868301939265602368422691864716971952836924799801 : Int) = (31396305473337062980544246753652924703356205545136418305123923962164456162686251819838163771368715520834124774201 : Int) * 1018190827737104444159542882936098438035073185791472064858123293761903711923136917596317719961340641 * 5648814263571338781692761 := rfl
  have hBridge15 : (q11EdgeS000G032082P00LogP4 * (q11EdgeS000G032082P00LogY ^ 2)) = N3.frac (31396305473337062980544246753652924703356205545136418305123923962164456162686251819838163771368715520834124774201) (5751570870758863505539174022299352186438888375756373582984129438208459693672868301939265602368422691864716971952836924799801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5751570870758863505539174022299352186438888375756373582984129438208459693672868301939265602368422691864716971952836924799801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5751570870758863505539174022299352186438888375756373582984129438208459693672868301939265602368422691864716971952836924799801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31396305473337062980544246753652924703356205545136418305123923962164456162686251819838163771368715520834124774201 : Int) * 5751570870758863505539174022299352186438888375756373582984129438208459693672868301939265602368422691864716971952836924799801 = (31396305473337062980544246753652924703356205545136418305123923962164456162686251819838163771368715520834124774201 : Int) * 5751570870758863505539174022299352186438888375756373582984129438208459693672868301939265602368422691864716971952836924799801 := rfl
  have hBridge19 : (q11EdgeS000G032082P00LogP4 * (q11EdgeS000G032082P00LogY ^ 2)) = q11EdgeS000G032082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082P00LogY ^ 2) 4 q11EdgeS000G032082P00LogP4 q11EdgeS000G032082P00LogP5 q11EdgeS000G032082P00LogP4_exact hBridge19
theorem q11EdgeS000G032082P00LogP6_exact : (q11EdgeS000G032082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G032082P00LogP6 := by
  have hBridge1 : q11EdgeS000G032082P00LogP6 = N3.frac (991412191414618434951715128913928850833074585362387300002834157005639342772303904289981401949232168708631377454846176981798610270949841) (32489555572684093297878807330601580161024430264989307244346471659150240260173813999128534828656062545630420209250433068226612540675589233243815940561) := rfl
  have hBridge2 : q11EdgeS000G032082P00LogP5 = N3.frac (31396305473337062980544246753652924703356205545136418305123923962164456162686251819838163771368715520834124774201) (5751570870758863505539174022299352186438888375756373582984129438208459693672868301939265602368422691864716971952836924799801) := rfl
  have hBridge3 : q11EdgeS000G032082P00LogY = N3.frac (177700174629) (2376723430181) := rfl
  have hInt4 : (2376723430181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2376723430181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5648814263571338781692761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (177700174629 : Int) * (177700174629 : Int) * (5648814263571338781692761 : Int) = (31577352063177095287641 : Int) * 2376723430181 * 2376723430181 := rfl
  have hBridge8 : (q11EdgeS000G032082P00LogY * q11EdgeS000G032082P00LogY) = N3.frac (31577352063177095287641) (5648814263571338781692761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082P00LogY ^ 2) = (q11EdgeS000G032082P00LogY * q11EdgeS000G032082P00LogY) := pow_two q11EdgeS000G032082P00LogY
  have hBridge10 : (q11EdgeS000G032082P00LogY ^ 2) = N3.frac (31577352063177095287641) (5648814263571338781692761) := hBridge9.trans hBridge8
  have hInt11 : (5751570870758863505539174022299352186438888375756373582984129438208459693672868301939265602368422691864716971952836924799801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5648814263571338781692761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32489555572684093297878807330601580161024430264989307244346471659150240260173813999128534828656062545630420209250433068226612540675589233243815940561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31396305473337062980544246753652924703356205545136418305123923962164456162686251819838163771368715520834124774201 : Int) * (31577352063177095287641 : Int) * (32489555572684093297878807330601580161024430264989307244346471659150240260173813999128534828656062545630420209250433068226612540675589233243815940561 : Int) = (991412191414618434951715128913928850833074585362387300002834157005639342772303904289981401949232168708631377454846176981798610270949841 : Int) * 5751570870758863505539174022299352186438888375756373582984129438208459693672868301939265602368422691864716971952836924799801 * 5648814263571338781692761 := rfl
  have hBridge15 : (q11EdgeS000G032082P00LogP5 * (q11EdgeS000G032082P00LogY ^ 2)) = N3.frac (991412191414618434951715128913928850833074585362387300002834157005639342772303904289981401949232168708631377454846176981798610270949841) (32489555572684093297878807330601580161024430264989307244346471659150240260173813999128534828656062545630420209250433068226612540675589233243815940561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32489555572684093297878807330601580161024430264989307244346471659150240260173813999128534828656062545630420209250433068226612540675589233243815940561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (32489555572684093297878807330601580161024430264989307244346471659150240260173813999128534828656062545630420209250433068226612540675589233243815940561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (991412191414618434951715128913928850833074585362387300002834157005639342772303904289981401949232168708631377454846176981798610270949841 : Int) * 32489555572684093297878807330601580161024430264989307244346471659150240260173813999128534828656062545630420209250433068226612540675589233243815940561 = (991412191414618434951715128913928850833074585362387300002834157005639342772303904289981401949232168708631377454846176981798610270949841 : Int) * 32489555572684093297878807330601580161024430264989307244346471659150240260173813999128534828656062545630420209250433068226612540675589233243815940561 := rfl
  have hBridge19 : (q11EdgeS000G032082P00LogP5 * (q11EdgeS000G032082P00LogY ^ 2)) = q11EdgeS000G032082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082P00LogY ^ 2) 5 q11EdgeS000G032082P00LogP5 q11EdgeS000G032082P00LogP6 q11EdgeS000G032082P00LogP5_exact hBridge19
def q11EdgeS000G032082P00LogPositive : QI := ⟨((1688968252717 : Rat) / 1099511627776), ((1688968252719 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G032082P00LogPositive_exact : logPos q11EdgeS000G032082P00LogArgument q11EdgeS000G032082P00LogK = q11EdgeS000G032082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G032082P00LogArgument q11EdgeS000G032082P00LogK q11EdgeS000G032082P00LogDown q11EdgeS000G032082P00LogUp q11EdgeS000G032082P00LogY q11EdgeS000G032082P00LogH0 q11EdgeS000G032082P00LogP6 q11EdgeS000G032082P00LogPositive
    q11EdgeS000G032082P00LogDown_exact q11EdgeS000G032082P00LogUp_exact q11EdgeS000G032082P00LogY_exact q11EdgeS000G032082P00LogH0_exact q11EdgeS000G032082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G032082P00LogDown = N3.frac (1277211802405) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G032082P00LogUp = N3.frac (638605901203) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G032082P00LogY = N3.frac (177700174629) (2376723430181) := rfl
  have hBridge7 : q11EdgeS000G032082P00LogH0 = N3.frac (2218494823886489520569983814958962605051168407874700042055697978751102206268471064882591873787712556348045171622402299099221932) (2214354785242162449632581998585250591778972024666203829448889833710256982064054296246617256911842736367916034201842216047923385) := rfl
  have hBridge8 : q11EdgeS000G032082P00LogP6 = N3.frac (991412191414618434951715128913928850833074585362387300002834157005639342772303904289981401949232168708631377454846176981798610270949841) (32489555572684093297878807330601580161024430264989307244346471659150240260173813999128534828656062545630420209250433068226612540675589233243815940561) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1277211802405 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1277211802404 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G032082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2376723430181 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2376723430180 rfl
  have hInt15 : (0 : Int) * 2376723430181 ≤ (177700174629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 177700174629 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G032082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2376723430181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2214354785242162449632581998585250591778972024666203829448889833710256982064054296246617256911842736367916034201842216047923385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (5262908900818463934036783930817289275646378549450698507071483348398220660494284120435090120365343799501982674042792546234754953079084682685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (177700174629 : Int) * (2218494823886489520569983814958962605051168407874700042055697978751102206268471064882591873787712556348045171622402299099221932 : Int) * (5262908900818463934036783930817289275646378549450698507071483348398220660494284120435090120365343799501982674042792546234754953079084682685 : Int) = (394226917618161788279064611533911277386273383559822096224291174968553193380134486686470165354212848937503629500081163798422826714426763228 : Int) * 2376723430181 * 2214354785242162449632581998585250591778972024666203829448889833710256982064054296246617256911842736367916034201842216047923385 := rfl
  have hBridge21 : (q11EdgeS000G032082P00LogY * q11EdgeS000G032082P00LogH0) = N3.frac (394226917618161788279064611533911277386273383559822096224291174968553193380134486686470165354212848937503629500081163798422826714426763228) (5262908900818463934036783930817289275646378549450698507071483348398220660494284120435090120365343799501982674042792546234754953079084682685) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (5262908900818463934036783930817289275646378549450698507071483348398220660494284120435090120365343799501982674042792546234754953079084682685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5262908900818463934036783930817289275646378549450698507071483348398220660494284120435090120365343799501982674042792546234754953079084682685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (394226917618161788279064611533911277386273383559822096224291174968553193380134486686470165354212848937503629500081163798422826714426763228 : Int) * (5262908900818463934036783930817289275646378549450698507071483348398220660494284120435090120365343799501982674042792546234754953079084682685 : Int) = (788453835236323576558129223067822554772546767119644192448582349937106386760268973372940330708425697875007259000162327596845653428853526456 : Int) * 1 * 5262908900818463934036783930817289275646378549450698507071483348398220660494284120435090120365343799501982674042792546234754953079084682685 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G032082P00LogY * q11EdgeS000G032082P00LogH0)) = N3.frac (788453835236323576558129223067822554772546767119644192448582349937106386760268973372940330708425697875007259000162327596845653428853526456) (5262908900818463934036783930817289275646378549450698507071483348398220660494284120435090120365343799501982674042792546234754953079084682685) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2376723430181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (32489555572684093297878807330601580161024430264989307244346471659150240260173813999128534828656062545630420209250433068226612540675589233243815940561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (77218687965765962088030351570012595690568822222346617105070058841360061286790593091282248642680164067732011152830113068775306960304517829568593899755946729471541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (177700174629 : Int) * (991412191414618434951715128913928850833074585362387300002834157005639342772303904289981401949232168708631377454846176981798610270949841 : Int) * (77218687965765962088030351570012595690568822222346617105070058841360061286790593091282248642680164067732011152830113068775306960304517829568593899755946729471541 : Int) = (176174119543697270434322455591066403903518645947877990458835441894828114948431192776988197381540797371988185193314979211998653199657299751399783989 : Int) * 2376723430181 * 32489555572684093297878807330601580161024430264989307244346471659150240260173813999128534828656062545630420209250433068226612540675589233243815940561 := rfl
  have hBridge31 : (q11EdgeS000G032082P00LogY * q11EdgeS000G032082P00LogP6) = N3.frac (176174119543697270434322455591066403903518645947877990458835441894828114948431192776988197381540797371988185193314979211998653199657299751399783989) (77218687965765962088030351570012595690568822222346617105070058841360061286790593091282248642680164067732011152830113068775306960304517829568593899755946729471541) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2376723430181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2376723430181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5648814263571338781692761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (177700174629 : Int) * (177700174629 : Int) * (5648814263571338781692761 : Int) = (31577352063177095287641 : Int) * 2376723430181 * 2376723430181 := rfl
  have hBridge36 : (q11EdgeS000G032082P00LogY * q11EdgeS000G032082P00LogY) = N3.frac (31577352063177095287641) (5648814263571338781692761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G032082P00LogY ^ 2) = (q11EdgeS000G032082P00LogY * q11EdgeS000G032082P00LogY) := pow_two q11EdgeS000G032082P00LogY
  have hBridge38 : (q11EdgeS000G032082P00LogY ^ 2) = N3.frac (31577352063177095287641) (5648814263571338781692761) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5648814263571338781692761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5648814263571338781692761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5648814263571338781692761 - (31577352063177095287641 : Int) * 1) * (5648814263571338781692761 : Int) = (5617236911508161686405120 : Int) * 1 * 5648814263571338781692761 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G032082P00LogY ^ 2)) = N3.frac (5617236911508161686405120) (5648814263571338781692761) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (77218687965765962088030351570012595690568822222346617105070058841360061286790593091282248642680164067732011152830113068775306960304517829568593899755946729471541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5648814263571338781692761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (76787028933980058137740568816801165541257386892903857463603877883971305716568978727711827973273789163025922714292564779906900547602622666901420977445151671582720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5617236911508161686405120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (176174119543697270434322455591066403903518645947877990458835441894828114948431192776988197381540797371988185193314979211998653199657299751399783989 : Int) * 5648814263571338781692761 * (76787028933980058137740568816801165541257386892903857463603877883971305716568978727711827973273789163025922714292564779906900547602622666901420977445151671582720 : Int) = (176174119543697270434322455591066403903518645947877990458835441894828114948431192776988197381540797371988185193314979211998653199657299751399783989 : Int) * 77218687965765962088030351570012595690568822222346617105070058841360061286790593091282248642680164067732011152830113068775306960304517829568593899755946729471541 * (5617236911508161686405120 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G032082P00LogY * q11EdgeS000G032082P00LogP6) / ((1 : Rat) - (q11EdgeS000G032082P00LogY ^ 2))) = N3.frac (176174119543697270434322455591066403903518645947877990458835441894828114948431192776988197381540797371988185193314979211998653199657299751399783989) (76787028933980058137740568816801165541257386892903857463603877883971305716568978727711827973273789163025922714292564779906900547602622666901420977445151671582720) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (76787028933980058137740568816801165541257386892903857463603877883971305716568978727711827973273789163025922714292564779906900547602622666901420977445151671582720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (38393514466990029068870284408400582770628693446451928731801938941985652858284489363855913986636894581512961357146282389953450273801311333450710488722575835791360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (176174119543697270434322455591066403903518645947877990458835441894828114948431192776988197381540797371988185193314979211998653199657299751399783989 : Int) * (38393514466990029068870284408400582770628693446451928731801938941985652858284489363855913986636894581512961357146282389953450273801311333450710488722575835791360 : Int) = (176174119543697270434322455591066403903518645947877990458835441894828114948431192776988197381540797371988185193314979211998653199657299751399783989 : Int) * 1 * 76787028933980058137740568816801165541257386892903857463603877883971305716568978727711827973273789163025922714292564779906900547602622666901420977445151671582720 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G032082P00LogY * q11EdgeS000G032082P00LogP6) / ((1 : Rat) - (q11EdgeS000G032082P00LogY ^ 2)))) = N3.frac (176174119543697270434322455591066403903518645947877990458835441894828114948431192776988197381540797371988185193314979211998653199657299751399783989) (38393514466990029068870284408400582770628693446451928731801938941985652858284489363855913986636894581512961357146282389953450273801311333450710488722575835791360) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS000G032082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G032082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G032082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G032082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((638605901203 : Int) * 1099511627776 - (1277211802405 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS000G032082P00LogUp - q11EdgeS000G032082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1277211802405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1277211802405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1277211802405 : Int) = (1 : Int) * 1099511627776 * (1277211802405 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G032082P00LogUp - q11EdgeS000G032082P00LogDown) / q11EdgeS000G032082P00LogDown) = N3.frac (1) (1277211802405) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (5262908900818463934036783930817289275646378549450698507071483348398220660494284120435090120365343799501982674042792546234754953079084682685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (38393514466990029068870284408400582770628693446451928731801938941985652858284489363855913986636894581512961357146282389953450273801311333450710488722575835791360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (38393514466990029068870284408400582770628693446451928731801938941985652858284489363855913986636894581512961357146282389953450273801311333450710488722575835791360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((788453835236323576558129223067822554772546767119644192448582349937106386760268973372940330708425697875007259000162327596845653428853526456 : Int) * 38393514466990029068870284408400582770628693446451928731801938941985652858284489363855913986636894581512961357146282389953450273801311333450710488722575835791360 - (176174119543697270434322455591066403903518645947877990458835441894828114948431192776988197381540797371988185193314979211998653199657299751399783989 : Int) * 5262908900818463934036783930817289275646378549450698507071483348398220660494284120435090120365343799501982674042792546234754953079084682685) * (38393514466990029068870284408400582770628693446451928731801938941985652858284489363855913986636894581512961357146282389953450273801311333450710488722575835791360 : Int) = (5751859722479890361916992177743324043001438832777223099655073094139570846041580811602640520733090856643477944219688409590857899360934649275852573328850815091147 : Int) * 5262908900818463934036783930817289275646378549450698507071483348398220660494284120435090120365343799501982674042792546234754953079084682685 * 38393514466990029068870284408400582770628693446451928731801938941985652858284489363855913986636894581512961357146282389953450273801311333450710488722575835791360 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G032082P00LogY * q11EdgeS000G032082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G032082P00LogY * q11EdgeS000G032082P00LogP6) / ((1 : Rat) - (q11EdgeS000G032082P00LogY ^ 2))))) = N3.frac (5751859722479890361916992177743324043001438832777223099655073094139570846041580811602640520733090856643477944219688409590857899360934649275852573328850815091147) (38393514466990029068870284408400582770628693446451928731801938941985652858284489363855913986636894581512961357146282389953450273801311333450710488722575835791360) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G032082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (38393514466990029068870284408400582770628693446451928731801938941985652858284489363855913986636894581512961357146282389953450273801311333450710488722575835791360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3661490866374018580328968468513544346869344086308663247280305761526646886661957680116263769782723863745971809115055312152237918262606747956343697426087936000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((5751859722479890361916992177743324043001438832777223099655073094139570846041580811602640520733090856643477944219688409590857899360934649275852573328850815091147 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 38393514466990029068870284408400582770628693446451928731801938941985652858284489363855913986636894581512961357146282389953450273801311333450710488722575835791360) * (3661490866374018580328968468513544346869344086308663247280305761526646886661957680116263769782723863745971809115055312152237918262606747956343697426087936000000000000000000000 : Int) = (5624444230236350108335257944483736054423759502308664292779730262333792383390488023415546381985208863240711633670434678268158469240153717329354204999600905873632005273864833499 : Int) * 38393514466990029068870284408400582770628693446451928731801938941985652858284489363855913986636894581512961357146282389953450273801311333450710488722575835791360 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G032082P00LogY * q11EdgeS000G032082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G032082P00LogY * q11EdgeS000G032082P00LogP6) / ((1 : Rat) - (q11EdgeS000G032082P00LogY ^ 2))))) + ((q11EdgeS000G032082P00LogK : Rat) * L2.lo)) = N3.frac (5624444230236350108335257944483736054423759502308664292779730262333792383390488023415546381985208863240711633670434678268158469240153717329354204999600905873632005273864833499) (3661490866374018580328968468513544346869344086308663247280305761526646886661957680116263769782723863745971809115055312152237918262606747956343697426087936000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (5262908900818463934036783930817289275646378549450698507071483348398220660494284120435090120365343799501982674042792546234754953079084682685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (38393514466990029068870284408400582770628693446451928731801938941985652858284489363855913986636894581512961357146282389953450273801311333450710488722575835791360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7678702893398005813774056881680116554125738689290385746360387788397130571656897872771182797327378916302592271429256477990690054760262266690142097744515167158272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((788453835236323576558129223067822554772546767119644192448582349937106386760268973372940330708425697875007259000162327596845653428853526456 : Int) * 38393514466990029068870284408400582770628693446451928731801938941985652858284489363855913986636894581512961357146282389953450273801311333450710488722575835791360 + (176174119543697270434322455591066403903518645947877990458835441894828114948431192776988197381540797371988185193314979211998653199657299751399783989 : Int) * 5262908900818463934036783930817289275646378549450698507071483348398220660494284120435090120365343799501982674042792546234754953079084682685) * (7678702893398005813774056881680116554125738689290385746360387788397130571656897872771182797327378916302592271429256477990690054760262266690142097744515167158272 : Int) = (1150371944496048542031215914456838537582524193117006027389393770024097703385074093566507476623728966607648205162886477192248905863871729316450377585670722931825 : Int) * 5262908900818463934036783930817289275646378549450698507071483348398220660494284120435090120365343799501982674042792546234754953079084682685 * 38393514466990029068870284408400582770628693446451928731801938941985652858284489363855913986636894581512961357146282389953450273801311333450710488722575835791360 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G032082P00LogY * q11EdgeS000G032082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G032082P00LogY * q11EdgeS000G032082P00LogP6) / ((1 : Rat) - (q11EdgeS000G032082P00LogY ^ 2))))) = N3.frac (1150371944496048542031215914456838537582524193117006027389393770024097703385074093566507476623728966607648205162886477192248905863871729316450377585670722931825) (7678702893398005813774056881680116554125738689290385746360387788397130571656897872771182797327378916302592271429256477990690054760262266690142097744515167158272) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (7678702893398005813774056881680116554125738689290385746360387788397130571656897872771182797327378916302592271429256477990690054760262266690142097744515167158272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1277211802405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (38393514466990029068870284408400582770628693446451928731801938941985652858284489363855913986636894581512961357146282389953450273801311333450710488722575835791360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((1150371944496048542031215914456838537582524193117006027389393770024097703385074093566507476623728966607648205162886477192248905863871729316450377585670722931825 : Int) * 1277211802405 + (1 : Int) * 7678702893398005813774056881680116554125738689290385746360387788397130571656897872771182797327378916302592271429256477990690054760262266690142097744515167158272) * (38393514466990029068870284408400582770628693446451928731801938941985652858284489363855913986636894581512961357146282389953450273801311333450710488722575835791360 : Int) = (5751859722510303123311278056537640651499285472086379838939000160386308671227646865342574288001779453108849622847202742055146555580092439612301045864556901891637 : Int) * 7678702893398005813774056881680116554125738689290385746360387788397130571656897872771182797327378916302592271429256477990690054760262266690142097744515167158272 * 1277211802405 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G032082P00LogY * q11EdgeS000G032082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G032082P00LogY * q11EdgeS000G032082P00LogP6) / ((1 : Rat) - (q11EdgeS000G032082P00LogY ^ 2))))) + ((q11EdgeS000G032082P00LogUp - q11EdgeS000G032082P00LogDown) / q11EdgeS000G032082P00LogDown)) = N3.frac (5751859722510303123311278056537640651499285472086379838939000160386308671227646865342574288001779453108849622847202742055146555580092439612301045864556901891637) (38393514466990029068870284408400582770628693446451928731801938941985652858284489363855913986636894581512961357146282389953450273801311333450710488722575835791360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G032082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (38393514466990029068870284408400582770628693446451928731801938941985652858284489363855913986636894581512961357146282389953450273801311333450710488722575835791360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (3661490866374018580328968468513544346869344086308663247280305761526646886661957680116263769782723863745971809115055312152237918262606747956343697426087936000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((5751859722510303123311278056537640651499285472086379838939000160386308671227646865342574288001779453108849622847202742055146555580092439612301045864556901891637 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 38393514466990029068870284408400582770628693446451928731801938941985652858284489363855913986636894581512961357146282389953450273801311333450710488722575835791360) * (3661490866374018580328968468513544346869344086308663247280305761526646886661957680116263769782723863745971809115055312152237918262606747956343697426087936000000000000000000000 : Int) = (5624444230239250495285853123824889835040098919587522277782742390509493685217887270739908666930244566441345970771492505419200890479381999792080356760017767356957145366470915621 : Int) * 38393514466990029068870284408400582770628693446451928731801938941985652858284489363855913986636894581512961357146282389953450273801311333450710488722575835791360 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G032082P00LogY * q11EdgeS000G032082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G032082P00LogY * q11EdgeS000G032082P00LogP6) / ((1 : Rat) - (q11EdgeS000G032082P00LogY ^ 2))))) + ((q11EdgeS000G032082P00LogUp - q11EdgeS000G032082P00LogDown) / q11EdgeS000G032082P00LogDown)) + ((q11EdgeS000G032082P00LogK : Rat) * L2.hi)) = N3.frac (5624444230239250495285853123824889835040098919587522277782742390509493685217887270739908666930244566441345970771492505419200890479381999792080356760017767356957145366470915621) (3661490866374018580328968468513544346869344086308663247280305761526646886661957680116263769782723863745971809115055312152237918262606747956343697426087936000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (3661490866374018580328968468513544346869344086308663247280305761526646886661957680116263769782723863745971809115055312152237918262606747956343697426087936000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1688968252717 : Int) * 3661490866374018580328968468513544346869344086308663247280305761526646886661957680116263769782723863745971809115055312152237918262606747956343697426087936000000000000000000000 ≤ (5624444230236350108335257944483736054423759502308664292779730262333792383390488023415546381985208863240711633670434678268158469240153717329354204999600905873632005273864833499 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3519933796822626747840043376798485528347299443595740185666689511611556840095373056765812693204230061405418043527477634893456147736196208326517928768363363878139751088703668224 rfl
  have hInt114 : (5624444230236350108335257944483736054423759502308664292779730262333792383390488023415546381985208863240711633670434678268158469240153717329354204999600905873632005273864833499 : Int) * 1099511627776 < ((1688968252717 : Int)+1) * 3661490866374018580328968468513544346869344086308663247280305761526646886661957680116263769782723863745971809115055312152237918262606747956343697426087936000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141557069551391832488925091715058818522044642712923061613616249915090046566584623350451076578493802340553765587577677258781770526410539629825768657724572121860248911296331775 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G032082P00LogY * q11EdgeS000G032082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G032082P00LogY * q11EdgeS000G032082P00LogP6) / ((1 : Rat) - (q11EdgeS000G032082P00LogY ^ 2))))) + ((q11EdgeS000G032082P00LogK : Rat) * L2.lo))) = N3.frac (1688968252717) 1099511627776 := root129_rdn_cert (1688968252717 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (3661490866374018580328968468513544346869344086308663247280305761526646886661957680116263769782723863745971809115055312152237918262606747956343697426087936000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1688968252719 : Int)-1) * 3661490866374018580328968468513544346869344086308663247280305761526646886661957680116263769782723863745971809115055312152237918262606747956343697426087936000000000000000000000 < (5624444230239250495285853123824889835040098919587522277782742390509493685217887270739908666930244566441345970771492505419200890479381999792080356760017767356957145366470915621 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3047452107677782696921715459692690416266398958284338251921675452690939775680203957708493639987779299402246776760723514713382186122334628990525565190218092162692487006855888895 rfl
  have hInt118 : (5624444230239250495285853123824889835040098919587522277782742390509493685217887270739908666930244566441345970771492505419200890479381999792080356760017767356957145366470915621 : Int) * 1099511627776 ≤ (1688968252719 : Int) * 3661490866374018580328968468513544346869344086308663247280305761526646886661957680116263769782723863745971809115055312152237918262606747956343697426087936000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 614038758696235883407253008820853930602945128024324995358630308835707110981753722407770129794944564343725032354331797438855732140272118965818132235869843837307512993144111104 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G032082P00LogY * q11EdgeS000G032082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G032082P00LogY * q11EdgeS000G032082P00LogP6) / ((1 : Rat) - (q11EdgeS000G032082P00LogY ^ 2))))) + ((q11EdgeS000G032082P00LogUp - q11EdgeS000G032082P00LogDown) / q11EdgeS000G032082P00LogDown)) + ((q11EdgeS000G032082P00LogK : Rat) * L2.hi))) = N3.frac (1688968252719) 1099511627776 := root129_rup_cert (1688968252719 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G032082P00LogPositive.lo = N3.frac (1688968252717) (1099511627776) := rfl
  have hBridge121 : q11EdgeS000G032082P00LogPositive.hi = N3.frac (1688968252719) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1688968252717 : Int) * 1099511627776 = (1688968252717 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G032082P00LogY * q11EdgeS000G032082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G032082P00LogY * q11EdgeS000G032082P00LogP6) / ((1 : Rat) - (q11EdgeS000G032082P00LogY ^ 2))))) + ((q11EdgeS000G032082P00LogK : Rat) * L2.lo))) = q11EdgeS000G032082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1688968252719 : Int) * 1099511627776 = (1688968252719 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G032082P00LogY * q11EdgeS000G032082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G032082P00LogY * q11EdgeS000G032082P00LogP6) / ((1 : Rat) - (q11EdgeS000G032082P00LogY ^ 2))))) + ((q11EdgeS000G032082P00LogUp - q11EdgeS000G032082P00LogDown) / q11EdgeS000G032082P00LogDown)) + ((q11EdgeS000G032082P00LogK : Rat) * L2.hi))) = q11EdgeS000G032082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G032082P00LogValue : QI := ⟨((1688968252717 : Rat) / 1099511627776), ((1688968252719 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G032082P00LogValue_exact : logI q11EdgeS000G032082P00LogArgument = q11EdgeS000G032082P00LogValue := by
  refine q11LogI082_exact q11EdgeS000G032082P00LogArgument q11EdgeS000G032082P00LogK q11EdgeS000G032082P00LogPositive q11EdgeS000G032082P00LogValue q11EdgeS000G032082P00LogK_exact q11EdgeS000G032082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G032082P00LogArgument = N3.frac (423119487250684423631048303639889) (91062577736614349865085506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (91062577736614349865085506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91062577736614349865085506249999 rfl
  have hInt7 : (0 : Int) * 91062577736614349865085506250000 < (423119487250684423631048303639889 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 423119487250684423631048303639888 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G032082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G032082P00LogPositive.lo = N3.frac (1688968252717) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G032082P00LogPositive.hi = N3.frac (1688968252719) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G032082P00LogValue.lo = N3.frac (1688968252717) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G032082P00LogValue.hi = N3.frac (1688968252719) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1688968252717 : Int) * 1099511627776 = (1688968252717 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G032082P00LogPositive.lo = q11EdgeS000G032082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1688968252719 : Int) * 1099511627776 = (1688968252719 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G032082P00LogPositive.hi = q11EdgeS000G032082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G032082P00AtanMagnitude : Rat := ((6854220157639389 : Rat) / 181500390625000)
def q11EdgeS000G032082P00AtanReduced : Rat := ((181500390625000 : Rat) / 6854220157639389)
def q11EdgeS000G032082P00AtanRatio : Rat := ((181500390625000 : Rat) / 6854220157639389)
def q11EdgeS000G032082P00AtanDown : Rat := ((1819698169 : Rat) / 68719476736)
def q11EdgeS000G032082P00AtanUp : Rat := ((29115170705 : Rat) / 1099511627776)
def q11EdgeS000G032082P00AtanIndex : Nat := 0
theorem q11EdgeS000G032082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G032082P00AtanArgument = q11EdgeS000G032082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS000G032082P00AtanArgument = N3.frac (6854220157639389) (181500390625000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (181500390625000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 181500390624999 rfl
  have hInt5 : (0 : Int) * 181500390625000 ≤ (6854220157639389 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6854220157639389 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G032082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G032082P00AtanMagnitude = N3.frac (6854220157639389) (181500390625000) := rfl
  have hInt8 : (181500390625000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (181500390625000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6854220157639389 : Int) * 181500390625000 = (6854220157639389 : Int) * 181500390625000 := rfl
  have hBridge11 : q11EdgeS000G032082P00AtanArgument = q11EdgeS000G032082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G032082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS000G032082P00AtanMagnitude = q11EdgeS000G032082P00AtanReduced := by
  have hBridge1 : q11EdgeS000G032082P00AtanMagnitude = N3.frac (6854220157639389) (181500390625000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (181500390625000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 181500390624999 rfl
  have hInt5 : (1 : Int) * 181500390625000 < (6854220157639389 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6672719767014388 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G032082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (181500390625000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6854220157639389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6854220157639389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 181500390625000 * (6854220157639389 : Int) = (181500390625000 : Int) * 1 * (6854220157639389 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G032082P00AtanMagnitude) = N3.frac (181500390625000) (6854220157639389) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G032082P00AtanReduced = N3.frac (181500390625000) (6854220157639389) := rfl
  have hInt14 : (6854220157639389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (6854220157639389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (181500390625000 : Int) * 6854220157639389 = (181500390625000 : Int) * 6854220157639389 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G032082P00AtanMagnitude) = q11EdgeS000G032082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G032082P00AtanIndex_exact : atIdx q11EdgeS000G032082P00AtanReduced = q11EdgeS000G032082P00AtanIndex := by
  have hBridge1 : q11EdgeS000G032082P00AtanReduced = N3.frac (181500390625000) (6854220157639389) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (6854220157639389 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6854220157639388 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (181500390625000 : Int) * 8 < (1 : Int) * 6854220157639389 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5402217032639388 rfl
  have hBridge13 : q11EdgeS000G032082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G032082P00AtanIndex]
theorem q11EdgeS000G032082P00AtanRatio_exact : (q11EdgeS000G032082P00AtanReduced - (q11EdgeS000G032082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS000G032082P00AtanReduced * ((q11EdgeS000G032082P00AtanIndex : Rat) / 4)) = q11EdgeS000G032082P00AtanRatio := by
  have hBridge1 : q11EdgeS000G032082P00AtanReduced = N3.frac (181500390625000) (6854220157639389) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G032082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G032082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G032082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G032082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (6854220157639389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6854220157639389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((181500390625000 : Int) * 1 - (0 : Int) * 6854220157639389) * (6854220157639389 : Int) = (181500390625000 : Int) * 6854220157639389 * 1 := rfl
  have hBridge16 : (q11EdgeS000G032082P00AtanReduced - ((q11EdgeS000G032082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (181500390625000) (6854220157639389) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (6854220157639389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (181500390625000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6854220157639389 * 1 := rfl
  have hBridge22 : (q11EdgeS000G032082P00AtanReduced * ((q11EdgeS000G032082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G032082P00AtanReduced * ((q11EdgeS000G032082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (6854220157639389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6854220157639389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (181500390625000 : Int) * 1 * (6854220157639389 : Int) = (181500390625000 : Int) * 6854220157639389 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G032082P00AtanReduced - ((q11EdgeS000G032082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G032082P00AtanReduced * ((q11EdgeS000G032082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (181500390625000) (6854220157639389) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G032082P00AtanRatio = N3.frac (181500390625000) (6854220157639389) := rfl
  have hInt35 : (6854220157639389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (6854220157639389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (181500390625000 : Int) * 6854220157639389 = (181500390625000 : Int) * 6854220157639389 := rfl
  have hBridge38 : ((q11EdgeS000G032082P00AtanReduced - ((q11EdgeS000G032082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G032082P00AtanReduced * ((q11EdgeS000G032082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G032082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G032082P00AtanDown_exact : rdn q11EdgeS000G032082P00AtanRatio = q11EdgeS000G032082P00AtanDown := by
  have hBridge1 : q11EdgeS000G032082P00AtanRatio = N3.frac (181500390625000) (6854220157639389) := rfl
  have hInt2 : 0 < (6854220157639389 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (29115170704 : Int) * 6854220157639389 ≤ (181500390625000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5604999590740144 rfl
  have hInt4 : (181500390625000 : Int) * 1099511627776 < ((29115170704 : Int)+1) * 6854220157639389 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1249220566899244 rfl
  have hBridge5 : (rdn q11EdgeS000G032082P00AtanRatio) = N3.frac (29115170704) 1099511627776 := root129_rdn_cert (29115170704 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G032082P00AtanDown = N3.frac (1819698169) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (29115170704 : Int) * 68719476736 = (1819698169 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G032082P00AtanRatio) = q11EdgeS000G032082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G032082P00AtanUp_exact : rup q11EdgeS000G032082P00AtanRatio = q11EdgeS000G032082P00AtanUp := by
  have hBridge1 : q11EdgeS000G032082P00AtanRatio = N3.frac (181500390625000) (6854220157639389) := rfl
  have hInt2 : 0 < (6854220157639389 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((29115170705 : Int)-1) * 6854220157639389 < (181500390625000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5604999590740143 rfl
  have hInt4 : (181500390625000 : Int) * 1099511627776 ≤ (29115170705 : Int) * 6854220157639389 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1249220566899245 rfl
  have hBridge5 : (rup q11EdgeS000G032082P00AtanRatio) = N3.frac (29115170705) 1099511627776 := root129_rup_cert (29115170705 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G032082P00AtanUp = N3.frac (29115170705) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (29115170705 : Int) * 1099511627776 = (29115170705 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G032082P00AtanRatio) = q11EdgeS000G032082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G032082P00AtanH0 : Rat := ((8135798809982310287751552442433891108433715468104921062664011709635496109900405344803700170546331531504765419893 : Rat) / (3465 * 2 ^ 360))
def q11EdgeS000G032082P00AtanH1 : Rat := ((574166795551472825344035510719740684494418732161680094554877758439617734108303605914664827 : Rat) / (3465 * 2 ^ 288))
def q11EdgeS000G032082P00AtanH2 : Rat := ((72944885027702774282599723727855479816930987931326492718172678093973 : Rat) / (3465 * 2 ^ 216))
def q11EdgeS000G032082P00AtanH3 : Rat := ((2206570402658716773521130757314643461023350495 : Rat) / (693 * 2 ^ 144))
def q11EdgeS000G032082P00AtanH4 : Rat := ((51916229598729739777607 : Rat) / (99 * 2 ^ 72))
def q11EdgeS000G032082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G032082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G032082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G032082P00AtanP1 : Rat := ((3311301426261952561 : Rat) / (1 * 2 ^ 72))
def q11EdgeS000G032082P00AtanP2 : Rat := ((10964717135564441253635923116214458721 : Rat) / (1 * 2 ^ 144))
def q11EdgeS000G032082P00AtanP3 : Rat := ((36307483489553405372359549466471281506556914233194734481 : Rat) / (1 * 2 ^ 216))
def q11EdgeS000G032082P00AtanP4 : Rat := ((120225021862940485596203968416604636236257674274131942798269381815012955841 : Rat) / (1 * 2 ^ 288))
def q11EdgeS000G032082P00AtanP5 : Rat := ((398101286367129258881120911997271135452424009113937715932072512804103039819107801296729858801 : Rat) / (1 * 2 ^ 360))
def q11EdgeS000G032082P00AtanP6 : Rat := ((1318233357344193125960642735956926036380591575478759318086337956266526551170686527070086495869287457664090339361 : Rat) / (1 * 2 ^ 432))
theorem q11EdgeS000G032082P00AtanH6_exact : hsum (-q11EdgeS000G032082P00AtanDown ^ 2) 6 0 = q11EdgeS000G032082P00AtanH6 := by
  have hBridge1 : q11EdgeS000G032082P00AtanDown = N3.frac (1819698169) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1819698169 : Int) * (1819698169 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (3311301426261952561 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G032082P00AtanDown * q11EdgeS000G032082P00AtanDown) = N3.frac (3311301426261952561) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P00AtanDown ^ 2) = (q11EdgeS000G032082P00AtanDown * q11EdgeS000G032082P00AtanDown) := pow_two q11EdgeS000G032082P00AtanDown
  have hBridge8 : (q11EdgeS000G032082P00AtanDown ^ 2) = N3.frac (3311301426261952561) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G032082P00AtanDown ^ 2)) = N3.frac (-3311301426261952561) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3311301426261952561) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G032082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G032082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G032082P00AtanH5_exact : hsum (-q11EdgeS000G032082P00AtanDown ^ 2) 5 1 = q11EdgeS000G032082P00AtanH5 := by
  have hBridge1 : q11EdgeS000G032082P00AtanDown = N3.frac (1819698169) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1819698169 : Int) * (1819698169 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (3311301426261952561 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G032082P00AtanDown * q11EdgeS000G032082P00AtanDown) = N3.frac (3311301426261952561) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P00AtanDown ^ 2) = (q11EdgeS000G032082P00AtanDown * q11EdgeS000G032082P00AtanDown) := pow_two q11EdgeS000G032082P00AtanDown
  have hBridge8 : (q11EdgeS000G032082P00AtanDown ^ 2) = N3.frac (3311301426261952561) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G032082P00AtanDown ^ 2)) = N3.frac (-3311301426261952561) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3311301426261952561) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G032082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G032082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3311301426261952561 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G032082P00AtanDown ^ 2)) * q11EdgeS000G032082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G032082P00AtanDown ^ 2)) * q11EdgeS000G032082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G032082P00AtanDown ^ 2)) * q11EdgeS000G032082P00AtanH6)) = q11EdgeS000G032082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G032082P00AtanDown ^ 2) 5 0 q11EdgeS000G032082P00AtanH6 q11EdgeS000G032082P00AtanH5 q11EdgeS000G032082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d2271afd726e8149 : q11EdgeS000G032082P00AtanH4 = N3.frac (51916229598729739777607) (((99 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS000G032082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082P00AtanH4_exact : hsum (-q11EdgeS000G032082P00AtanDown ^ 2) 4 2 = q11EdgeS000G032082P00AtanH4 := by
  have hBridge1 : q11EdgeS000G032082P00AtanDown = N3.frac (1819698169) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1819698169 : Int) * (1819698169 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (3311301426261952561 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G032082P00AtanDown * q11EdgeS000G032082P00AtanDown) = N3.frac (3311301426261952561) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P00AtanDown ^ 2) = (q11EdgeS000G032082P00AtanDown * q11EdgeS000G032082P00AtanDown) := pow_two q11EdgeS000G032082P00AtanDown
  have hBridge8 : (q11EdgeS000G032082P00AtanDown ^ 2) = N3.frac (3311301426261952561) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G032082P00AtanDown ^ 2)) = N3.frac (-3311301426261952561) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3311301426261952561) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G032082P00AtanH4 = N3.frac (51916229598729739777607) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_d2271afd726e8149
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G032082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3311301426261952561 : Int) * (1 : Int) * (((11 * 2 ^ 72 : Nat) : Int) : Int) = (-3311301426261952561 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G032082P00AtanDown ^ 2)) * q11EdgeS000G032082P00AtanH5) = N3.frac (-3311301426261952561) (((11 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 72 : Nat) : Int) + (-3311301426261952561 : Int) * 9) * (((99 * 2 ^ 72 : Nat) : Int) : Int) = (51916229598729739777607 : Int) * 9 * ((11 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G032082P00AtanDown ^ 2)) * q11EdgeS000G032082P00AtanH5)) = N3.frac (51916229598729739777607) (((99 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (51916229598729739777607 : Int) * ((99 * 2 ^ 72 : Nat) : Int) = (51916229598729739777607 : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G032082P00AtanDown ^ 2)) * q11EdgeS000G032082P00AtanH5)) = q11EdgeS000G032082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G032082P00AtanDown ^ 2) 4 1 q11EdgeS000G032082P00AtanH5 q11EdgeS000G032082P00AtanH4 q11EdgeS000G032082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_fe2bbfa9fb7dc924 : q11EdgeS000G032082P00AtanH3 = N3.frac (2206570402658716773521130757314643461023350495) (((693 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS000G032082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082P00AtanH3_exact : hsum (-q11EdgeS000G032082P00AtanDown ^ 2) 3 3 = q11EdgeS000G032082P00AtanH3 := by
  have hBridge1 : q11EdgeS000G032082P00AtanDown = N3.frac (1819698169) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1819698169 : Int) * (1819698169 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (3311301426261952561 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G032082P00AtanDown * q11EdgeS000G032082P00AtanDown) = N3.frac (3311301426261952561) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P00AtanDown ^ 2) = (q11EdgeS000G032082P00AtanDown * q11EdgeS000G032082P00AtanDown) := pow_two q11EdgeS000G032082P00AtanDown
  have hBridge8 : (q11EdgeS000G032082P00AtanDown ^ 2) = N3.frac (3311301426261952561) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G032082P00AtanDown ^ 2)) = N3.frac (-3311301426261952561) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3311301426261952561) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G032082P00AtanH3 = N3.frac (2206570402658716773521130757314643461023350495) (((693 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_fe2bbfa9fb7dc924
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G032082P00AtanH4 = N3.frac (51916229598729739777607) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_d2271afd726e8149
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3311301426261952561 : Int) * (51916229598729739777607 : Int) * (((99 * 2 ^ 144 : Nat) : Int) : Int) = (-171910285116416784415050239649189724101527 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G032082P00AtanDown ^ 2)) * q11EdgeS000G032082P00AtanH4) = N3.frac (-171910285116416784415050239649189724101527) (((99 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 144 : Nat) : Int) + (-171910285116416784415050239649189724101527 : Int) * 7) * (((693 * 2 ^ 144 : Nat) : Int) : Int) = (2206570402658716773521130757314643461023350495 : Int) * 7 * ((99 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G032082P00AtanDown ^ 2)) * q11EdgeS000G032082P00AtanH4)) = N3.frac (2206570402658716773521130757314643461023350495) (((693 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (2206570402658716773521130757314643461023350495 : Int) * ((693 * 2 ^ 144 : Nat) : Int) = (2206570402658716773521130757314643461023350495 : Int) * ((693 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G032082P00AtanDown ^ 2)) * q11EdgeS000G032082P00AtanH4)) = q11EdgeS000G032082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G032082P00AtanDown ^ 2) 3 2 q11EdgeS000G032082P00AtanH4 q11EdgeS000G032082P00AtanH3 q11EdgeS000G032082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_5ae67a24152c86a8 : q11EdgeS000G032082P00AtanH2 = N3.frac (72944885027702774282599723727855479816930987931326492718172678093973) (((3465 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS000G032082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082P00AtanH2_exact : hsum (-q11EdgeS000G032082P00AtanDown ^ 2) 2 4 = q11EdgeS000G032082P00AtanH2 := by
  have hBridge1 : q11EdgeS000G032082P00AtanDown = N3.frac (1819698169) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1819698169 : Int) * (1819698169 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (3311301426261952561 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G032082P00AtanDown * q11EdgeS000G032082P00AtanDown) = N3.frac (3311301426261952561) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P00AtanDown ^ 2) = (q11EdgeS000G032082P00AtanDown * q11EdgeS000G032082P00AtanDown) := pow_two q11EdgeS000G032082P00AtanDown
  have hBridge8 : (q11EdgeS000G032082P00AtanDown ^ 2) = N3.frac (3311301426261952561) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G032082P00AtanDown ^ 2)) = N3.frac (-3311301426261952561) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3311301426261952561) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G032082P00AtanH2 = N3.frac (72944885027702774282599723727855479816930987931326492718172678093973) (((3465 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_5ae67a24152c86a8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G032082P00AtanH3 = N3.frac (2206570402658716773521130757314643461023350495) (((693 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_fe2bbfa9fb7dc924
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3311301426261952561 : Int) * (2206570402658716773521130757314643461023350495 : Int) * (((693 * 2 ^ 216 : Nat) : Int) : Int) = (-7306619721471219811493891385625956012662636250808276212965867695 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((693 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G032082P00AtanDown ^ 2)) * q11EdgeS000G032082P00AtanH3) = N3.frac (-7306619721471219811493891385625956012662636250808276212965867695) (((693 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 216 : Nat) : Int) + (-7306619721471219811493891385625956012662636250808276212965867695 : Int) * 5) * (((3465 * 2 ^ 216 : Nat) : Int) : Int) = (72944885027702774282599723727855479816930987931326492718172678093973 : Int) * 5 * ((693 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G032082P00AtanDown ^ 2)) * q11EdgeS000G032082P00AtanH3)) = N3.frac (72944885027702774282599723727855479816930987931326492718172678093973) (((3465 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (72944885027702774282599723727855479816930987931326492718172678093973 : Int) * ((3465 * 2 ^ 216 : Nat) : Int) = (72944885027702774282599723727855479816930987931326492718172678093973 : Int) * ((3465 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G032082P00AtanDown ^ 2)) * q11EdgeS000G032082P00AtanH3)) = q11EdgeS000G032082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G032082P00AtanDown ^ 2) 2 3 q11EdgeS000G032082P00AtanH3 q11EdgeS000G032082P00AtanH2 q11EdgeS000G032082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d0b7eb168da7a169 : q11EdgeS000G032082P00AtanH1 = N3.frac (574166795551472825344035510719740684494418732161680094554877758439617734108303605914664827) (((3465 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS000G032082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082P00AtanH1_exact : hsum (-q11EdgeS000G032082P00AtanDown ^ 2) 1 5 = q11EdgeS000G032082P00AtanH1 := by
  have hBridge1 : q11EdgeS000G032082P00AtanDown = N3.frac (1819698169) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1819698169 : Int) * (1819698169 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (3311301426261952561 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G032082P00AtanDown * q11EdgeS000G032082P00AtanDown) = N3.frac (3311301426261952561) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P00AtanDown ^ 2) = (q11EdgeS000G032082P00AtanDown * q11EdgeS000G032082P00AtanDown) := pow_two q11EdgeS000G032082P00AtanDown
  have hBridge8 : (q11EdgeS000G032082P00AtanDown ^ 2) = N3.frac (3311301426261952561) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G032082P00AtanDown ^ 2)) = N3.frac (-3311301426261952561) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3311301426261952561) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G032082P00AtanH1 = N3.frac (574166795551472825344035510719740684494418732161680094554877758439617734108303605914664827) (((3465 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_d0b7eb168da7a169
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G032082P00AtanH2 = N3.frac (72944885027702774282599723727855479816930987931326492718172678093973) (((3465 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_5ae67a24152c86a8
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3311301426261952561 : Int) * (72944885027702774282599723727855479816930987931326492718172678093973 : Int) * (((3465 * 2 ^ 288 : Nat) : Int) : Int) = (-241542501830746345430985889837385821608122009256519088858134871981484941172442826014853 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((3465 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G032082P00AtanDown ^ 2)) * q11EdgeS000G032082P00AtanH2) = N3.frac (-241542501830746345430985889837385821608122009256519088858134871981484941172442826014853) (((3465 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 288 : Nat) : Int) + (-241542501830746345430985889837385821608122009256519088858134871981484941172442826014853 : Int) * 3) * (((3465 * 2 ^ 288 : Nat) : Int) : Int) = (574166795551472825344035510719740684494418732161680094554877758439617734108303605914664827 : Int) * 3 * ((3465 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G032082P00AtanDown ^ 2)) * q11EdgeS000G032082P00AtanH2)) = N3.frac (574166795551472825344035510719740684494418732161680094554877758439617734108303605914664827) (((3465 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (574166795551472825344035510719740684494418732161680094554877758439617734108303605914664827 : Int) * ((3465 * 2 ^ 288 : Nat) : Int) = (574166795551472825344035510719740684494418732161680094554877758439617734108303605914664827 : Int) * ((3465 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G032082P00AtanDown ^ 2)) * q11EdgeS000G032082P00AtanH2)) = q11EdgeS000G032082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G032082P00AtanDown ^ 2) 1 4 q11EdgeS000G032082P00AtanH2 q11EdgeS000G032082P00AtanH1 q11EdgeS000G032082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_364adb047dc731f7 : q11EdgeS000G032082P00AtanH0 = N3.frac (8135798809982310287751552442433891108433715468104921062664011709635496109900405344803700170546331531504765419893) (((3465 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS000G032082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082P00AtanH0_exact : hsum (-q11EdgeS000G032082P00AtanDown ^ 2) 0 6 = q11EdgeS000G032082P00AtanH0 := by
  have hBridge1 : q11EdgeS000G032082P00AtanDown = N3.frac (1819698169) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1819698169 : Int) * (1819698169 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (3311301426261952561 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G032082P00AtanDown * q11EdgeS000G032082P00AtanDown) = N3.frac (3311301426261952561) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P00AtanDown ^ 2) = (q11EdgeS000G032082P00AtanDown * q11EdgeS000G032082P00AtanDown) := pow_two q11EdgeS000G032082P00AtanDown
  have hBridge8 : (q11EdgeS000G032082P00AtanDown ^ 2) = N3.frac (3311301426261952561) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G032082P00AtanDown ^ 2)) = N3.frac (-3311301426261952561) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3311301426261952561) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G032082P00AtanH0 = N3.frac (8135798809982310287751552442433891108433715468104921062664011709635496109900405344803700170546331531504765419893) (((3465 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_364adb047dc731f7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G032082P00AtanH1 = N3.frac (574166795551472825344035510719740684494418732161680094554877758439617734108303605914664827) (((3465 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_d0b7eb168da7a169
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3311301426261952561 : Int) * (574166795551472825344035510719740684494418732161680094554877758439617734108303605914664827 : Int) * (((3465 * 2 ^ 360 : Nat) : Int) : Int) = (-1901239329021846885497825441161691423024563862407289336751506723608162121712911798016858856892024500889271947 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((3465 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G032082P00AtanDown ^ 2)) * q11EdgeS000G032082P00AtanH1) = N3.frac (-1901239329021846885497825441161691423024563862407289336751506723608162121712911798016858856892024500889271947) (((3465 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 360 : Nat) : Int) + (-1901239329021846885497825441161691423024563862407289336751506723608162121712911798016858856892024500889271947 : Int) * 1) * (((3465 * 2 ^ 360 : Nat) : Int) : Int) = (8135798809982310287751552442433891108433715468104921062664011709635496109900405344803700170546331531504765419893 : Int) * 1 * ((3465 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G032082P00AtanDown ^ 2)) * q11EdgeS000G032082P00AtanH1)) = N3.frac (8135798809982310287751552442433891108433715468104921062664011709635496109900405344803700170546331531504765419893) (((3465 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8135798809982310287751552442433891108433715468104921062664011709635496109900405344803700170546331531504765419893 : Int) * ((3465 * 2 ^ 360 : Nat) : Int) = (8135798809982310287751552442433891108433715468104921062664011709635496109900405344803700170546331531504765419893 : Int) * ((3465 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G032082P00AtanDown ^ 2)) * q11EdgeS000G032082P00AtanH1)) = q11EdgeS000G032082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G032082P00AtanDown ^ 2) 0 5 q11EdgeS000G032082P00AtanH1 q11EdgeS000G032082P00AtanH0 q11EdgeS000G032082P00AtanH1_exact hBridge33
theorem q11EdgeS000G032082P00AtanP0_exact : (q11EdgeS000G032082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G032082P00AtanP0 := by
  have hBridge1 : q11EdgeS000G032082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G032082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_cf3ff9fb94a41c50 : q11EdgeS000G032082P00AtanP1 = N3.frac (3311301426261952561) (((1 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS000G032082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082P00AtanP1_exact : (q11EdgeS000G032082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G032082P00AtanP1 := by
  have hBridge1 : q11EdgeS000G032082P00AtanP1 = N3.frac (3311301426261952561) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_cf3ff9fb94a41c50
  have hBridge2 : q11EdgeS000G032082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G032082P00AtanDown = N3.frac (1819698169) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1819698169 : Int) * (1819698169 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (3311301426261952561 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G032082P00AtanDown * q11EdgeS000G032082P00AtanDown) = N3.frac (3311301426261952561) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082P00AtanDown ^ 2) = (q11EdgeS000G032082P00AtanDown * q11EdgeS000G032082P00AtanDown) := pow_two q11EdgeS000G032082P00AtanDown
  have hBridge10 : (q11EdgeS000G032082P00AtanDown ^ 2) = N3.frac (3311301426261952561) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3311301426261952561 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (3311301426261952561 : Int) * 1 * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G032082P00AtanP0 * (q11EdgeS000G032082P00AtanDown ^ 2)) = N3.frac (3311301426261952561) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3311301426261952561 : Int) * ((1 * 2 ^ 72 : Nat) : Int) = (3311301426261952561 : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G032082P00AtanP0 * (q11EdgeS000G032082P00AtanDown ^ 2)) = q11EdgeS000G032082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082P00AtanDown ^ 2) 0 q11EdgeS000G032082P00AtanP0 q11EdgeS000G032082P00AtanP1 q11EdgeS000G032082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_1b20d78cd67bc372 : q11EdgeS000G032082P00AtanP2 = N3.frac (10964717135564441253635923116214458721) (((1 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS000G032082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082P00AtanP2_exact : (q11EdgeS000G032082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G032082P00AtanP2 := by
  have hBridge1 : q11EdgeS000G032082P00AtanP2 = N3.frac (10964717135564441253635923116214458721) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_1b20d78cd67bc372
  have hBridge2 : q11EdgeS000G032082P00AtanP1 = N3.frac (3311301426261952561) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_cf3ff9fb94a41c50
  have hBridge3 : q11EdgeS000G032082P00AtanDown = N3.frac (1819698169) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1819698169 : Int) * (1819698169 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (3311301426261952561 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G032082P00AtanDown * q11EdgeS000G032082P00AtanDown) = N3.frac (3311301426261952561) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082P00AtanDown ^ 2) = (q11EdgeS000G032082P00AtanDown * q11EdgeS000G032082P00AtanDown) := pow_two q11EdgeS000G032082P00AtanDown
  have hBridge10 : (q11EdgeS000G032082P00AtanDown ^ 2) = N3.frac (3311301426261952561) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3311301426261952561 : Int) * (3311301426261952561 : Int) * (((1 * 2 ^ 144 : Nat) : Int) : Int) = (10964717135564441253635923116214458721 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G032082P00AtanP1 * (q11EdgeS000G032082P00AtanDown ^ 2)) = N3.frac (10964717135564441253635923116214458721) (((1 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10964717135564441253635923116214458721 : Int) * ((1 * 2 ^ 144 : Nat) : Int) = (10964717135564441253635923116214458721 : Int) * ((1 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G032082P00AtanP1 * (q11EdgeS000G032082P00AtanDown ^ 2)) = q11EdgeS000G032082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082P00AtanDown ^ 2) 1 q11EdgeS000G032082P00AtanP1 q11EdgeS000G032082P00AtanP2 q11EdgeS000G032082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ce7959c1e73ea63b : q11EdgeS000G032082P00AtanP3 = N3.frac (36307483489553405372359549466471281506556914233194734481) (((1 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS000G032082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082P00AtanP3_exact : (q11EdgeS000G032082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G032082P00AtanP3 := by
  have hBridge1 : q11EdgeS000G032082P00AtanP3 = N3.frac (36307483489553405372359549466471281506556914233194734481) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_ce7959c1e73ea63b
  have hBridge2 : q11EdgeS000G032082P00AtanP2 = N3.frac (10964717135564441253635923116214458721) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_1b20d78cd67bc372
  have hBridge3 : q11EdgeS000G032082P00AtanDown = N3.frac (1819698169) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1819698169 : Int) * (1819698169 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (3311301426261952561 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G032082P00AtanDown * q11EdgeS000G032082P00AtanDown) = N3.frac (3311301426261952561) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082P00AtanDown ^ 2) = (q11EdgeS000G032082P00AtanDown * q11EdgeS000G032082P00AtanDown) := pow_two q11EdgeS000G032082P00AtanDown
  have hBridge10 : (q11EdgeS000G032082P00AtanDown ^ 2) = N3.frac (3311301426261952561) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10964717135564441253635923116214458721 : Int) * (3311301426261952561 : Int) * (((1 * 2 ^ 216 : Nat) : Int) : Int) = (36307483489553405372359549466471281506556914233194734481 : Int) * ((1 * 2 ^ 144 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G032082P00AtanP2 * (q11EdgeS000G032082P00AtanDown ^ 2)) = N3.frac (36307483489553405372359549466471281506556914233194734481) (((1 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (36307483489553405372359549466471281506556914233194734481 : Int) * ((1 * 2 ^ 216 : Nat) : Int) = (36307483489553405372359549466471281506556914233194734481 : Int) * ((1 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G032082P00AtanP2 * (q11EdgeS000G032082P00AtanDown ^ 2)) = q11EdgeS000G032082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082P00AtanDown ^ 2) 2 q11EdgeS000G032082P00AtanP2 q11EdgeS000G032082P00AtanP3 q11EdgeS000G032082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_99d2561abea4ce62 : q11EdgeS000G032082P00AtanP4 = N3.frac (120225021862940485596203968416604636236257674274131942798269381815012955841) (((1 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS000G032082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082P00AtanP4_exact : (q11EdgeS000G032082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G032082P00AtanP4 := by
  have hBridge1 : q11EdgeS000G032082P00AtanP4 = N3.frac (120225021862940485596203968416604636236257674274131942798269381815012955841) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_99d2561abea4ce62
  have hBridge2 : q11EdgeS000G032082P00AtanP3 = N3.frac (36307483489553405372359549466471281506556914233194734481) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_ce7959c1e73ea63b
  have hBridge3 : q11EdgeS000G032082P00AtanDown = N3.frac (1819698169) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1819698169 : Int) * (1819698169 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (3311301426261952561 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G032082P00AtanDown * q11EdgeS000G032082P00AtanDown) = N3.frac (3311301426261952561) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082P00AtanDown ^ 2) = (q11EdgeS000G032082P00AtanDown * q11EdgeS000G032082P00AtanDown) := pow_two q11EdgeS000G032082P00AtanDown
  have hBridge10 : (q11EdgeS000G032082P00AtanDown ^ 2) = N3.frac (3311301426261952561) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (36307483489553405372359549466471281506556914233194734481 : Int) * (3311301426261952561 : Int) * (((1 * 2 ^ 288 : Nat) : Int) : Int) = (120225021862940485596203968416604636236257674274131942798269381815012955841 : Int) * ((1 * 2 ^ 216 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G032082P00AtanP3 * (q11EdgeS000G032082P00AtanDown ^ 2)) = N3.frac (120225021862940485596203968416604636236257674274131942798269381815012955841) (((1 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (120225021862940485596203968416604636236257674274131942798269381815012955841 : Int) * ((1 * 2 ^ 288 : Nat) : Int) = (120225021862940485596203968416604636236257674274131942798269381815012955841 : Int) * ((1 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G032082P00AtanP3 * (q11EdgeS000G032082P00AtanDown ^ 2)) = q11EdgeS000G032082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082P00AtanDown ^ 2) 3 q11EdgeS000G032082P00AtanP3 q11EdgeS000G032082P00AtanP4 q11EdgeS000G032082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d00afe2c00f5a697 : q11EdgeS000G032082P00AtanP5 = N3.frac (398101286367129258881120911997271135452424009113937715932072512804103039819107801296729858801) (((1 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS000G032082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082P00AtanP5_exact : (q11EdgeS000G032082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G032082P00AtanP5 := by
  have hBridge1 : q11EdgeS000G032082P00AtanP5 = N3.frac (398101286367129258881120911997271135452424009113937715932072512804103039819107801296729858801) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_d00afe2c00f5a697
  have hBridge2 : q11EdgeS000G032082P00AtanP4 = N3.frac (120225021862940485596203968416604636236257674274131942798269381815012955841) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_99d2561abea4ce62
  have hBridge3 : q11EdgeS000G032082P00AtanDown = N3.frac (1819698169) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1819698169 : Int) * (1819698169 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (3311301426261952561 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G032082P00AtanDown * q11EdgeS000G032082P00AtanDown) = N3.frac (3311301426261952561) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082P00AtanDown ^ 2) = (q11EdgeS000G032082P00AtanDown * q11EdgeS000G032082P00AtanDown) := pow_two q11EdgeS000G032082P00AtanDown
  have hBridge10 : (q11EdgeS000G032082P00AtanDown ^ 2) = N3.frac (3311301426261952561) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (120225021862940485596203968416604636236257674274131942798269381815012955841 : Int) * (3311301426261952561 : Int) * (((1 * 2 ^ 360 : Nat) : Int) : Int) = (398101286367129258881120911997271135452424009113937715932072512804103039819107801296729858801 : Int) * ((1 * 2 ^ 288 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G032082P00AtanP4 * (q11EdgeS000G032082P00AtanDown ^ 2)) = N3.frac (398101286367129258881120911997271135452424009113937715932072512804103039819107801296729858801) (((1 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (398101286367129258881120911997271135452424009113937715932072512804103039819107801296729858801 : Int) * ((1 * 2 ^ 360 : Nat) : Int) = (398101286367129258881120911997271135452424009113937715932072512804103039819107801296729858801 : Int) * ((1 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G032082P00AtanP4 * (q11EdgeS000G032082P00AtanDown ^ 2)) = q11EdgeS000G032082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082P00AtanDown ^ 2) 4 q11EdgeS000G032082P00AtanP4 q11EdgeS000G032082P00AtanP5 q11EdgeS000G032082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e2f9e446978cf979 : q11EdgeS000G032082P00AtanP6 = N3.frac (1318233357344193125960642735956926036380591575478759318086337956266526551170686527070086495869287457664090339361) (((1 * 2 ^ 432 : Nat) : Int)) := by simp only [q11EdgeS000G032082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082P00AtanP6_exact : (q11EdgeS000G032082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G032082P00AtanP6 := by
  have hBridge1 : q11EdgeS000G032082P00AtanP6 = N3.frac (1318233357344193125960642735956926036380591575478759318086337956266526551170686527070086495869287457664090339361) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_e2f9e446978cf979
  have hBridge2 : q11EdgeS000G032082P00AtanP5 = N3.frac (398101286367129258881120911997271135452424009113937715932072512804103039819107801296729858801) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_d00afe2c00f5a697
  have hBridge3 : q11EdgeS000G032082P00AtanDown = N3.frac (1819698169) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1819698169 : Int) * (1819698169 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (3311301426261952561 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G032082P00AtanDown * q11EdgeS000G032082P00AtanDown) = N3.frac (3311301426261952561) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082P00AtanDown ^ 2) = (q11EdgeS000G032082P00AtanDown * q11EdgeS000G032082P00AtanDown) := pow_two q11EdgeS000G032082P00AtanDown
  have hBridge10 : (q11EdgeS000G032082P00AtanDown ^ 2) = N3.frac (3311301426261952561) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (398101286367129258881120911997271135452424009113937715932072512804103039819107801296729858801 : Int) * (3311301426261952561 : Int) * (((1 * 2 ^ 432 : Nat) : Int) : Int) = (1318233357344193125960642735956926036380591575478759318086337956266526551170686527070086495869287457664090339361 : Int) * ((1 * 2 ^ 360 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G032082P00AtanP5 * (q11EdgeS000G032082P00AtanDown ^ 2)) = N3.frac (1318233357344193125960642735956926036380591575478759318086337956266526551170686527070086495869287457664090339361) (((1 * 2 ^ 432 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1318233357344193125960642735956926036380591575478759318086337956266526551170686527070086495869287457664090339361 : Int) * ((1 * 2 ^ 432 : Nat) : Int) = (1318233357344193125960642735956926036380591575478759318086337956266526551170686527070086495869287457664090339361 : Int) * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G032082P00AtanP5 * (q11EdgeS000G032082P00AtanDown ^ 2)) = q11EdgeS000G032082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082P00AtanDown ^ 2) 5 q11EdgeS000G032082P00AtanP5 q11EdgeS000G032082P00AtanP6 q11EdgeS000G032082P00AtanP5_exact hBridge19
def q11EdgeS000G032082P00AtanSeries : QI := ⟨((908871737262526382688718169978047955422318570729803427951305877283393676927761157666479393495366300346383749684162488023634761690513488196188831 : Rat) / (45045 * 2 ^ 468)), ((908871737293750109298259789024325852126764139997226908551284207538388418857485408366133960100030630870016060453262166156892718402342119717946721 : Rat) / (45045 * 2 ^ 468))⟩
def q11EdgeS000G032082P00AtanShifted : QI := ⟨((908871737262526382688718169978047955422318570729803427951305877283393676927761157666479393495366300346383749684162488023634761690513488196188831 : Rat) / (45045 * 2 ^ 468)), ((908871737293750109298259789024325852126764139997226908551284207538388418857485408366133960100030630870016060453262166156892718402342119717946721 : Rat) / (45045 * 2 ^ 468))⟩
def q11EdgeS000G032082P00AtanPositive : QI := ⟨((1011236229849419783355811630510080002691542163047902438304065930092734489324208655480125382039765616089796124181075014387440091585895648141142987558630364055267 : Rat) / (859165191650390625 * 2 ^ 468)), ((1011236229850015328681685880374721922494483215699864389158230195456240421781936986257605693054866704345516308770684086283098580023678010623442771700047806429469 : Rat) / (859165191650390625 * 2 ^ 468))⟩
def q11EdgeS000G032082P00AtanValue : QI := ⟨((212250057219 : Rat) / 137438953472), ((849000228877 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_c70a9e007c770ed4 : q11EdgeS000G032082P00AtanSeries.lo = N3.frac (908871737262526382688718169978047955422318570729803427951305877283393676927761157666479393495366300346383749684162488023634761690513488196188831) (((45045 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G032082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_77a98ed9b0e455e6 : q11EdgeS000G032082P00AtanSeries.hi = N3.frac (908871737293750109298259789024325852126764139997226908551284207538388418857485408366133960100030630870016060453262166156892718402342119717946721) (((45045 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G032082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082P00AtanSeries_exact : atser q11EdgeS000G032082P00AtanRatio = q11EdgeS000G032082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G032082P00AtanRatio q11EdgeS000G032082P00AtanDown q11EdgeS000G032082P00AtanUp q11EdgeS000G032082P00AtanH0 q11EdgeS000G032082P00AtanP6 q11EdgeS000G032082P00AtanSeries
    q11EdgeS000G032082P00AtanDown_exact q11EdgeS000G032082P00AtanUp_exact q11EdgeS000G032082P00AtanH0_exact q11EdgeS000G032082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G032082P00AtanDown = N3.frac (1819698169) (68719476736) := rfl
  have hBridge5 : q11EdgeS000G032082P00AtanUp = N3.frac (29115170705) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G032082P00AtanH0 = N3.frac (8135798809982310287751552442433891108433715468104921062664011709635496109900405344803700170546331531504765419893) (((3465 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_364adb047dc731f7
  have hBridge7 : q11EdgeS000G032082P00AtanP6 = N3.frac (1318233357344193125960642735956926036380591575478759318086337956266526551170686527070086495869287457664090339361) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_e2f9e446978cf979
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt10 : (0 : Int) * 68719476736 ≤ (1819698169 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1819698169 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G032082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (1819698169 : Int) * (8135798809982310287751552442433891108433715468104921062664011709635496109900405344803700170546331531504765419893 : Int) * (((3465 * 2 ^ 396 : Nat) : Int) : Int) = (14804698197877188953011363106404429553562212495177502757619236370218271928592390378297106864768147217546187449353808275917 : Int) * 68719476736 * ((3465 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G032082P00AtanDown * q11EdgeS000G032082P00AtanH0) = N3.frac (14804698197877188953011363106404429553562212495177502757619236370218271928592390378297106864768147217546187449353808275917) (((3465 * 2 ^ 396 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (1819698169 : Int) * (1318233357344193125960642735956926036380591575478759318086337956266526551170686527070086495869287457664090339361 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (2398786826673950934092967952683968771270189877035523629513397762933400441155183079782405331204968450046010207585800330009 : Int) * 68719476736 * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G032082P00AtanDown * q11EdgeS000G032082P00AtanP6) = N3.frac (2398786826673950934092967952683968771270189877035523629513397762933400441155183079782405331204968450046010207585800330009) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2398786826673950934092967952683968771270189877035523629513397762933400441155183079782405331204968450046010207585800330009 : Int) * 1 * (((13 * 2 ^ 468 : Nat) : Int) : Int) = (2398786826673950934092967952683968771270189877035523629513397762933400441155183079782405331204968450046010207585800330009 : Int) * ((1 * 2 ^ 468 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G032082P00AtanDown * q11EdgeS000G032082P00AtanP6) / (13 : Rat)) = N3.frac (2398786826673950934092967952683968771270189877035523629513397762933400441155183079782405331204968450046010207585800330009) (((13 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((14804698197877188953011363106404429553562212495177502757619236370218271928592390378297106864768147217546187449353808275917 : Int) * ((13 * 2 ^ 468 : Nat) : Int) - (2398786826673950934092967952683968771270189877035523629513397762933400441155183079782405331204968450046010207585800330009 : Int) * ((3465 * 2 ^ 396 : Nat) : Int)) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (908871737262526382688718169978047955422318570729803427951305877283393676927761157666479393495366300346383749684162488023634761690513488196188831 : Int) * ((3465 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G032082P00AtanDown * q11EdgeS000G032082P00AtanH0) - ((q11EdgeS000G032082P00AtanDown * q11EdgeS000G032082P00AtanP6) / (13 : Rat))) = N3.frac (908871737262526382688718169978047955422318570729803427951305877283393676927761157666479393495366300346383749684162488023634761690513488196188831) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((14804698197877188953011363106404429553562212495177502757619236370218271928592390378297106864768147217546187449353808275917 : Int) * ((13 * 2 ^ 468 : Nat) : Int) + (2398786826673950934092967952683968771270189877035523629513397762933400441155183079782405331204968450046010207585800330009 : Int) * ((3465 * 2 ^ 396 : Nat) : Int)) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (908871737262526382705341762686898435395582838641903331536208293131249855680289004163607858552571719089275818629412919382453612429083084483151201 : Int) * ((3465 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G032082P00AtanDown * q11EdgeS000G032082P00AtanH0) + ((q11EdgeS000G032082P00AtanDown * q11EdgeS000G032082P00AtanP6) / (13 : Rat))) = N3.frac (908871737262526382705341762686898435395582838641903331536208293131249855680289004163607858552571719089275818629412919382453612429083084483151201) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((29115170705 : Int) * 68719476736 - (1819698169 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge43 : (q11EdgeS000G032082P00AtanUp - q11EdgeS000G032082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((908871737262526382705341762686898435395582838641903331536208293131249855680289004163607858552571719089275818629412919382453612429083084483151201 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 468 : Nat) : Int)) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (908871737293750109298259789024325852126764139997226908551284207538388418857485408366133960100030630870016060453262166156892718402342119717946721 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G032082P00AtanDown * q11EdgeS000G032082P00AtanH0) + ((q11EdgeS000G032082P00AtanDown * q11EdgeS000G032082P00AtanP6) / (13 : Rat))) + (q11EdgeS000G032082P00AtanUp - q11EdgeS000G032082P00AtanDown)) = N3.frac (908871737293750109298259789024325852126764139997226908551284207538388418857485408366133960100030630870016060453262166156892718402342119717946721) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G032082P00AtanSeries.lo = N3.frac (908871737262526382688718169978047955422318570729803427951305877283393676927761157666479393495366300346383749684162488023634761690513488196188831) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_c70a9e007c770ed4
  have hBridge52 : q11EdgeS000G032082P00AtanSeries.hi = N3.frac (908871737293750109298259789024325852126764139997226908551284207538388418857485408366133960100030630870016060453262166156892718402342119717946721) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_77a98ed9b0e455e6
  have hInt53 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (908871737262526382688718169978047955422318570729803427951305877283393676927761157666479393495366300346383749684162488023634761690513488196188831 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) = (908871737262526382688718169978047955422318570729803427951305877283393676927761157666479393495366300346383749684162488023634761690513488196188831 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G032082P00AtanDown * q11EdgeS000G032082P00AtanH0) - ((q11EdgeS000G032082P00AtanDown * q11EdgeS000G032082P00AtanP6) / (13 : Rat))) = q11EdgeS000G032082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (908871737293750109298259789024325852126764139997226908551284207538388418857485408366133960100030630870016060453262166156892718402342119717946721 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) = (908871737293750109298259789024325852126764139997226908551284207538388418857485408366133960100030630870016060453262166156892718402342119717946721 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G032082P00AtanDown * q11EdgeS000G032082P00AtanH0) + ((q11EdgeS000G032082P00AtanDown * q11EdgeS000G032082P00AtanP6) / (13 : Rat))) + (q11EdgeS000G032082P00AtanUp - q11EdgeS000G032082P00AtanDown)) = q11EdgeS000G032082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_3c0108ae346c08ad : q11EdgeS000G032082P00AtanShifted.lo = N3.frac (908871737262526382688718169978047955422318570729803427951305877283393676927761157666479393495366300346383749684162488023634761690513488196188831) (((45045 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G032082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_844f43363f316ad7 : q11EdgeS000G032082P00AtanShifted.hi = N3.frac (908871737293750109298259789024325852126764139997226908551284207538388418857485408366133960100030630870016060453262166156892718402342119717946721) (((45045 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G032082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082P00AtanShifted_exact : atanS q11EdgeS000G032082P00AtanReduced = q11EdgeS000G032082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G032082P00AtanReduced q11EdgeS000G032082P00AtanRatio q11EdgeS000G032082P00AtanIndex q11EdgeS000G032082P00AtanSeries q11EdgeS000G032082P00AtanShifted
    q11EdgeS000G032082P00AtanIndex_exact q11EdgeS000G032082P00AtanRatio_exact q11EdgeS000G032082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G032082P00AtanSeries.lo = N3.frac (908871737262526382688718169978047955422318570729803427951305877283393676927761157666479393495366300346383749684162488023634761690513488196188831) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_c70a9e007c770ed4
  have hBridge5 : q11EdgeS000G032082P00AtanSeries.hi = N3.frac (908871737293750109298259789024325852126764139997226908551284207538388418857485408366133960100030630870016060453262166156892718402342119717946721) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_77a98ed9b0e455e6
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) + (908871737262526382688718169978047955422318570729803427951305877283393676927761157666479393495366300346383749684162488023634761690513488196188831 : Int) * 1) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (908871737262526382688718169978047955422318570729803427951305877283393676927761157666479393495366300346383749684162488023634761690513488196188831 : Int) * 1 * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G032082P00AtanSeries.lo) = N3.frac (908871737262526382688718169978047955422318570729803427951305877283393676927761157666479393495366300346383749684162488023634761690513488196188831) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) + (908871737293750109298259789024325852126764139997226908551284207538388418857485408366133960100030630870016060453262166156892718402342119717946721 : Int) * 1) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (908871737293750109298259789024325852126764139997226908551284207538388418857485408366133960100030630870016060453262166156892718402342119717946721 : Int) * 1 * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G032082P00AtanSeries.hi) = N3.frac (908871737293750109298259789024325852126764139997226908551284207538388418857485408366133960100030630870016060453262166156892718402342119717946721) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G032082P00AtanShifted.lo = N3.frac (908871737262526382688718169978047955422318570729803427951305877283393676927761157666479393495366300346383749684162488023634761690513488196188831) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_3c0108ae346c08ad
  have hBridge17 : q11EdgeS000G032082P00AtanShifted.hi = N3.frac (908871737293750109298259789024325852126764139997226908551284207538388418857485408366133960100030630870016060453262166156892718402342119717946721) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_844f43363f316ad7
  have hInt18 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (908871737262526382688718169978047955422318570729803427951305877283393676927761157666479393495366300346383749684162488023634761690513488196188831 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) = (908871737262526382688718169978047955422318570729803427951305877283393676927761157666479393495366300346383749684162488023634761690513488196188831 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G032082P00AtanSeries.lo) = q11EdgeS000G032082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (908871737293750109298259789024325852126764139997226908551284207538388418857485408366133960100030630870016060453262166156892718402342119717946721 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) = (908871737293750109298259789024325852126764139997226908551284207538388418857485408366133960100030630870016060453262166156892718402342119717946721 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G032082P00AtanSeries.hi) = q11EdgeS000G032082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G032082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_539360e7d41c4459 : q11EdgeS000G032082P00AtanPositive.lo = N3.frac (1011236229849419783355811630510080002691542163047902438304065930092734489324208655480125382039765616089796124181075014387440091585895648141142987558630364055267) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G032082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_90f6902ed2352e47 : q11EdgeS000G032082P00AtanPositive.hi = N3.frac (1011236229850015328681685880374721922494483215699864389158230195456240421781936986257605693054866704345516308770684086283098580023678010623442771700047806429469) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G032082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082P00AtanPositive_exact : atanP q11EdgeS000G032082P00AtanMagnitude = q11EdgeS000G032082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G032082P00AtanMagnitude q11EdgeS000G032082P00AtanReduced q11EdgeS000G032082P00AtanShifted q11EdgeS000G032082P00AtanPositive
    q11EdgeS000G032082P00AtanReduced_exact q11EdgeS000G032082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G032082P00AtanMagnitude = N3.frac (6854220157639389) (181500390625000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (181500390625000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 181500390624999 rfl
  have hInt7 : (1 : Int) * 181500390625000 < (6854220157639389 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6672719767014388 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G032082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G032082P00AtanShifted.lo = N3.frac (908871737262526382688718169978047955422318570729803427951305877283393676927761157666479393495366300346383749684162488023634761690513488196188831) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_3c0108ae346c08ad
  have hBridge24 : q11EdgeS000G032082P00AtanShifted.hi = N3.frac (908871737293750109298259789024325852126764139997226908551284207538388418857485408366133960100030630870016060453262166156892718402342119717946721) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_844f43363f316ad7
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) - (908871737293750109298259789024325852126764139997226908551284207538388418857485408366133960100030630870016060453262166156892718402342119717946721 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) = (1011236229849419783355811630510080002691542163047902438304065930092734489324208655480125382039765616089796124181075014387440091585895648141142987558630364055267 : Int) * 100000000000000000000 * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G032082P00AtanShifted.hi) = N3.frac (1011236229849419783355811630510080002691542163047902438304065930092734489324208655480125382039765616089796124181075014387440091585895648141142987558630364055267) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) - (908871737262526382688718169978047955422318570729803427951305877283393676927761157666479393495366300346383749684162488023634761690513488196188831 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) = (1011236229850015328681685880374721922494483215699864389158230195456240421781936986257605693054866704345516308770684086283098580023678010623442771700047806429469 : Int) * 200000000000000000000 * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G032082P00AtanShifted.lo) = N3.frac (1011236229850015328681685880374721922494483215699864389158230195456240421781936986257605693054866704345516308770684086283098580023678010623442771700047806429469) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G032082P00AtanPositive.lo = N3.frac (1011236229849419783355811630510080002691542163047902438304065930092734489324208655480125382039765616089796124181075014387440091585895648141142987558630364055267) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_539360e7d41c4459
  have hBridge46 : q11EdgeS000G032082P00AtanPositive.hi = N3.frac (1011236229850015328681685880374721922494483215699864389158230195456240421781936986257605693054866704345516308770684086283098580023678010623442771700047806429469) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_90f6902ed2352e47
  have hInt47 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (1011236229849419783355811630510080002691542163047902438304065930092734489324208655480125382039765616089796124181075014387440091585895648141142987558630364055267 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) = (1011236229849419783355811630510080002691542163047902438304065930092734489324208655480125382039765616089796124181075014387440091585895648141142987558630364055267 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G032082P00AtanShifted.hi) = q11EdgeS000G032082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (1011236229850015328681685880374721922494483215699864389158230195456240421781936986257605693054866704345516308770684086283098580023678010623442771700047806429469 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) = (1011236229850015328681685880374721922494483215699864389158230195456240421781936986257605693054866704345516308770684086283098580023678010623442771700047806429469 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G032082P00AtanShifted.lo) = q11EdgeS000G032082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G032082P00AtanValue_exact : atanI q11EdgeS000G032082P00AtanArgument = q11EdgeS000G032082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G032082P00AtanArgument q11EdgeS000G032082P00AtanMagnitude q11EdgeS000G032082P00AtanPositive q11EdgeS000G032082P00AtanValue
    q11EdgeS000G032082P00AtanMagnitude_exact q11EdgeS000G032082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G032082P00AtanArgument = N3.frac (6854220157639389) (181500390625000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (181500390625000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 181500390624999 rfl
  have hInt7 : (0 : Int) * 181500390625000 ≤ (6854220157639389 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6854220157639389 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G032082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G032082P00AtanPositive.lo = N3.frac (1011236229849419783355811630510080002691542163047902438304065930092734489324208655480125382039765616089796124181075014387440091585895648141142987558630364055267) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_539360e7d41c4459
  have hBridge10 : q11EdgeS000G032082P00AtanPositive.hi = N3.frac (1011236229850015328681685880374721922494483215699864389158230195456240421781936986257605693054866704345516308770684086283098580023678010623442771700047806429469) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_90f6902ed2352e47
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1698000457752 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) ≤ (1011236229849419783355811630510080002691542163047902438304065930092734489324208655480125382039765616089796124181075014387440091585895648141142987558630364055267 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 653385641304390506982548954348707839034028489545295892838186640648884749559500610527506381836263868632594459870935620746813094357608454976587819506099596296192 rfl
  have hInt13 : (1011236229849419783355811630510080002691542163047902438304065930092734489324208655480125382039765616089796124181075014387440091585895648141142987558630364055267 : Int) * 1099511627776 < ((1698000457752 : Int)+1) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1423365413521740713336864177595445965167012297908947669407879792953185101859578597059135751765727581096495844149578953508228249610488613812180493900403703807 rfl
  have hBridge14 : (rdn q11EdgeS000G032082P00AtanPositive.lo) = N3.frac (1698000457752) 1099511627776 := root129_rdn_cert (1698000457752 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1698000457754 : Int)-1) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) < (1011236229850015328681685880374721922494483215699864389158230195456240421781936986257605693054866704345516308770684086283098580023678010623442771700047806429469 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 653385645252863098242048045719770507568439171380756050250216263036636099236876829407481329484170973719164679647929070664252444286697160729510464283618725330943 rfl
  have hInt17 : (1011236229850015328681685880374721922494483215699864389158230195456240421781936986257605693054866704345516308770684086283098580023678010623442771700047806429469 : Int) * 1099511627776 ≤ (1698000457754 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1423361465049149453837772806532777430756330462448790257378257405201835424483359717084188103858622494526276067156129036068878320521782860889535716381274669056 rfl
  have hBridge18 : (rup q11EdgeS000G032082P00AtanPositive.hi) = N3.frac (1698000457754) 1099511627776 := root129_rup_cert (1698000457754 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G032082P00AtanValue.lo = N3.frac (212250057219) (137438953472) := rfl
  have hBridge20 : q11EdgeS000G032082P00AtanValue.hi = N3.frac (849000228877) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1698000457752 : Int) * 137438953472 = (212250057219 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G032082P00AtanPositive.lo) = q11EdgeS000G032082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1698000457754 : Int) * 549755813888 = (849000228877 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G032082P00AtanPositive.hi) = q11EdgeS000G032082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G032082P00 : EV := ⟨⟨((-452649001095 : Rat) / 1099511627776), ((-452649001091 : Rat) / 1099511627776)⟩, ⟨((1688968252717 : Rat) / 2199023255552), ((1688968252719 : Rat) / 2199023255552)⟩, ⟨((212250057219 : Rat) / 137438953472), ((849000228877 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G032082P00AtU_exact : edge q11EdgeS000G032082P00U q11EdgeS000G032082Y = q11EdgeS000G032082P00 := by
  refine q11Edge082_exact q11EdgeS000G032082P00U q11EdgeS000G032082Y q11EdgeS000G032082P00LogArgument q11EdgeS000G032082P00AtanArgument q11EdgeS000G032082P00LogValue q11EdgeS000G032082P00AtanValue q11EdgeS000G032082P00
    q11EdgeS000G032082P00LogArgument_exact q11EdgeS000G032082P00AtanArgument_exact q11EdgeS000G032082P00LogValue_exact q11EdgeS000G032082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G032082P00U = N3.frac (20562660472918167) (9542671415102500) := rfl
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
  have hInt17 : 0 < (9542671415102500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9542671415102499 rfl
  have hInt18 : (0 : Int) * 9542671415102500 ≤ (20562660472918167 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20562660472918167 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G032082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (3817068566041 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3817068566040 rfl
  have hInt22 : (0 : Int) * 3817068566041 ≤ (217800468750 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 217800468750 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G032082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G032082P00LogValue.lo = N3.frac (1688968252717) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G032082P00LogValue.hi = N3.frac (1688968252719) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1688968252717 : Int) * (2199023255552 : Int) = (1688968252717 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082P00LogValue.lo) = N3.frac (1688968252717) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1688968252719 : Int) * (2199023255552 : Int) = (1688968252719 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082P00LogValue.hi) = N3.frac (1688968252719) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G032082P00AtanValue.lo = N3.frac (212250057219) (137438953472) := rfl
  have hBridge37 : q11EdgeS000G032082P00AtanValue.hi = N3.frac (849000228877) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1688968252717 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-510055002835 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082P00LogValue.lo) - (1 : Rat)) = N3.frac (-510055002835) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (9542671415102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (4196911272380342065954816000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (20562660472918167 : Int) * (-510055002835 : Int) * (4196911272380342065954816000 : Int) = (-2097617569161883621981600689 : Int) * 9542671415102500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G032082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082P00LogValue.lo) - (1 : Rat))) = N3.frac (-2097617569161883621981600689) (4196911272380342065954816000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (3817068566041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (262306954523771379122176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (217800468750 : Int) * (212250057219 : Int) * (262306954523771379122176 : Int) = (23114080977256260703125 : Int) * 3817068566041 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS000G032082Y * q11EdgeS000G032082P00AtanValue.lo) = N3.frac (23114080977256260703125) (262306954523771379122176) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (4196911272380342065954816000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (262306954523771379122176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (4196911272380342065954816000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2097617569161883621981600689 : Int) * 262306954523771379122176 + (23114080977256260703125 : Int) * 4196911272380342065954816000) * (4196911272380342065954816000 : Int) = (-1727792273525783450731600689 : Int) * 4196911272380342065954816000 * 262306954523771379122176 := rfl
  have hBridge57 : ((q11EdgeS000G032082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G032082Y * q11EdgeS000G032082P00AtanValue.lo)) = N3.frac (-1727792273525783450731600689) (4196911272380342065954816000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1688968252719 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-510055002833 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082P00LogValue.hi) - (1 : Rat)) = N3.frac (-510055002833) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (9542671415102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (20984556361901710329774080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (20562660472918167 : Int) * (-510055002833 : Int) * (20984556361901710329774080000 : Int) = (-10488087845768292788962167111 : Int) * 9542671415102500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G032082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082P00LogValue.hi) - (1 : Rat))) = N3.frac (-10488087845768292788962167111) (20984556361901710329774080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (3817068566041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1049227818095085516488704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (217800468750 : Int) * (849000228877 : Int) * (1049227818095085516488704 : Int) = (92456323909133943046875 : Int) * 3817068566041 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G032082Y * q11EdgeS000G032082P00AtanValue.hi) = N3.frac (92456323909133943046875) (1049227818095085516488704) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (20984556361901710329774080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1049227818095085516488704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (20984556361901710329774080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-10488087845768292788962167111 : Int) * 1049227818095085516488704 + (92456323909133943046875 : Int) * 20984556361901710329774080000) * (20984556361901710329774080000 : Int) = (-8638961367585613928024667111 : Int) * 20984556361901710329774080000 * 1049227818095085516488704 := rfl
  have hBridge77 : ((q11EdgeS000G032082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G032082Y * q11EdgeS000G032082P00AtanValue.hi)) = N3.frac (-8638961367585613928024667111) (20984556361901710329774080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (4196911272380342065954816000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-452649001095 : Int) * 4196911272380342065954816000 ≤ (-1727792273525783450731600689 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4177306449271498160090382336 rfl
  have hInt80 : (-1727792273525783450731600689 : Int) * 1099511627776 < ((-452649001095 : Int)+1) * 4196911272380342065954816000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19604823108843905864433663 rfl
  have hBridge81 : (rdn ((q11EdgeS000G032082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G032082Y * q11EdgeS000G032082P00AtanValue.lo))) = N3.frac (-452649001095) 1099511627776 := root129_rdn_cert (-452649001095 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (20984556361901710329774080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-452649001091 : Int)-1) * 20984556361901710329774080000 < (-8638961367585613928024667111 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5545373215876178537154084863 rfl
  have hInt84 : (-8638961367585613928024667111 : Int) * 1099511627776 ≤ (-452649001091 : Int) * 20984556361901710329774080000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15439183146025531792619995136 rfl
  have hBridge85 : (rup ((q11EdgeS000G032082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G032082Y * q11EdgeS000G032082P00AtanValue.hi))) = N3.frac (-452649001091) 1099511627776 := root129_rup_cert (-452649001091 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G032082P00.g.lo = N3.frac (-452649001095) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-452649001095 : Int) * 1099511627776 = (-452649001095 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G032082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G032082Y * q11EdgeS000G032082P00AtanValue.lo))) = q11EdgeS000G032082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G032082P00.g.hi = N3.frac (-452649001091) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-452649001091 : Int) * 1099511627776 = (-452649001091 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G032082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G032082Y * q11EdgeS000G032082P00AtanValue.hi))) = q11EdgeS000G032082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G032082P00.l.lo = N3.frac (1688968252717) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1688968252717 : Int) * 2199023255552 = (1688968252717 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082P00LogValue.lo) = q11EdgeS000G032082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G032082P00.l.hi = N3.frac (1688968252719) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1688968252719 : Int) * 2199023255552 = (1688968252719 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082P00LogValue.hi) = q11EdgeS000G032082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G032082P00.a.lo = N3.frac (212250057219) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (212250057219 : Int) * 137438953472 = (212250057219 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS000G032082P00AtanValue.lo = q11EdgeS000G032082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G032082P00.a.hi = N3.frac (849000228877) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (849000228877 : Int) * 549755813888 = (849000228877 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G032082P00AtanValue.hi = q11EdgeS000G032082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G032082P00_exact : edge (q11EdgeS000G032082X - pinnedEdge 0) q11EdgeS000G032082Y = q11EdgeS000G032082P00 := by
  rw [q11EdgeS000G032082P00U_exact]
  exact q11EdgeS000G032082P00AtU_exact

end Li2Lean.P0.Q11Data
end
