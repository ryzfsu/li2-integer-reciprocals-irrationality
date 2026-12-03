/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G009.Coordinates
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
def q11EdgeS002G009082F03U : Rat := ((1850698352680999674861 : Rat) / 313977208394829445000)
def q11EdgeS002G009082F03LogArgument : Rat := ((3427505214035954947833243865304787715369321 : Rat) / 98581687391410157710469410639008025000000)
def q11EdgeS002G009082F03AtanArgument : Rat := ((1850698352680999674861 : Rat) / 49201843662500000000)
theorem q11EdgeS002G009082F03U_exact : q11EdgeS002G009082X + frequencyEdge 3 = q11EdgeS002G009082F03U := by
  have hBridge1 : q11EdgeS002G009082X = N3.frac (751778123299096617361) (313977208394829445000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (313977208394829445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (313977208394829445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751778123299096617361 : Int) * 2 + (7 : Int) * 313977208394829445000) * (313977208394829445000 : Int) = (1850698352680999674861 : Int) * 313977208394829445000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G009082X + frequencyEdge 3) = N3.frac (1850698352680999674861) (313977208394829445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G009082F03U = N3.frac (1850698352680999674861) (313977208394829445000) := rfl
  have hInt9 : (313977208394829445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (313977208394829445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1850698352680999674861 : Int) * 313977208394829445000 = (1850698352680999674861 : Int) * 313977208394829445000 := rfl
  have hBridge12 : (q11EdgeS002G009082X + frequencyEdge 3) = q11EdgeS002G009082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G009082F03LogArgument_exact : q11EdgeS002G009082F03U ^ 2 + q11EdgeS002G009082Y ^ 2 = q11EdgeS002G009082F03LogArgument := by
  have hBridge1 : q11EdgeS002G009082F03U = N3.frac (1850698352680999674861) (313977208394829445000) := rfl
  have hInt2 : (313977208394829445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (313977208394829445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (98581687391410157710469410639008025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1850698352680999674861 : Int) * (1850698352680999674861 : Int) * (98581687391410157710469410639008025000000 : Int) = (3425084392616165856419337615304787715369321 : Int) * 313977208394829445000 * 313977208394829445000 := rfl
  have hBridge6 : (q11EdgeS002G009082F03U * q11EdgeS002G009082F03U) = N3.frac (3425084392616165856419337615304787715369321) (98581687391410157710469410639008025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082F03U ^ 2) = (q11EdgeS002G009082F03U * q11EdgeS002G009082F03U) := pow_two q11EdgeS002G009082F03U
  have hBridge8 : (q11EdgeS002G009082F03U ^ 2) = N3.frac (3425084392616165856419337615304787715369321) (98581687391410157710469410639008025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082Y = N3.frac (9840368732500000) (62795441678965889) := rfl
  have hInt10 : (62795441678965889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62795441678965889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3943267495656406308418776425560321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9840368732500000 : Int) * (9840368732500000 : Int) * (3943267495656406308418776425560321 : Int) = (96832856791563656556250000000000 : Int) * 62795441678965889 * 62795441678965889 := rfl
  have hBridge14 : (q11EdgeS002G009082Y * q11EdgeS002G009082Y) = N3.frac (96832856791563656556250000000000) (3943267495656406308418776425560321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G009082Y ^ 2) = (q11EdgeS002G009082Y * q11EdgeS002G009082Y) := pow_two q11EdgeS002G009082Y
  have hBridge16 : (q11EdgeS002G009082Y ^ 2) = N3.frac (96832856791563656556250000000000) (3943267495656406308418776425560321) := hBridge15.trans hBridge14
  have hInt17 : (98581687391410157710469410639008025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3943267495656406308418776425560321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (98581687391410157710469410639008025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((3425084392616165856419337615304787715369321 : Int) * 3943267495656406308418776425560321 + (96832856791563656556250000000000 : Int) * 98581687391410157710469410639008025000000) * (98581687391410157710469410639008025000000 : Int) = (3427505214035954947833243865304787715369321 : Int) * 98581687391410157710469410639008025000000 * 3943267495656406308418776425560321 := rfl
  have hBridge21 : ((q11EdgeS002G009082F03U ^ 2) + (q11EdgeS002G009082Y ^ 2)) = N3.frac (3427505214035954947833243865304787715369321) (98581687391410157710469410639008025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G009082F03LogArgument = N3.frac (3427505214035954947833243865304787715369321) (98581687391410157710469410639008025000000) := rfl
  have hInt23 : (98581687391410157710469410639008025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (98581687391410157710469410639008025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3427505214035954947833243865304787715369321 : Int) * 98581687391410157710469410639008025000000 = (3427505214035954947833243865304787715369321 : Int) * 98581687391410157710469410639008025000000 := rfl
  have hBridge26 : ((q11EdgeS002G009082F03U ^ 2) + (q11EdgeS002G009082Y ^ 2)) = q11EdgeS002G009082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G009082F03AtanArgument_exact : q11EdgeS002G009082F03U / q11EdgeS002G009082Y = q11EdgeS002G009082F03AtanArgument := by
  have hBridge1 : q11EdgeS002G009082F03U = N3.frac (1850698352680999674861) (313977208394829445000) := rfl
  have hBridge2 : q11EdgeS002G009082Y = N3.frac (9840368732500000) (62795441678965889) := rfl
  have hInt3 : (313977208394829445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62795441678965889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49201843662500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (9840368732500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1850698352680999674861 : Int) * 62795441678965889 * (49201843662500000000 : Int) = (1850698352680999674861 : Int) * 313977208394829445000 * (9840368732500000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G009082F03U / q11EdgeS002G009082Y) = N3.frac (1850698352680999674861) (49201843662500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G009082F03AtanArgument = N3.frac (1850698352680999674861) (49201843662500000000) := rfl
  have hInt10 : (49201843662500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (49201843662500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1850698352680999674861 : Int) * 49201843662500000000 = (1850698352680999674861 : Int) * 49201843662500000000 := rfl
  have hBridge13 : (q11EdgeS002G009082F03U / q11EdgeS002G009082Y) = q11EdgeS002G009082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G009082F03LogK : Int := 5
def q11EdgeS002G009082F03LogDown : Rat := ((74664084125 : Rat) / 68719476736)
def q11EdgeS002G009082F03LogUp : Rat := ((1194625346001 : Rat) / 1099511627776)
def q11EdgeS002G009082F03LogY : Rat := ((5944607389 : Rat) / 143383560861)
theorem q11EdgeS002G009082F03LogK_exact : logRed q11EdgeS002G009082F03LogArgument = q11EdgeS002G009082F03LogK := by
  have hBridge1 : q11EdgeS002G009082F03LogArgument = N3.frac (3427505214035954947833243865304787715369321) (98581687391410157710469410639008025000000) := rfl
  have hInt2 : (98581687391410157710469410639008025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (342272565421507355010590873870411885081 : Int) * 3427505214035954947833243865304787715369321 + (-11900191948894351460743755058034673301429 : Int) * 98581687391410157710469410639008025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G009082F03LogArgument.num = (3427505214035954947833243865304787715369321 : Int) ∧ q11EdgeS002G009082F03LogArgument.den = (98581687391410157710469410639008025000000 : Nat) := N3.canonical hInt2 (342272565421507355010590873870411885081) (-11900191948894351460743755058034673301429) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 3427505214035954947833243865304787715369321 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (3427505214035954947833243865304787715369321 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 3427505214035954947833243865304787715369321 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 98581687391410157710469410639008025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (98581687391410157710469410639008025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 98581687391410157710469410639008025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (98581687391410157710469410639008025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3154613996525125046735021140448256800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3427505214035954947833243865304787715369321 : Int) * 1 * (3154613996525125046735021140448256800000000 : Int) = (3427505214035954947833243865304787715369321 : Int) * 98581687391410157710469410639008025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS002G009082F03LogArgument / pow2z (5 : Int)) = N3.frac (3427505214035954947833243865304787715369321) (3154613996525125046735021140448256800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3154613996525125046735021140448256800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3154613996525125046735021140448256799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (3427505214035954947833243865304787715369321 : Int) * 3 ≤ (4 : Int) * 3154613996525125046735021140448256800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2335940343992635343440352965878664053892037 rfl
  have hBridge42 : (q11EdgeS002G009082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (3154613996525125046735021140448256800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3154613996525125046735021140448256799999999 rfl
  have hInt45 : (2 : Int) * 3154613996525125046735021140448256800000000 ≤ (3427505214035954947833243865304787715369321 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3973287649057614750029689315017849546107963 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G009082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (141 : Int) - 136 = 5 := rfl
  have he : (Nat.log2 q11EdgeS002G009082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G009082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 3427505214035954947833243865304787715369321 : Int) - (Nat.log2 98581687391410157710469410639008025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G009082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS002G009082F03LogDown_exact : rdn (q11EdgeS002G009082F03LogArgument / pow2z q11EdgeS002G009082F03LogK) = q11EdgeS002G009082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G009082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G009082F03LogK]
  have hBridge8 : pow2z q11EdgeS002G009082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082F03LogArgument = N3.frac (3427505214035954947833243865304787715369321) (98581687391410157710469410639008025000000) := rfl
  have hInt10 : (98581687391410157710469410639008025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3154613996525125046735021140448256800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3427505214035954947833243865304787715369321 : Int) * 1 * (3154613996525125046735021140448256800000000 : Int) = (3427505214035954947833243865304787715369321 : Int) * 98581687391410157710469410639008025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G009082F03LogArgument / pow2z q11EdgeS002G009082F03LogK) = N3.frac (3427505214035954947833243865304787715369321) (3154613996525125046735021140448256800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3154613996525125046735021140448256800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1194625346000 : Int) * 3154613996525125046735021140448256800000000 ≤ (3427505214035954947833243865304787715369321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 129800633640326322319856494997505721860096 rfl
  have hInt18 : (3427505214035954947833243865304787715369321 : Int) * 1099511627776 < ((1194625346000 : Int)+1) * 3154613996525125046735021140448256800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3024813362884798724415164645450751078139903 rfl
  have hBridge19 : (rdn (q11EdgeS002G009082F03LogArgument / pow2z q11EdgeS002G009082F03LogK)) = N3.frac (1194625346000) 1099511627776 := root129_rdn_cert (1194625346000 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G009082F03LogDown = N3.frac (74664084125) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1194625346000 : Int) * 68719476736 = (74664084125 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G009082F03LogArgument / pow2z q11EdgeS002G009082F03LogK)) = q11EdgeS002G009082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G009082F03LogUp_exact : rup (q11EdgeS002G009082F03LogArgument / pow2z q11EdgeS002G009082F03LogK) = q11EdgeS002G009082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G009082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G009082F03LogK]
  have hBridge8 : pow2z q11EdgeS002G009082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082F03LogArgument = N3.frac (3427505214035954947833243865304787715369321) (98581687391410157710469410639008025000000) := rfl
  have hInt10 : (98581687391410157710469410639008025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3154613996525125046735021140448256800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3427505214035954947833243865304787715369321 : Int) * 1 * (3154613996525125046735021140448256800000000 : Int) = (3427505214035954947833243865304787715369321 : Int) * 98581687391410157710469410639008025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G009082F03LogArgument / pow2z q11EdgeS002G009082F03LogK) = N3.frac (3427505214035954947833243865304787715369321) (3154613996525125046735021140448256800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3154613996525125046735021140448256800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1194625346001 : Int)-1) * 3154613996525125046735021140448256800000000 < (3427505214035954947833243865304787715369321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 129800633640326322319856494997505721860095 rfl
  have hInt18 : (3427505214035954947833243865304787715369321 : Int) * 1099511627776 ≤ (1194625346001 : Int) * 3154613996525125046735021140448256800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3024813362884798724415164645450751078139904 rfl
  have hBridge19 : (rup (q11EdgeS002G009082F03LogArgument / pow2z q11EdgeS002G009082F03LogK)) = N3.frac (1194625346001) 1099511627776 := root129_rup_cert (1194625346001 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G009082F03LogUp = N3.frac (1194625346001) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1194625346001 : Int) * 1099511627776 = (1194625346001 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G009082F03LogArgument / pow2z q11EdgeS002G009082F03LogK)) = q11EdgeS002G009082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G009082F03LogY_exact : logCoordinate q11EdgeS002G009082F03LogDown = q11EdgeS002G009082F03LogY := by
  have hBridge1 : q11EdgeS002G009082F03LogDown = N3.frac (74664084125) (68719476736) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((74664084125 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (5944607389 : Int) * 68719476736 * 1 := rfl
  have hBridge7 : (q11EdgeS002G009082F03LogDown - (1 : Rat)) = N3.frac (5944607389) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((74664084125 : Int) * 1 + (1 : Int) * 68719476736) * (68719476736 : Int) = (143383560861 : Int) * 68719476736 * 1 := rfl
  have hBridge13 : (q11EdgeS002G009082F03LogDown + (1 : Rat)) = N3.frac (143383560861) (68719476736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (143383560861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (143383560861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5944607389 : Int) * 68719476736 * (143383560861 : Int) = (5944607389 : Int) * 68719476736 * (143383560861 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G009082F03LogDown - (1 : Rat)) / (q11EdgeS002G009082F03LogDown + (1 : Rat))) = N3.frac (5944607389) (143383560861) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G009082F03LogDown = ((q11EdgeS002G009082F03LogDown - (1 : Rat)) / (q11EdgeS002G009082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G009082F03LogDown = N3.frac (5944607389) (143383560861) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G009082F03LogY = N3.frac (5944607389) (143383560861) := rfl
  have hInt23 : (143383560861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (143383560861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5944607389 : Int) * 143383560861 = (5944607389 : Int) * 143383560861 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G009082F03LogDown = q11EdgeS002G009082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G009082F03LogH0 : Rat := ((67372718511192781246175091072759052727419504544160912003947228816676635002869688480243239696046147804918336493372 : Rat) / 67334098744228159333441260963388167752549242598109436833449178072320911682998052689237645855297011417932487527685)
def q11EdgeS002G009082F03LogH1 : Rat := ((1092856890726413455494642380015659304793666960010884589131258205040568910978234360395819647 : Rat) / 3275188709490453118365096958243943194615546003416506915026688953633899134338555074796747485)
def q11EdgeS002G009082F03LogH2 : Rat := ((31900772748547292033015812055669665545556783699390456426368813113312 : Rat) / 159308007129051239382970785093812973369965754363127404856455768951285)
def q11EdgeS002G009082F03LogH3 : Rat := ((1551850636897090133550115673517476662233263437 : Rat) / 10848430652757581325629261835463721587344802719)
def q11EdgeS002G009082F03LogH4 : Rat := ((8387605407039451194460 : Rat) / 75382433592327000558177)
def q11EdgeS002G009082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G009082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G009082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G009082F03LogP1 : Rat := ((35338357009353397321 : Rat) / 20558845525180091061321)
def q11EdgeS002G009082F03LogP2 : Rat := ((1248799476120516387472169235444489977041 : Rat) / 422666129328217454245295915667417724182265041)
def q11EdgeS002G009082F03LogP3 : Rat := ((44130521720240300799253685458273226180461772432466640907161 : Rat) / 8689527661584613057252951914207980365634495692534222083079405579161)
def q11EdgeS002G009082F03LogP4 : Rat := ((1559500131558876179063840011262141450671693990113622751780804406959908707115681 : Rat) / 178646656881297442819914379540578719706302509277264013546910306561849043691193913170731681)
def q11EdgeS002G009082F03LogP5 : Rat := ((55110172405161157287175844115892012617646135690825347583413011412433762498746179331657384302490601 : Rat) / 3672769022412445054551341507093900059229958687169605645460864258490231546345348328503871592107109713705408410601)
def q11EdgeS002G009082F03LogP6 : Rat := ((1947502947300600957681653996286871483340381607056017320448304566103247623015504917853852827787318596107340041021079921 : Rat) / 75507890981444153585304377091536931820993931213723549962169183829518420373277316072320419205837573449376538265632726870727893837463921)
theorem q11EdgeS002G009082F03LogH6_exact : hsum (q11EdgeS002G009082F03LogY ^ 2) 6 0 = q11EdgeS002G009082F03LogH6 := by
  have hBridge1 : q11EdgeS002G009082F03LogY = N3.frac (5944607389) (143383560861) := rfl
  have hInt2 : (143383560861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (143383560861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (20558845525180091061321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5944607389 : Int) * (5944607389 : Int) * (20558845525180091061321 : Int) = (35338357009353397321 : Int) * 143383560861 * 143383560861 := rfl
  have hBridge6 : (q11EdgeS002G009082F03LogY * q11EdgeS002G009082F03LogY) = N3.frac (35338357009353397321) (20558845525180091061321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082F03LogY ^ 2) = (q11EdgeS002G009082F03LogY * q11EdgeS002G009082F03LogY) := pow_two q11EdgeS002G009082F03LogY
  have hBridge8 : (q11EdgeS002G009082F03LogY ^ 2) = N3.frac (35338357009353397321) (20558845525180091061321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G009082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G009082F03LogH5_exact : hsum (q11EdgeS002G009082F03LogY ^ 2) 5 1 = q11EdgeS002G009082F03LogH5 := by
  have hBridge1 : q11EdgeS002G009082F03LogY = N3.frac (5944607389) (143383560861) := rfl
  have hInt2 : (143383560861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (143383560861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (20558845525180091061321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5944607389 : Int) * (5944607389 : Int) * (20558845525180091061321 : Int) = (35338357009353397321 : Int) * 143383560861 * 143383560861 := rfl
  have hBridge6 : (q11EdgeS002G009082F03LogY * q11EdgeS002G009082F03LogY) = N3.frac (35338357009353397321) (20558845525180091061321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082F03LogY ^ 2) = (q11EdgeS002G009082F03LogY * q11EdgeS002G009082F03LogY) := pow_two q11EdgeS002G009082F03LogY
  have hBridge8 : (q11EdgeS002G009082F03LogY ^ 2) = N3.frac (35338357009353397321) (20558845525180091061321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G009082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (20558845525180091061321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35338357009353397321 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 20558845525180091061321 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G009082F03LogY ^ 2) * q11EdgeS002G009082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G009082F03LogY ^ 2) * q11EdgeS002G009082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G009082F03LogY ^ 2) * q11EdgeS002G009082F03LogH6)) = q11EdgeS002G009082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G009082F03LogY ^ 2) 5 0 q11EdgeS002G009082F03LogH6 q11EdgeS002G009082F03LogH5 q11EdgeS002G009082F03LogH6_exact hBridge32
theorem q11EdgeS002G009082F03LogH4_exact : hsum (q11EdgeS002G009082F03LogY ^ 2) 4 2 = q11EdgeS002G009082F03LogH4 := by
  have hBridge1 : q11EdgeS002G009082F03LogY = N3.frac (5944607389) (143383560861) := rfl
  have hInt2 : (143383560861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (143383560861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (20558845525180091061321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5944607389 : Int) * (5944607389 : Int) * (20558845525180091061321 : Int) = (35338357009353397321 : Int) * 143383560861 * 143383560861 := rfl
  have hBridge6 : (q11EdgeS002G009082F03LogY * q11EdgeS002G009082F03LogY) = N3.frac (35338357009353397321) (20558845525180091061321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082F03LogY ^ 2) = (q11EdgeS002G009082F03LogY * q11EdgeS002G009082F03LogY) := pow_two q11EdgeS002G009082F03LogY
  have hBridge8 : (q11EdgeS002G009082F03LogY ^ 2) = N3.frac (35338357009353397321) (20558845525180091061321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082F03LogH4 = N3.frac (8387605407039451194460) (75382433592327000558177) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G009082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (20558845525180091061321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (226147300776981001674531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35338357009353397321 : Int) * (1 : Int) * (226147300776981001674531 : Int) = (35338357009353397321 : Int) * 20558845525180091061321 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G009082F03LogY ^ 2) * q11EdgeS002G009082F03LogH5) = N3.frac (35338357009353397321) (226147300776981001674531) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (226147300776981001674531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (75382433592327000558177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 226147300776981001674531 + (35338357009353397321 : Int) * 9) * (75382433592327000558177 : Int) = (8387605407039451194460 : Int) * 9 * 226147300776981001674531 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G009082F03LogY ^ 2) * q11EdgeS002G009082F03LogH5)) = N3.frac (8387605407039451194460) (75382433592327000558177) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (75382433592327000558177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (75382433592327000558177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8387605407039451194460 : Int) * 75382433592327000558177 = (8387605407039451194460 : Int) * 75382433592327000558177 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G009082F03LogY ^ 2) * q11EdgeS002G009082F03LogH5)) = q11EdgeS002G009082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G009082F03LogY ^ 2) 4 1 q11EdgeS002G009082F03LogH5 q11EdgeS002G009082F03LogH4 q11EdgeS002G009082F03LogH5_exact hBridge32
theorem q11EdgeS002G009082F03LogH3_exact : hsum (q11EdgeS002G009082F03LogY ^ 2) 3 3 = q11EdgeS002G009082F03LogH3 := by
  have hBridge1 : q11EdgeS002G009082F03LogY = N3.frac (5944607389) (143383560861) := rfl
  have hInt2 : (143383560861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (143383560861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (20558845525180091061321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5944607389 : Int) * (5944607389 : Int) * (20558845525180091061321 : Int) = (35338357009353397321 : Int) * 143383560861 * 143383560861 := rfl
  have hBridge6 : (q11EdgeS002G009082F03LogY * q11EdgeS002G009082F03LogY) = N3.frac (35338357009353397321) (20558845525180091061321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082F03LogY ^ 2) = (q11EdgeS002G009082F03LogY * q11EdgeS002G009082F03LogY) := pow_two q11EdgeS002G009082F03LogY
  have hBridge8 : (q11EdgeS002G009082F03LogY ^ 2) = N3.frac (35338357009353397321) (20558845525180091061321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082F03LogH3 = N3.frac (1551850636897090133550115673517476662233263437) (10848430652757581325629261835463721587344802719) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G009082F03LogH4 = N3.frac (8387605407039451194460) (75382433592327000558177) := rfl
  have hInt19 : (20558845525180091061321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (75382433592327000558177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1549775807536797332232751690780531655334971817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35338357009353397321 : Int) * (8387605407039451194460 : Int) * (1549775807536797332232751690780531655334971817 : Int) = (296404194327543045337711819563572414041660 : Int) * 20558845525180091061321 * 75382433592327000558177 := rfl
  have hBridge23 : ((q11EdgeS002G009082F03LogY ^ 2) * q11EdgeS002G009082F03LogH4) = N3.frac (296404194327543045337711819563572414041660) (1549775807536797332232751690780531655334971817) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1549775807536797332232751690780531655334971817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10848430652757581325629261835463721587344802719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1549775807536797332232751690780531655334971817 + (296404194327543045337711819563572414041660 : Int) * 7) * (10848430652757581325629261835463721587344802719 : Int) = (1551850636897090133550115673517476662233263437 : Int) * 7 * 1549775807536797332232751690780531655334971817 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G009082F03LogY ^ 2) * q11EdgeS002G009082F03LogH4)) = N3.frac (1551850636897090133550115673517476662233263437) (10848430652757581325629261835463721587344802719) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10848430652757581325629261835463721587344802719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10848430652757581325629261835463721587344802719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1551850636897090133550115673517476662233263437 : Int) * 10848430652757581325629261835463721587344802719 = (1551850636897090133550115673517476662233263437 : Int) * 10848430652757581325629261835463721587344802719 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G009082F03LogY ^ 2) * q11EdgeS002G009082F03LogH4)) = q11EdgeS002G009082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G009082F03LogY ^ 2) 3 2 q11EdgeS002G009082F03LogH4 q11EdgeS002G009082F03LogH3 q11EdgeS002G009082F03LogH4_exact hBridge32
theorem q11EdgeS002G009082F03LogH2_exact : hsum (q11EdgeS002G009082F03LogY ^ 2) 2 4 = q11EdgeS002G009082F03LogH2 := by
  have hBridge1 : q11EdgeS002G009082F03LogY = N3.frac (5944607389) (143383560861) := rfl
  have hInt2 : (143383560861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (143383560861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (20558845525180091061321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5944607389 : Int) * (5944607389 : Int) * (20558845525180091061321 : Int) = (35338357009353397321 : Int) * 143383560861 * 143383560861 := rfl
  have hBridge6 : (q11EdgeS002G009082F03LogY * q11EdgeS002G009082F03LogY) = N3.frac (35338357009353397321) (20558845525180091061321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082F03LogY ^ 2) = (q11EdgeS002G009082F03LogY * q11EdgeS002G009082F03LogY) := pow_two q11EdgeS002G009082F03LogY
  have hBridge8 : (q11EdgeS002G009082F03LogY ^ 2) = N3.frac (35338357009353397321) (20558845525180091061321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082F03LogH2 = N3.frac (31900772748547292033015812055669665545556783699390456426368813113312) (159308007129051239382970785093812973369965754363127404856455768951285) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G009082F03LogH3 = N3.frac (1551850636897090133550115673517476662233263437) (10848430652757581325629261835463721587344802719) := rfl
  have hInt19 : (20558845525180091061321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10848430652757581325629261835463721587344802719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (31861601425810247876594157018762594673993150872625480971291153790257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35338357009353397321 : Int) * (1551850636897090133550115673517476662233263437 : Int) * (31861601425810247876594157018762594673993150872625480971291153790257 : Int) = (7834264547408831284331007381414174312726565352995091015531864611 : Int) * 20558845525180091061321 * 10848430652757581325629261835463721587344802719 := rfl
  have hBridge23 : ((q11EdgeS002G009082F03LogY ^ 2) * q11EdgeS002G009082F03LogH3) = N3.frac (7834264547408831284331007381414174312726565352995091015531864611) (31861601425810247876594157018762594673993150872625480971291153790257) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (31861601425810247876594157018762594673993150872625480971291153790257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (159308007129051239382970785093812973369965754363127404856455768951285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 31861601425810247876594157018762594673993150872625480971291153790257 + (7834264547408831284331007381414174312726565352995091015531864611 : Int) * 5) * (159308007129051239382970785093812973369965754363127404856455768951285 : Int) = (31900772748547292033015812055669665545556783699390456426368813113312 : Int) * 5 * 31861601425810247876594157018762594673993150872625480971291153790257 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G009082F03LogY ^ 2) * q11EdgeS002G009082F03LogH3)) = N3.frac (31900772748547292033015812055669665545556783699390456426368813113312) (159308007129051239382970785093812973369965754363127404856455768951285) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (159308007129051239382970785093812973369965754363127404856455768951285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (159308007129051239382970785093812973369965754363127404856455768951285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (31900772748547292033015812055669665545556783699390456426368813113312 : Int) * 159308007129051239382970785093812973369965754363127404856455768951285 = (31900772748547292033015812055669665545556783699390456426368813113312 : Int) * 159308007129051239382970785093812973369965754363127404856455768951285 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G009082F03LogY ^ 2) * q11EdgeS002G009082F03LogH3)) = q11EdgeS002G009082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G009082F03LogY ^ 2) 2 3 q11EdgeS002G009082F03LogH3 q11EdgeS002G009082F03LogH2 q11EdgeS002G009082F03LogH3_exact hBridge32
theorem q11EdgeS002G009082F03LogH1_exact : hsum (q11EdgeS002G009082F03LogY ^ 2) 1 5 = q11EdgeS002G009082F03LogH1 := by
  have hBridge1 : q11EdgeS002G009082F03LogY = N3.frac (5944607389) (143383560861) := rfl
  have hInt2 : (143383560861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (143383560861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (20558845525180091061321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5944607389 : Int) * (5944607389 : Int) * (20558845525180091061321 : Int) = (35338357009353397321 : Int) * 143383560861 * 143383560861 := rfl
  have hBridge6 : (q11EdgeS002G009082F03LogY * q11EdgeS002G009082F03LogY) = N3.frac (35338357009353397321) (20558845525180091061321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082F03LogY ^ 2) = (q11EdgeS002G009082F03LogY * q11EdgeS002G009082F03LogY) := pow_two q11EdgeS002G009082F03LogY
  have hBridge8 : (q11EdgeS002G009082F03LogY ^ 2) = N3.frac (35338357009353397321) (20558845525180091061321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082F03LogH1 = N3.frac (1092856890726413455494642380015659304793666960010884589131258205040568910978234360395819647) (3275188709490453118365096958243943194615546003416506915026688953633899134338555074796747485) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G009082F03LogH2 = N3.frac (31900772748547292033015812055669665545556783699390456426368813113312) (159308007129051239382970785093812973369965754363127404856455768951285) := rfl
  have hInt19 : (20558845525180091061321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (159308007129051239382970785093812973369965754363127404856455768951285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3275188709490453118365096958243943194615546003416506915026688953633899134338555074796747485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35338357009353397321 : Int) * (31900772748547292033015812055669665545556783699390456426368813113312 : Int) * (3275188709490453118365096958243943194615546003416506915026688953633899134338555074796747485 : Int) = (1127320896262416039610060601011573255151625538715617455695220495935866198716002130237152 : Int) * 20558845525180091061321 * 159308007129051239382970785093812973369965754363127404856455768951285 := rfl
  have hBridge23 : ((q11EdgeS002G009082F03LogY ^ 2) * q11EdgeS002G009082F03LogH2) = N3.frac (1127320896262416039610060601011573255151625538715617455695220495935866198716002130237152) (3275188709490453118365096958243943194615546003416506915026688953633899134338555074796747485) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3275188709490453118365096958243943194615546003416506915026688953633899134338555074796747485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3275188709490453118365096958243943194615546003416506915026688953633899134338555074796747485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3275188709490453118365096958243943194615546003416506915026688953633899134338555074796747485 + (1127320896262416039610060601011573255151625538715617455695220495935866198716002130237152 : Int) * 3) * (3275188709490453118365096958243943194615546003416506915026688953633899134338555074796747485 : Int) = (1092856890726413455494642380015659304793666960010884589131258205040568910978234360395819647 : Int) * 3 * 3275188709490453118365096958243943194615546003416506915026688953633899134338555074796747485 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G009082F03LogY ^ 2) * q11EdgeS002G009082F03LogH2)) = N3.frac (1092856890726413455494642380015659304793666960010884589131258205040568910978234360395819647) (3275188709490453118365096958243943194615546003416506915026688953633899134338555074796747485) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3275188709490453118365096958243943194615546003416506915026688953633899134338555074796747485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3275188709490453118365096958243943194615546003416506915026688953633899134338555074796747485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1092856890726413455494642380015659304793666960010884589131258205040568910978234360395819647 : Int) * 3275188709490453118365096958243943194615546003416506915026688953633899134338555074796747485 = (1092856890726413455494642380015659304793666960010884589131258205040568910978234360395819647 : Int) * 3275188709490453118365096958243943194615546003416506915026688953633899134338555074796747485 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G009082F03LogY ^ 2) * q11EdgeS002G009082F03LogH2)) = q11EdgeS002G009082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G009082F03LogY ^ 2) 1 4 q11EdgeS002G009082F03LogH2 q11EdgeS002G009082F03LogH1 q11EdgeS002G009082F03LogH2_exact hBridge32
theorem q11EdgeS002G009082F03LogH0_exact : hsum (q11EdgeS002G009082F03LogY ^ 2) 0 6 = q11EdgeS002G009082F03LogH0 := by
  have hBridge1 : q11EdgeS002G009082F03LogY = N3.frac (5944607389) (143383560861) := rfl
  have hInt2 : (143383560861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (143383560861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (20558845525180091061321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5944607389 : Int) * (5944607389 : Int) * (20558845525180091061321 : Int) = (35338357009353397321 : Int) * 143383560861 * 143383560861 := rfl
  have hBridge6 : (q11EdgeS002G009082F03LogY * q11EdgeS002G009082F03LogY) = N3.frac (35338357009353397321) (20558845525180091061321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082F03LogY ^ 2) = (q11EdgeS002G009082F03LogY * q11EdgeS002G009082F03LogY) := pow_two q11EdgeS002G009082F03LogY
  have hBridge8 : (q11EdgeS002G009082F03LogY ^ 2) = N3.frac (35338357009353397321) (20558845525180091061321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082F03LogH0 = N3.frac (67372718511192781246175091072759052727419504544160912003947228816676635002869688480243239696046147804918336493372) (67334098744228159333441260963388167752549242598109436833449178072320911682998052689237645855297011417932487527685) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G009082F03LogH1 = N3.frac (1092856890726413455494642380015659304793666960010884589131258205040568910978234360395819647) (3275188709490453118365096958243943194615546003416506915026688953633899134338555074796747485) := rfl
  have hInt19 : (20558845525180091061321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3275188709490453118365096958243943194615546003416506915026688953633899134338555074796747485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (67334098744228159333441260963388167752549242598109436833449178072320911682998052689237645855297011417932487527685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35338357009353397321 : Int) * (1092856890726413455494642380015659304793666960010884589131258205040568910978234360395819647 : Int) * (67334098744228159333441260963388167752549242598109436833449178072320911682998052689237645855297011417932487527685 : Int) = (38619766964621912733830109370884974870261946051475170498050744355723319871635791005593840749136386985848965687 : Int) * 20558845525180091061321 * 3275188709490453118365096958243943194615546003416506915026688953633899134338555074796747485 := rfl
  have hBridge23 : ((q11EdgeS002G009082F03LogY ^ 2) * q11EdgeS002G009082F03LogH1) = N3.frac (38619766964621912733830109370884974870261946051475170498050744355723319871635791005593840749136386985848965687) (67334098744228159333441260963388167752549242598109436833449178072320911682998052689237645855297011417932487527685) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (67334098744228159333441260963388167752549242598109436833449178072320911682998052689237645855297011417932487527685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (67334098744228159333441260963388167752549242598109436833449178072320911682998052689237645855297011417932487527685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 67334098744228159333441260963388167752549242598109436833449178072320911682998052689237645855297011417932487527685 + (38619766964621912733830109370884974870261946051475170498050744355723319871635791005593840749136386985848965687 : Int) * 1) * (67334098744228159333441260963388167752549242598109436833449178072320911682998052689237645855297011417932487527685 : Int) = (67372718511192781246175091072759052727419504544160912003947228816676635002869688480243239696046147804918336493372 : Int) * 1 * 67334098744228159333441260963388167752549242598109436833449178072320911682998052689237645855297011417932487527685 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G009082F03LogY ^ 2) * q11EdgeS002G009082F03LogH1)) = N3.frac (67372718511192781246175091072759052727419504544160912003947228816676635002869688480243239696046147804918336493372) (67334098744228159333441260963388167752549242598109436833449178072320911682998052689237645855297011417932487527685) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (67334098744228159333441260963388167752549242598109436833449178072320911682998052689237645855297011417932487527685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (67334098744228159333441260963388167752549242598109436833449178072320911682998052689237645855297011417932487527685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (67372718511192781246175091072759052727419504544160912003947228816676635002869688480243239696046147804918336493372 : Int) * 67334098744228159333441260963388167752549242598109436833449178072320911682998052689237645855297011417932487527685 = (67372718511192781246175091072759052727419504544160912003947228816676635002869688480243239696046147804918336493372 : Int) * 67334098744228159333441260963388167752549242598109436833449178072320911682998052689237645855297011417932487527685 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G009082F03LogY ^ 2) * q11EdgeS002G009082F03LogH1)) = q11EdgeS002G009082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G009082F03LogY ^ 2) 0 5 q11EdgeS002G009082F03LogH1 q11EdgeS002G009082F03LogH0 q11EdgeS002G009082F03LogH1_exact hBridge32
theorem q11EdgeS002G009082F03LogP0_exact : (q11EdgeS002G009082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G009082F03LogP0 := by
  have hBridge1 : q11EdgeS002G009082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G009082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G009082F03LogP1_exact : (q11EdgeS002G009082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G009082F03LogP1 := by
  have hBridge1 : q11EdgeS002G009082F03LogP1 = N3.frac (35338357009353397321) (20558845525180091061321) := rfl
  have hBridge2 : q11EdgeS002G009082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G009082F03LogY = N3.frac (5944607389) (143383560861) := rfl
  have hInt4 : (143383560861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (143383560861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (20558845525180091061321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5944607389 : Int) * (5944607389 : Int) * (20558845525180091061321 : Int) = (35338357009353397321 : Int) * 143383560861 * 143383560861 := rfl
  have hBridge8 : (q11EdgeS002G009082F03LogY * q11EdgeS002G009082F03LogY) = N3.frac (35338357009353397321) (20558845525180091061321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082F03LogY ^ 2) = (q11EdgeS002G009082F03LogY * q11EdgeS002G009082F03LogY) := pow_two q11EdgeS002G009082F03LogY
  have hBridge10 : (q11EdgeS002G009082F03LogY ^ 2) = N3.frac (35338357009353397321) (20558845525180091061321) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (20558845525180091061321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (20558845525180091061321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (35338357009353397321 : Int) * (20558845525180091061321 : Int) = (35338357009353397321 : Int) * 1 * 20558845525180091061321 := rfl
  have hBridge15 : (q11EdgeS002G009082F03LogP0 * (q11EdgeS002G009082F03LogY ^ 2)) = N3.frac (35338357009353397321) (20558845525180091061321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (20558845525180091061321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (20558845525180091061321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (35338357009353397321 : Int) * 20558845525180091061321 = (35338357009353397321 : Int) * 20558845525180091061321 := rfl
  have hBridge19 : (q11EdgeS002G009082F03LogP0 * (q11EdgeS002G009082F03LogY ^ 2)) = q11EdgeS002G009082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082F03LogY ^ 2) 0 q11EdgeS002G009082F03LogP0 q11EdgeS002G009082F03LogP1 q11EdgeS002G009082F03LogP0_exact hBridge19
theorem q11EdgeS002G009082F03LogP2_exact : (q11EdgeS002G009082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G009082F03LogP2 := by
  have hBridge1 : q11EdgeS002G009082F03LogP2 = N3.frac (1248799476120516387472169235444489977041) (422666129328217454245295915667417724182265041) := rfl
  have hBridge2 : q11EdgeS002G009082F03LogP1 = N3.frac (35338357009353397321) (20558845525180091061321) := rfl
  have hBridge3 : q11EdgeS002G009082F03LogY = N3.frac (5944607389) (143383560861) := rfl
  have hInt4 : (143383560861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (143383560861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (20558845525180091061321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5944607389 : Int) * (5944607389 : Int) * (20558845525180091061321 : Int) = (35338357009353397321 : Int) * 143383560861 * 143383560861 := rfl
  have hBridge8 : (q11EdgeS002G009082F03LogY * q11EdgeS002G009082F03LogY) = N3.frac (35338357009353397321) (20558845525180091061321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082F03LogY ^ 2) = (q11EdgeS002G009082F03LogY * q11EdgeS002G009082F03LogY) := pow_two q11EdgeS002G009082F03LogY
  have hBridge10 : (q11EdgeS002G009082F03LogY ^ 2) = N3.frac (35338357009353397321) (20558845525180091061321) := hBridge9.trans hBridge8
  have hInt11 : (20558845525180091061321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (20558845525180091061321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (422666129328217454245295915667417724182265041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35338357009353397321 : Int) * (35338357009353397321 : Int) * (422666129328217454245295915667417724182265041 : Int) = (1248799476120516387472169235444489977041 : Int) * 20558845525180091061321 * 20558845525180091061321 := rfl
  have hBridge15 : (q11EdgeS002G009082F03LogP1 * (q11EdgeS002G009082F03LogY ^ 2)) = N3.frac (1248799476120516387472169235444489977041) (422666129328217454245295915667417724182265041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (422666129328217454245295915667417724182265041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (422666129328217454245295915667417724182265041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1248799476120516387472169235444489977041 : Int) * 422666129328217454245295915667417724182265041 = (1248799476120516387472169235444489977041 : Int) * 422666129328217454245295915667417724182265041 := rfl
  have hBridge19 : (q11EdgeS002G009082F03LogP1 * (q11EdgeS002G009082F03LogY ^ 2)) = q11EdgeS002G009082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082F03LogY ^ 2) 1 q11EdgeS002G009082F03LogP1 q11EdgeS002G009082F03LogP2 q11EdgeS002G009082F03LogP1_exact hBridge19
theorem q11EdgeS002G009082F03LogP3_exact : (q11EdgeS002G009082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G009082F03LogP3 := by
  have hBridge1 : q11EdgeS002G009082F03LogP3 = N3.frac (44130521720240300799253685458273226180461772432466640907161) (8689527661584613057252951914207980365634495692534222083079405579161) := rfl
  have hBridge2 : q11EdgeS002G009082F03LogP2 = N3.frac (1248799476120516387472169235444489977041) (422666129328217454245295915667417724182265041) := rfl
  have hBridge3 : q11EdgeS002G009082F03LogY = N3.frac (5944607389) (143383560861) := rfl
  have hInt4 : (143383560861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (143383560861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (20558845525180091061321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5944607389 : Int) * (5944607389 : Int) * (20558845525180091061321 : Int) = (35338357009353397321 : Int) * 143383560861 * 143383560861 := rfl
  have hBridge8 : (q11EdgeS002G009082F03LogY * q11EdgeS002G009082F03LogY) = N3.frac (35338357009353397321) (20558845525180091061321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082F03LogY ^ 2) = (q11EdgeS002G009082F03LogY * q11EdgeS002G009082F03LogY) := pow_two q11EdgeS002G009082F03LogY
  have hBridge10 : (q11EdgeS002G009082F03LogY ^ 2) = N3.frac (35338357009353397321) (20558845525180091061321) := hBridge9.trans hBridge8
  have hInt11 : (422666129328217454245295915667417724182265041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (20558845525180091061321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8689527661584613057252951914207980365634495692534222083079405579161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1248799476120516387472169235444489977041 : Int) * (35338357009353397321 : Int) * (8689527661584613057252951914207980365634495692534222083079405579161 : Int) = (44130521720240300799253685458273226180461772432466640907161 : Int) * 422666129328217454245295915667417724182265041 * 20558845525180091061321 := rfl
  have hBridge15 : (q11EdgeS002G009082F03LogP2 * (q11EdgeS002G009082F03LogY ^ 2)) = N3.frac (44130521720240300799253685458273226180461772432466640907161) (8689527661584613057252951914207980365634495692534222083079405579161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8689527661584613057252951914207980365634495692534222083079405579161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (8689527661584613057252951914207980365634495692534222083079405579161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (44130521720240300799253685458273226180461772432466640907161 : Int) * 8689527661584613057252951914207980365634495692534222083079405579161 = (44130521720240300799253685458273226180461772432466640907161 : Int) * 8689527661584613057252951914207980365634495692534222083079405579161 := rfl
  have hBridge19 : (q11EdgeS002G009082F03LogP2 * (q11EdgeS002G009082F03LogY ^ 2)) = q11EdgeS002G009082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082F03LogY ^ 2) 2 q11EdgeS002G009082F03LogP2 q11EdgeS002G009082F03LogP3 q11EdgeS002G009082F03LogP2_exact hBridge19
theorem q11EdgeS002G009082F03LogP4_exact : (q11EdgeS002G009082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G009082F03LogP4 := by
  have hBridge1 : q11EdgeS002G009082F03LogP4 = N3.frac (1559500131558876179063840011262141450671693990113622751780804406959908707115681) (178646656881297442819914379540578719706302509277264013546910306561849043691193913170731681) := rfl
  have hBridge2 : q11EdgeS002G009082F03LogP3 = N3.frac (44130521720240300799253685458273226180461772432466640907161) (8689527661584613057252951914207980365634495692534222083079405579161) := rfl
  have hBridge3 : q11EdgeS002G009082F03LogY = N3.frac (5944607389) (143383560861) := rfl
  have hInt4 : (143383560861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (143383560861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (20558845525180091061321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5944607389 : Int) * (5944607389 : Int) * (20558845525180091061321 : Int) = (35338357009353397321 : Int) * 143383560861 * 143383560861 := rfl
  have hBridge8 : (q11EdgeS002G009082F03LogY * q11EdgeS002G009082F03LogY) = N3.frac (35338357009353397321) (20558845525180091061321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082F03LogY ^ 2) = (q11EdgeS002G009082F03LogY * q11EdgeS002G009082F03LogY) := pow_two q11EdgeS002G009082F03LogY
  have hBridge10 : (q11EdgeS002G009082F03LogY ^ 2) = N3.frac (35338357009353397321) (20558845525180091061321) := hBridge9.trans hBridge8
  have hInt11 : (8689527661584613057252951914207980365634495692534222083079405579161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (20558845525180091061321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (178646656881297442819914379540578719706302509277264013546910306561849043691193913170731681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (44130521720240300799253685458273226180461772432466640907161 : Int) * (35338357009353397321 : Int) * (178646656881297442819914379540578719706302509277264013546910306561849043691193913170731681 : Int) = (1559500131558876179063840011262141450671693990113622751780804406959908707115681 : Int) * 8689527661584613057252951914207980365634495692534222083079405579161 * 20558845525180091061321 := rfl
  have hBridge15 : (q11EdgeS002G009082F03LogP3 * (q11EdgeS002G009082F03LogY ^ 2)) = N3.frac (1559500131558876179063840011262141450671693990113622751780804406959908707115681) (178646656881297442819914379540578719706302509277264013546910306561849043691193913170731681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (178646656881297442819914379540578719706302509277264013546910306561849043691193913170731681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (178646656881297442819914379540578719706302509277264013546910306561849043691193913170731681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1559500131558876179063840011262141450671693990113622751780804406959908707115681 : Int) * 178646656881297442819914379540578719706302509277264013546910306561849043691193913170731681 = (1559500131558876179063840011262141450671693990113622751780804406959908707115681 : Int) * 178646656881297442819914379540578719706302509277264013546910306561849043691193913170731681 := rfl
  have hBridge19 : (q11EdgeS002G009082F03LogP3 * (q11EdgeS002G009082F03LogY ^ 2)) = q11EdgeS002G009082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082F03LogY ^ 2) 3 q11EdgeS002G009082F03LogP3 q11EdgeS002G009082F03LogP4 q11EdgeS002G009082F03LogP3_exact hBridge19
theorem q11EdgeS002G009082F03LogP5_exact : (q11EdgeS002G009082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G009082F03LogP5 := by
  have hBridge1 : q11EdgeS002G009082F03LogP5 = N3.frac (55110172405161157287175844115892012617646135690825347583413011412433762498746179331657384302490601) (3672769022412445054551341507093900059229958687169605645460864258490231546345348328503871592107109713705408410601) := rfl
  have hBridge2 : q11EdgeS002G009082F03LogP4 = N3.frac (1559500131558876179063840011262141450671693990113622751780804406959908707115681) (178646656881297442819914379540578719706302509277264013546910306561849043691193913170731681) := rfl
  have hBridge3 : q11EdgeS002G009082F03LogY = N3.frac (5944607389) (143383560861) := rfl
  have hInt4 : (143383560861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (143383560861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (20558845525180091061321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5944607389 : Int) * (5944607389 : Int) * (20558845525180091061321 : Int) = (35338357009353397321 : Int) * 143383560861 * 143383560861 := rfl
  have hBridge8 : (q11EdgeS002G009082F03LogY * q11EdgeS002G009082F03LogY) = N3.frac (35338357009353397321) (20558845525180091061321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082F03LogY ^ 2) = (q11EdgeS002G009082F03LogY * q11EdgeS002G009082F03LogY) := pow_two q11EdgeS002G009082F03LogY
  have hBridge10 : (q11EdgeS002G009082F03LogY ^ 2) = N3.frac (35338357009353397321) (20558845525180091061321) := hBridge9.trans hBridge8
  have hInt11 : (178646656881297442819914379540578719706302509277264013546910306561849043691193913170731681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (20558845525180091061321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3672769022412445054551341507093900059229958687169605645460864258490231546345348328503871592107109713705408410601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1559500131558876179063840011262141450671693990113622751780804406959908707115681 : Int) * (35338357009353397321 : Int) * (3672769022412445054551341507093900059229958687169605645460864258490231546345348328503871592107109713705408410601 : Int) = (55110172405161157287175844115892012617646135690825347583413011412433762498746179331657384302490601 : Int) * 178646656881297442819914379540578719706302509277264013546910306561849043691193913170731681 * 20558845525180091061321 := rfl
  have hBridge15 : (q11EdgeS002G009082F03LogP4 * (q11EdgeS002G009082F03LogY ^ 2)) = N3.frac (55110172405161157287175844115892012617646135690825347583413011412433762498746179331657384302490601) (3672769022412445054551341507093900059229958687169605645460864258490231546345348328503871592107109713705408410601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3672769022412445054551341507093900059229958687169605645460864258490231546345348328503871592107109713705408410601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3672769022412445054551341507093900059229958687169605645460864258490231546345348328503871592107109713705408410601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (55110172405161157287175844115892012617646135690825347583413011412433762498746179331657384302490601 : Int) * 3672769022412445054551341507093900059229958687169605645460864258490231546345348328503871592107109713705408410601 = (55110172405161157287175844115892012617646135690825347583413011412433762498746179331657384302490601 : Int) * 3672769022412445054551341507093900059229958687169605645460864258490231546345348328503871592107109713705408410601 := rfl
  have hBridge19 : (q11EdgeS002G009082F03LogP4 * (q11EdgeS002G009082F03LogY ^ 2)) = q11EdgeS002G009082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082F03LogY ^ 2) 4 q11EdgeS002G009082F03LogP4 q11EdgeS002G009082F03LogP5 q11EdgeS002G009082F03LogP4_exact hBridge19
theorem q11EdgeS002G009082F03LogP6_exact : (q11EdgeS002G009082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G009082F03LogP6 := by
  have hBridge1 : q11EdgeS002G009082F03LogP6 = N3.frac (1947502947300600957681653996286871483340381607056017320448304566103247623015504917853852827787318596107340041021079921) (75507890981444153585304377091536931820993931213723549962169183829518420373277316072320419205837573449376538265632726870727893837463921) := rfl
  have hBridge2 : q11EdgeS002G009082F03LogP5 = N3.frac (55110172405161157287175844115892012617646135690825347583413011412433762498746179331657384302490601) (3672769022412445054551341507093900059229958687169605645460864258490231546345348328503871592107109713705408410601) := rfl
  have hBridge3 : q11EdgeS002G009082F03LogY = N3.frac (5944607389) (143383560861) := rfl
  have hInt4 : (143383560861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (143383560861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (20558845525180091061321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5944607389 : Int) * (5944607389 : Int) * (20558845525180091061321 : Int) = (35338357009353397321 : Int) * 143383560861 * 143383560861 := rfl
  have hBridge8 : (q11EdgeS002G009082F03LogY * q11EdgeS002G009082F03LogY) = N3.frac (35338357009353397321) (20558845525180091061321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082F03LogY ^ 2) = (q11EdgeS002G009082F03LogY * q11EdgeS002G009082F03LogY) := pow_two q11EdgeS002G009082F03LogY
  have hBridge10 : (q11EdgeS002G009082F03LogY ^ 2) = N3.frac (35338357009353397321) (20558845525180091061321) := hBridge9.trans hBridge8
  have hInt11 : (3672769022412445054551341507093900059229958687169605645460864258490231546345348328503871592107109713705408410601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (20558845525180091061321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (75507890981444153585304377091536931820993931213723549962169183829518420373277316072320419205837573449376538265632726870727893837463921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (55110172405161157287175844115892012617646135690825347583413011412433762498746179331657384302490601 : Int) * (35338357009353397321 : Int) * (75507890981444153585304377091536931820993931213723549962169183829518420373277316072320419205837573449376538265632726870727893837463921 : Int) = (1947502947300600957681653996286871483340381607056017320448304566103247623015504917853852827787318596107340041021079921 : Int) * 3672769022412445054551341507093900059229958687169605645460864258490231546345348328503871592107109713705408410601 * 20558845525180091061321 := rfl
  have hBridge15 : (q11EdgeS002G009082F03LogP5 * (q11EdgeS002G009082F03LogY ^ 2)) = N3.frac (1947502947300600957681653996286871483340381607056017320448304566103247623015504917853852827787318596107340041021079921) (75507890981444153585304377091536931820993931213723549962169183829518420373277316072320419205837573449376538265632726870727893837463921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (75507890981444153585304377091536931820993931213723549962169183829518420373277316072320419205837573449376538265632726870727893837463921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (75507890981444153585304377091536931820993931213723549962169183829518420373277316072320419205837573449376538265632726870727893837463921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1947502947300600957681653996286871483340381607056017320448304566103247623015504917853852827787318596107340041021079921 : Int) * 75507890981444153585304377091536931820993931213723549962169183829518420373277316072320419205837573449376538265632726870727893837463921 = (1947502947300600957681653996286871483340381607056017320448304566103247623015504917853852827787318596107340041021079921 : Int) * 75507890981444153585304377091536931820993931213723549962169183829518420373277316072320419205837573449376538265632726870727893837463921 := rfl
  have hBridge19 : (q11EdgeS002G009082F03LogP5 * (q11EdgeS002G009082F03LogY ^ 2)) = q11EdgeS002G009082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082F03LogY ^ 2) 5 q11EdgeS002G009082F03LogP5 q11EdgeS002G009082F03LogP6 q11EdgeS002G009082F03LogP5_exact hBridge19
def q11EdgeS002G009082F03LogPositive : QI := ⟨((3901839568331 : Rat) / 1099511627776), ((3901839568333 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G009082F03LogPositive_exact : logPos q11EdgeS002G009082F03LogArgument q11EdgeS002G009082F03LogK = q11EdgeS002G009082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G009082F03LogArgument q11EdgeS002G009082F03LogK q11EdgeS002G009082F03LogDown q11EdgeS002G009082F03LogUp q11EdgeS002G009082F03LogY q11EdgeS002G009082F03LogH0 q11EdgeS002G009082F03LogP6 q11EdgeS002G009082F03LogPositive
    q11EdgeS002G009082F03LogDown_exact q11EdgeS002G009082F03LogUp_exact q11EdgeS002G009082F03LogY_exact q11EdgeS002G009082F03LogH0_exact q11EdgeS002G009082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G009082F03LogDown = N3.frac (74664084125) (68719476736) := rfl
  have hBridge5 : q11EdgeS002G009082F03LogUp = N3.frac (1194625346001) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G009082F03LogY = N3.frac (5944607389) (143383560861) := rfl
  have hBridge7 : q11EdgeS002G009082F03LogH0 = N3.frac (67372718511192781246175091072759052727419504544160912003947228816676635002869688480243239696046147804918336493372) (67334098744228159333441260963388167752549242598109436833449178072320911682998052689237645855297011417932487527685) := rfl
  have hBridge8 : q11EdgeS002G009082F03LogP6 = N3.frac (1947502947300600957681653996286871483340381607056017320448304566103247623015504917853852827787318596107340041021079921) (75507890981444153585304377091536931820993931213723549962169183829518420373277316072320419205837573449376538265632726870727893837463921) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt11 : (0 : Int) * 68719476736 < (74664084125 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74664084124 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G009082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (143383560861 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 143383560860 rfl
  have hInt15 : (0 : Int) * 143383560861 ≤ (5944607389 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5944607389 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G009082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (143383560861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (67334098744228159333441260963388167752549242598109436833449178072320911682998052689237645855297011417932487527685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (9654602845313621956256480233912550843714921913965478199747295344683052099822157226711790714185343435874534732214945619936785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5944607389 : Int) * (67372718511192781246175091072759052727419504544160912003947228816676635002869688480243239696046147804918336493372 : Int) * (9654602845313621956256480233912550843714921913965478199747295344683052099822157226711790714185343435874534732214945619936785 : Int) = (400504360278653686599473074378871401460058589615938034303643493589689650861715186343782143214414044326103673660087540725708 : Int) * 143383560861 * 67334098744228159333441260963388167752549242598109436833449178072320911682998052689237645855297011417932487527685 := rfl
  have hBridge21 : (q11EdgeS002G009082F03LogY * q11EdgeS002G009082F03LogH0) = N3.frac (400504360278653686599473074378871401460058589615938034303643493589689650861715186343782143214414044326103673660087540725708) (9654602845313621956256480233912550843714921913965478199747295344683052099822157226711790714185343435874534732214945619936785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (9654602845313621956256480233912550843714921913965478199747295344683052099822157226711790714185343435874534732214945619936785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (9654602845313621956256480233912550843714921913965478199747295344683052099822157226711790714185343435874534732214945619936785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (400504360278653686599473074378871401460058589615938034303643493589689650861715186343782143214414044326103673660087540725708 : Int) * (9654602845313621956256480233912550843714921913965478199747295344683052099822157226711790714185343435874534732214945619936785 : Int) = (801008720557307373198946148757742802920117179231876068607286987179379301723430372687564286428828088652207347320175081451416 : Int) * 1 * 9654602845313621956256480233912550843714921913965478199747295344683052099822157226711790714185343435874534732214945619936785 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G009082F03LogY * q11EdgeS002G009082F03LogH0)) = N3.frac (801008720557307373198946148757742802920117179231876068607286987179379301723430372687564286428828088652207347320175081451416) (9654602845313621956256480233912550843714921913965478199747295344683052099822157226711790714185343435874534732214945619936785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (143383560861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (75507890981444153585304377091536931820993931213723549962169183829518420373277316072320419205837573449376538265632726870727893837463921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (10826590282023650817271121507914079831784690893694578224429659417198451475912390387086288304693244999159238576915845477942403045414354958595195981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5944607389 : Int) * (1947502947300600957681653996286871483340381607056017320448304566103247623015504917853852827787318596107340041021079921 : Int) * (10826590282023650817271121507914079831784690893694578224429659417198451475912390387086288304693244999159238576915845477942403045414354958595195981 : Int) = (11577140410622430057174836656068314783558622903384895100048972116179804756674656996239851542183038646916800244989474803136136269 : Int) * 143383560861 * 75507890981444153585304377091536931820993931213723549962169183829518420373277316072320419205837573449376538265632726870727893837463921 := rfl
  have hBridge31 : (q11EdgeS002G009082F03LogY * q11EdgeS002G009082F03LogP6) = N3.frac (11577140410622430057174836656068314783558622903384895100048972116179804756674656996239851542183038646916800244989474803136136269) (10826590282023650817271121507914079831784690893694578224429659417198451475912390387086288304693244999159238576915845477942403045414354958595195981) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (143383560861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (143383560861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (20558845525180091061321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (5944607389 : Int) * (5944607389 : Int) * (20558845525180091061321 : Int) = (35338357009353397321 : Int) * 143383560861 * 143383560861 := rfl
  have hBridge36 : (q11EdgeS002G009082F03LogY * q11EdgeS002G009082F03LogY) = N3.frac (35338357009353397321) (20558845525180091061321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G009082F03LogY ^ 2) = (q11EdgeS002G009082F03LogY * q11EdgeS002G009082F03LogY) := pow_two q11EdgeS002G009082F03LogY
  have hBridge38 : (q11EdgeS002G009082F03LogY ^ 2) = N3.frac (35338357009353397321) (20558845525180091061321) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (20558845525180091061321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (20558845525180091061321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 20558845525180091061321 - (35338357009353397321 : Int) * 1) * (20558845525180091061321 : Int) = (20523507168170737664000 : Int) * 1 * 20558845525180091061321 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G009082F03LogY ^ 2)) = N3.frac (20523507168170737664000) (20558845525180091061321) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (10826590282023650817271121507914079831784690893694578224429659417198451475912390387086288304693244999159238576915845477942403045414354958595195981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (20558845525180091061321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (10807980583725584714396108492036994302517166372427339235632412355619096130342913882012165512710630445518708679630400843896439419022359190831104000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (20523507168170737664000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (11577140410622430057174836656068314783558622903384895100048972116179804756674656996239851542183038646916800244989474803136136269 : Int) * 20558845525180091061321 * (10807980583725584714396108492036994302517166372427339235632412355619096130342913882012165512710630445518708679630400843896439419022359190831104000 : Int) = (11577140410622430057174836656068314783558622903384895100048972116179804756674656996239851542183038646916800244989474803136136269 : Int) * 10826590282023650817271121507914079831784690893694578224429659417198451475912390387086288304693244999159238576915845477942403045414354958595195981 * (20523507168170737664000 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G009082F03LogY * q11EdgeS002G009082F03LogP6) / ((1 : Rat) - (q11EdgeS002G009082F03LogY ^ 2))) = N3.frac (11577140410622430057174836656068314783558622903384895100048972116179804756674656996239851542183038646916800244989474803136136269) (10807980583725584714396108492036994302517166372427339235632412355619096130342913882012165512710630445518708679630400843896439419022359190831104000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (10807980583725584714396108492036994302517166372427339235632412355619096130342913882012165512710630445518708679630400843896439419022359190831104000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (5403990291862792357198054246018497151258583186213669617816206177809548065171456941006082756355315222759354339815200421948219709511179595415552000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (11577140410622430057174836656068314783558622903384895100048972116179804756674656996239851542183038646916800244989474803136136269 : Int) * (5403990291862792357198054246018497151258583186213669617816206177809548065171456941006082756355315222759354339815200421948219709511179595415552000 : Int) = (11577140410622430057174836656068314783558622903384895100048972116179804756674656996239851542183038646916800244989474803136136269 : Int) * 1 * 10807980583725584714396108492036994302517166372427339235632412355619096130342913882012165512710630445518708679630400843896439419022359190831104000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G009082F03LogY * q11EdgeS002G009082F03LogP6) / ((1 : Rat) - (q11EdgeS002G009082F03LogY ^ 2)))) = N3.frac (11577140410622430057174836656068314783558622903384895100048972116179804756674656996239851542183038646916800244989474803136136269) (5403990291862792357198054246018497151258583186213669617816206177809548065171456941006082756355315222759354339815200421948219709511179595415552000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS002G009082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS002G009082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G009082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G009082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1194625346001 : Int) * 68719476736 - (74664084125 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge70 : (q11EdgeS002G009082F03LogUp - q11EdgeS002G009082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1194625346000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (74664084125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 68719476736 * (1194625346000 : Int) = (1 : Int) * 1099511627776 * (74664084125 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G009082F03LogUp - q11EdgeS002G009082F03LogDown) / q11EdgeS002G009082F03LogDown) = N3.frac (1) (1194625346000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (9654602845313621956256480233912550843714921913965478199747295344683052099822157226711790714185343435874534732214945619936785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (5403990291862792357198054246018497151258583186213669617816206177809548065171456941006082756355315222759354339815200421948219709511179595415552000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (59443893210490715929178596706203468663844415048350365795978267955905028716886026351066910319908467450352897737967204641430416804622975549571072000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((801008720557307373198946148757742802920117179231876068607286987179379301723430372687564286428828088652207347320175081451416 : Int) * 5403990291862792357198054246018497151258583186213669617816206177809548065171456941006082756355315222759354339815200421948219709511179595415552000 - (11577140410622430057174836656068314783558622903384895100048972116179804756674656996239851542183038646916800244989474803136136269 : Int) * 9654602845313621956256480233912550843714921913965478199747295344683052099822157226711790714185343435874534732214945619936785) * (59443893210490715929178596706203468663844415048350365795978267955905028716886026351066910319908467450352897737967204641430416804622975549571072000 : Int) = (4931852465437550628577277227084917266256435713483160105036438290576342033745385675526651696443427799584033624545157383747658347084150914702168241 : Int) * 9654602845313621956256480233912550843714921913965478199747295344683052099822157226711790714185343435874534732214945619936785 * 5403990291862792357198054246018497151258583186213669617816206177809548065171456941006082756355315222759354339815200421948219709511179595415552000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G009082F03LogY * q11EdgeS002G009082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G009082F03LogY * q11EdgeS002G009082F03LogP6) / ((1 : Rat) - (q11EdgeS002G009082F03LogY ^ 2))))) = N3.frac (4931852465437550628577277227084917266256435713483160105036438290576342033745385675526651696443427799584033624545157383747658347084150914702168241) (59443893210490715929178596706203468663844415048350365795978267955905028716886026351066910319908467450352897737967204641430416804622975549571072000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G009082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (59443893210490715929178596706203468663844415048350365795978267955905028716886026351066910319908467450352897737967204641430416804622975549571072000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (45352091377632687323897244801485800677371532477073948513777365078662894223698445397237327819754384956629102888463748658317883914659862937600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((4931852465437550628577277227084917266256435713483160105036438290576342033745385675526651696443427799584033624545157383747658347084150914702168241 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 59443893210490715929178596706203468663844415048350365795978267955905028716886026351066910319908467450352897737967204641430416804622975549571072000) * (45352091377632687323897244801485800677371532477073948513777365078662894223698445397237327819754384956629102888463748658317883914659862937600000000000000000000 : Int) = (160941076177389623508094821586795678158273199831181626394096359344823410623377312083801520296928078454597645028745669235872429028740577405832141474566496020021 : Int) * 59443893210490715929178596706203468663844415048350365795978267955905028716886026351066910319908467450352897737967204641430416804622975549571072000 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G009082F03LogY * q11EdgeS002G009082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G009082F03LogY * q11EdgeS002G009082F03LogP6) / ((1 : Rat) - (q11EdgeS002G009082F03LogY ^ 2))))) + ((q11EdgeS002G009082F03LogK : Rat) * L2.lo)) = N3.frac (160941076177389623508094821586795678158273199831181626394096359344823410623377312083801520296928078454597645028745669235872429028740577405832141474566496020021) (45352091377632687323897244801485800677371532477073948513777365078662894223698445397237327819754384956629102888463748658317883914659862937600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (9654602845313621956256480233912550843714921913965478199747295344683052099822157226711790714185343435874534732214945619936785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (5403990291862792357198054246018497151258583186213669617816206177809548065171456941006082756355315222759354339815200421948219709511179595415552000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (59443893210490715929178596706203468663844415048350365795978267955905028716886026351066910319908467450352897737967204641430416804622975549571072000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((801008720557307373198946148757742802920117179231876068607286987179379301723430372687564286428828088652207347320175081451416 : Int) * 5403990291862792357198054246018497151258583186213669617816206177809548065171456941006082756355315222759354339815200421948219709511179595415552000 + (11577140410622430057174836656068314783558622903384895100048972116179804756674656996239851542183038646916800244989474803136136269 : Int) * 9654602845313621956256480233912550843714921913965478199747295344683052099822157226711790714185343435874534732214945619936785) * (59443893210490715929178596706203468663844415048350365795978267955905028716886026351066910319908467450352897737967204641430416804622975549571072000 : Int) = (4931852465437550883274366260778378524102842146986085343326142165044034234822772231482356343285881716860767552572007615917263736852596583697166159 : Int) * 9654602845313621956256480233912550843714921913965478199747295344683052099822157226711790714185343435874534732214945619936785 * 5403990291862792357198054246018497151258583186213669617816206177809548065171456941006082756355315222759354339815200421948219709511179595415552000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G009082F03LogY * q11EdgeS002G009082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G009082F03LogY * q11EdgeS002G009082F03LogP6) / ((1 : Rat) - (q11EdgeS002G009082F03LogY ^ 2))))) = N3.frac (4931852465437550883274366260778378524102842146986085343326142165044034234822772231482356343285881716860767552572007615917263736852596583697166159) (59443893210490715929178596706203468663844415048350365795978267955905028716886026351066910319908467450352897737967204641430416804622975549571072000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (59443893210490715929178596706203468663844415048350365795978267955905028716886026351066910319908467450352897737967204641430416804622975549571072000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1194625346000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (59443893210490715929178596706203468663844415048350365795978267955905028716886026351066910319908467450352897737967204641430416804622975549571072000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((4931852465437550883274366260778378524102842146986085343326142165044034234822772231482356343285881716860767552572007615917263736852596583697166159 : Int) * 1194625346000 + (1 : Int) * 59443893210490715929178596706203468663844415048350365795978267955905028716886026351066910319908467450352897737967204641430416804622975549571072000) * (59443893210490715929178596706203468663844415048350365795978267955905028716886026351066910319908467450352897737967204641430416804622975549571072000 : Int) = (4931852465487310327446154924576893474334111950183316699447352710493132941586612338987396694531758355342794592579538895718158907748652908292026191 : Int) * 59443893210490715929178596706203468663844415048350365795978267955905028716886026351066910319908467450352897737967204641430416804622975549571072000 * 1194625346000 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G009082F03LogY * q11EdgeS002G009082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G009082F03LogY * q11EdgeS002G009082F03LogP6) / ((1 : Rat) - (q11EdgeS002G009082F03LogY ^ 2))))) + ((q11EdgeS002G009082F03LogUp - q11EdgeS002G009082F03LogDown) / q11EdgeS002G009082F03LogDown)) = N3.frac (4931852465487310327446154924576893474334111950183316699447352710493132941586612338987396694531758355342794592579538895718158907748652908292026191) (59443893210490715929178596706203468663844415048350365795978267955905028716886026351066910319908467450352897737967204641430416804622975549571072000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G009082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (59443893210490715929178596706203468663844415048350365795978267955905028716886026351066910319908467450352897737967204641430416804622975549571072000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (45352091377632687323897244801485800677371532477073948513777365078662894223698445397237327819754384956629102888463748658317883914659862937600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((4931852465487310327446154924576893474334111950183316699447352710493132941586612338987396694531758355342794592579538895718158907748652908292026191 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 59443893210490715929178596706203468663844415048350365795978267955905028716886026351066910319908467450352897737967204641430416804622975549571072000) * (45352091377632687323897244801485800677371532477073948513777365078662894223698445397237327819754384956629102888463748658317883914659862937600000000000000000000 : Int) = (160941076177427587145764268275290879107158979570737880924224942486271273429179556654144743976793160766238648080224187797595958882068777186713649374059228928459 : Int) * 59443893210490715929178596706203468663844415048350365795978267955905028716886026351066910319908467450352897737967204641430416804622975549571072000 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G009082F03LogY * q11EdgeS002G009082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G009082F03LogY * q11EdgeS002G009082F03LogP6) / ((1 : Rat) - (q11EdgeS002G009082F03LogY ^ 2))))) + ((q11EdgeS002G009082F03LogUp - q11EdgeS002G009082F03LogDown) / q11EdgeS002G009082F03LogDown)) + ((q11EdgeS002G009082F03LogK : Rat) * L2.hi)) = N3.frac (160941076177427587145764268275290879107158979570737880924224942486271273429179556654144743976793160766238648080224187797595958882068777186713649374059228928459) (45352091377632687323897244801485800677371532477073948513777365078662894223698445397237327819754384956629102888463748658317883914659862937600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (45352091377632687323897244801485800677371532477073948513777365078662894223698445397237327819754384956629102888463748658317883914659862937600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3901839568331 : Int) * 45352091377632687323897244801485800677371532477073948513777365078662894223698445397237327819754384956629102888463748658317883914659862937600000000000000000000 ≤ (160941076177389623508094821586795678158273199831181626394096359344823410623377312083801520296928078454597645028745669235872429028740577405832141474566496020021 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12488853406411558624429057303528027644476015113180175053596037318983748815895103588507620396392225497206788331447946715778903571815639374928942925915195703296 rfl
  have hInt114 : (160941076177389623508094821586795678158273199831181626394096359344823410623377312083801520296928078454597645028745669235872429028740577405832141474566496020021 : Int) * 1099511627776 < ((3901839568331 : Int)+1) * 45352091377632687323897244801485800677371532477073948513777365078662894223698445397237327819754384956629102888463748658317883914659862937600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32863237971221128699468187497957773032895517363893773460181327759679145407803341808729707423362159459422314557015801942538980342844223562671057074084804296703 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G009082F03LogY * q11EdgeS002G009082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G009082F03LogY * q11EdgeS002G009082F03LogP6) / ((1 : Rat) - (q11EdgeS002G009082F03LogY ^ 2))))) + ((q11EdgeS002G009082F03LogK : Rat) * L2.lo))) = N3.frac (3901839568331) 1099511627776 := root129_rdn_cert (3901839568331 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (45352091377632687323897244801485800677371532477073948513777365078662894223698445397237327819754384956629102888463748658317883914659862937600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3901839568333 : Int)-1) * 45352091377632687323897244801485800677371532477073948513777365078662894223698445397237327819754384956629102888463748658317883914659862937600000000000000000000 < (160941076177427587145764268275290879107158979570737880924224942486271273429179556654144743976793160766238648080224187797595958882068777186713649374059228928459 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8878223079010470789143019775665681905603236979558710977709959284273359684732261450995661113262019417106752740652835170880491897909051185986307765383341277183 rfl
  have hInt118 : (160941076177427587145764268275290879107158979570737880924224942486271273429179556654144743976793160766238648080224187797595958882068777186713649374059228928459 : Int) * 1099511627776 ≤ (3901839568333 : Int) * 45352091377632687323897244801485800677371532477073948513777365078662894223698445397237327819754384956629102888463748658317883914659862937600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36473868298622216534754225025820118771768295497515237536067405794389534538966183946241666706492365539522350147810913487437392016750811751613692234616658722816 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G009082F03LogY * q11EdgeS002G009082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G009082F03LogY * q11EdgeS002G009082F03LogP6) / ((1 : Rat) - (q11EdgeS002G009082F03LogY ^ 2))))) + ((q11EdgeS002G009082F03LogUp - q11EdgeS002G009082F03LogDown) / q11EdgeS002G009082F03LogDown)) + ((q11EdgeS002G009082F03LogK : Rat) * L2.hi))) = N3.frac (3901839568333) 1099511627776 := root129_rup_cert (3901839568333 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G009082F03LogPositive.lo = N3.frac (3901839568331) (1099511627776) := rfl
  have hBridge121 : q11EdgeS002G009082F03LogPositive.hi = N3.frac (3901839568333) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3901839568331 : Int) * 1099511627776 = (3901839568331 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G009082F03LogY * q11EdgeS002G009082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G009082F03LogY * q11EdgeS002G009082F03LogP6) / ((1 : Rat) - (q11EdgeS002G009082F03LogY ^ 2))))) + ((q11EdgeS002G009082F03LogK : Rat) * L2.lo))) = q11EdgeS002G009082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3901839568333 : Int) * 1099511627776 = (3901839568333 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G009082F03LogY * q11EdgeS002G009082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G009082F03LogY * q11EdgeS002G009082F03LogP6) / ((1 : Rat) - (q11EdgeS002G009082F03LogY ^ 2))))) + ((q11EdgeS002G009082F03LogUp - q11EdgeS002G009082F03LogDown) / q11EdgeS002G009082F03LogDown)) + ((q11EdgeS002G009082F03LogK : Rat) * L2.hi))) = q11EdgeS002G009082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G009082F03LogValue : QI := ⟨((3901839568331 : Rat) / 1099511627776), ((3901839568333 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G009082F03LogValue_exact : logI q11EdgeS002G009082F03LogArgument = q11EdgeS002G009082F03LogValue := by
  refine q11LogI082_exact q11EdgeS002G009082F03LogArgument q11EdgeS002G009082F03LogK q11EdgeS002G009082F03LogPositive q11EdgeS002G009082F03LogValue q11EdgeS002G009082F03LogK_exact q11EdgeS002G009082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G009082F03LogArgument = N3.frac (3427505214035954947833243865304787715369321) (98581687391410157710469410639008025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (98581687391410157710469410639008025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98581687391410157710469410639008024999999 rfl
  have hInt7 : (0 : Int) * 98581687391410157710469410639008025000000 < (3427505214035954947833243865304787715369321 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3427505214035954947833243865304787715369320 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G009082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G009082F03LogPositive.lo = N3.frac (3901839568331) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G009082F03LogPositive.hi = N3.frac (3901839568333) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G009082F03LogValue.lo = N3.frac (3901839568331) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G009082F03LogValue.hi = N3.frac (3901839568333) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3901839568331 : Int) * 1099511627776 = (3901839568331 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G009082F03LogPositive.lo = q11EdgeS002G009082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3901839568333 : Int) * 1099511627776 = (3901839568333 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G009082F03LogPositive.hi = q11EdgeS002G009082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G009082F03AtanMagnitude : Rat := ((1850698352680999674861 : Rat) / 49201843662500000000)
def q11EdgeS002G009082F03AtanReduced : Rat := ((49201843662500000000 : Rat) / 1850698352680999674861)
def q11EdgeS002G009082F03AtanRatio : Rat := ((49201843662500000000 : Rat) / 1850698352680999674861)
def q11EdgeS002G009082F03AtanDown : Rat := ((29231127339 : Rat) / 1099511627776)
def q11EdgeS002G009082F03AtanUp : Rat := ((7307781835 : Rat) / 274877906944)
def q11EdgeS002G009082F03AtanIndex : Nat := 0
theorem q11EdgeS002G009082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G009082F03AtanArgument = q11EdgeS002G009082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS002G009082F03AtanArgument = N3.frac (1850698352680999674861) (49201843662500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (49201843662500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49201843662499999999 rfl
  have hInt5 : (0 : Int) * 49201843662500000000 ≤ (1850698352680999674861 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1850698352680999674861 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G009082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G009082F03AtanMagnitude = N3.frac (1850698352680999674861) (49201843662500000000) := rfl
  have hInt8 : (49201843662500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (49201843662500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1850698352680999674861 : Int) * 49201843662500000000 = (1850698352680999674861 : Int) * 49201843662500000000 := rfl
  have hBridge11 : q11EdgeS002G009082F03AtanArgument = q11EdgeS002G009082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G009082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS002G009082F03AtanMagnitude = q11EdgeS002G009082F03AtanReduced := by
  have hBridge1 : q11EdgeS002G009082F03AtanMagnitude = N3.frac (1850698352680999674861) (49201843662500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (49201843662500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49201843662499999999 rfl
  have hInt5 : (1 : Int) * 49201843662500000000 < (1850698352680999674861 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1801496509018499674860 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G009082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (49201843662500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1850698352680999674861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1850698352680999674861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 49201843662500000000 * (1850698352680999674861 : Int) = (49201843662500000000 : Int) * 1 * (1850698352680999674861 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G009082F03AtanMagnitude) = N3.frac (49201843662500000000) (1850698352680999674861) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G009082F03AtanReduced = N3.frac (49201843662500000000) (1850698352680999674861) := rfl
  have hInt14 : (1850698352680999674861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1850698352680999674861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (49201843662500000000 : Int) * 1850698352680999674861 = (49201843662500000000 : Int) * 1850698352680999674861 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G009082F03AtanMagnitude) = q11EdgeS002G009082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G009082F03AtanIndex_exact : atIdx q11EdgeS002G009082F03AtanReduced = q11EdgeS002G009082F03AtanIndex := by
  have hBridge1 : q11EdgeS002G009082F03AtanReduced = N3.frac (49201843662500000000) (1850698352680999674861) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1850698352680999674861 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1850698352680999674860 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (49201843662500000000 : Int) * 8 < (1 : Int) * 1850698352680999674861 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1457083603380999674860 rfl
  have hBridge13 : q11EdgeS002G009082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G009082F03AtanIndex]
theorem q11EdgeS002G009082F03AtanRatio_exact : (q11EdgeS002G009082F03AtanReduced - (q11EdgeS002G009082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS002G009082F03AtanReduced * ((q11EdgeS002G009082F03AtanIndex : Rat) / 4)) = q11EdgeS002G009082F03AtanRatio := by
  have hBridge1 : q11EdgeS002G009082F03AtanReduced = N3.frac (49201843662500000000) (1850698352680999674861) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G009082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G009082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G009082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G009082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1850698352680999674861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1850698352680999674861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((49201843662500000000 : Int) * 1 - (0 : Int) * 1850698352680999674861) * (1850698352680999674861 : Int) = (49201843662500000000 : Int) * 1850698352680999674861 * 1 := rfl
  have hBridge16 : (q11EdgeS002G009082F03AtanReduced - ((q11EdgeS002G009082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (49201843662500000000) (1850698352680999674861) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1850698352680999674861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (49201843662500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1850698352680999674861 * 1 := rfl
  have hBridge22 : (q11EdgeS002G009082F03AtanReduced * ((q11EdgeS002G009082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G009082F03AtanReduced * ((q11EdgeS002G009082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1850698352680999674861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1850698352680999674861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (49201843662500000000 : Int) * 1 * (1850698352680999674861 : Int) = (49201843662500000000 : Int) * 1850698352680999674861 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G009082F03AtanReduced - ((q11EdgeS002G009082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G009082F03AtanReduced * ((q11EdgeS002G009082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (49201843662500000000) (1850698352680999674861) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G009082F03AtanRatio = N3.frac (49201843662500000000) (1850698352680999674861) := rfl
  have hInt35 : (1850698352680999674861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1850698352680999674861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (49201843662500000000 : Int) * 1850698352680999674861 = (49201843662500000000 : Int) * 1850698352680999674861 := rfl
  have hBridge38 : ((q11EdgeS002G009082F03AtanReduced - ((q11EdgeS002G009082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G009082F03AtanReduced * ((q11EdgeS002G009082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G009082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G009082F03AtanDown_exact : rdn q11EdgeS002G009082F03AtanRatio = q11EdgeS002G009082F03AtanDown := by
  have hBridge1 : q11EdgeS002G009082F03AtanRatio = N3.frac (49201843662500000000) (1850698352680999674861) := rfl
  have hInt2 : 0 < (1850698352680999674861 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (29231127339 : Int) * 1850698352680999674861 ≤ (49201843662500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1639811027920511875121 rfl
  have hInt4 : (49201843662500000000 : Int) * 1099511627776 < ((29231127339 : Int)+1) * 1850698352680999674861 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 210887324760487799739 rfl
  have hBridge5 : (rdn q11EdgeS002G009082F03AtanRatio) = N3.frac (29231127339) 1099511627776 := root129_rdn_cert (29231127339 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G009082F03AtanDown = N3.frac (29231127339) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (29231127339 : Int) * 1099511627776 = (29231127339 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G009082F03AtanRatio) = q11EdgeS002G009082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G009082F03AtanUp_exact : rup q11EdgeS002G009082F03AtanRatio = q11EdgeS002G009082F03AtanUp := by
  have hBridge1 : q11EdgeS002G009082F03AtanRatio = N3.frac (49201843662500000000) (1850698352680999674861) := rfl
  have hInt2 : 0 < (1850698352680999674861 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((29231127340 : Int)-1) * 1850698352680999674861 < (49201843662500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1639811027920511875120 rfl
  have hInt4 : (49201843662500000000 : Int) * 1099511627776 ≤ (29231127340 : Int) * 1850698352680999674861 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 210887324760487799740 rfl
  have hBridge5 : (rup q11EdgeS002G009082F03AtanRatio) = N3.frac (29231127340) 1099511627776 := root129_rup_cert (29231127340 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G009082F03AtanUp = N3.frac (7307781835) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (29231127340 : Int) * 274877906944 = (7307781835 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G009082F03AtanRatio) = q11EdgeS002G009082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G009082F03AtanH0 : Rat := ((993932079515216430564605532452022244524452329246455977811215731088079106246963010428291170870206916703634344266159184350997 : Rat) / (385 * 2 ^ 400))
def q11EdgeS002G009082F03AtanH1 : Rat := ((822006444549266681115450098254203137273388945907324670470383282397276749746817649651548891226648009 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS002G009082F03AtanH2 : Rat := ((135978578111451241156533792958557835372392392186325744919832044408373127077 : Rat) / (385 * 2 ^ 240))
def q11EdgeS002G009082F03AtanH3 : Rat := ((16067685426560350264844897820354375670983371998935 : Rat) / (77 * 2 ^ 160))
def q11EdgeS002G009082F03AtanH4 : Rat := ((13290493886511341422779647 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G009082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G009082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G009082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G009082F03AtanP1 : Rat := ((854458805508833220921 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G009082F03AtanP2 : Rat := ((730099850311582077043828565522839192088241 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G009082F03AtanP3 : Rat := ((623840245999412357638269962414975839359217217910998088079289961 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G009082F03AtanP4 : Rat := ((533045791424994555521858748962826451392486477699202004416448733591814570290330474081 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G009082F03AtanP5 : Rat := ((455465670222511501991877120088647832334773133071494834133906700547266111657858737020141142433156137448601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G009082F03AtanP6 : Rat := ((389176652528607326088996970058283863076162800804942840388314391555678247640539794288818949794748904737038823743476033915381521 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G009082F03AtanH6_exact : hsum (-q11EdgeS002G009082F03AtanDown ^ 2) 6 0 = q11EdgeS002G009082F03AtanH6 := by
  have hBridge1 : q11EdgeS002G009082F03AtanDown = N3.frac (29231127339) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29231127339 : Int) * (29231127339 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (854458805508833220921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G009082F03AtanDown * q11EdgeS002G009082F03AtanDown) = N3.frac (854458805508833220921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082F03AtanDown ^ 2) = (q11EdgeS002G009082F03AtanDown * q11EdgeS002G009082F03AtanDown) := pow_two q11EdgeS002G009082F03AtanDown
  have hBridge8 : (q11EdgeS002G009082F03AtanDown ^ 2) = N3.frac (854458805508833220921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G009082F03AtanDown ^ 2)) = N3.frac (-854458805508833220921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (854458805508833220921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G009082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G009082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G009082F03AtanH5_exact : hsum (-q11EdgeS002G009082F03AtanDown ^ 2) 5 1 = q11EdgeS002G009082F03AtanH5 := by
  have hBridge1 : q11EdgeS002G009082F03AtanDown = N3.frac (29231127339) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29231127339 : Int) * (29231127339 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (854458805508833220921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G009082F03AtanDown * q11EdgeS002G009082F03AtanDown) = N3.frac (854458805508833220921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082F03AtanDown ^ 2) = (q11EdgeS002G009082F03AtanDown * q11EdgeS002G009082F03AtanDown) := pow_two q11EdgeS002G009082F03AtanDown
  have hBridge8 : (q11EdgeS002G009082F03AtanDown ^ 2) = N3.frac (854458805508833220921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G009082F03AtanDown ^ 2)) = N3.frac (-854458805508833220921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (854458805508833220921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G009082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G009082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-854458805508833220921 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G009082F03AtanDown ^ 2)) * q11EdgeS002G009082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G009082F03AtanDown ^ 2)) * q11EdgeS002G009082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G009082F03AtanDown ^ 2)) * q11EdgeS002G009082F03AtanH6)) = q11EdgeS002G009082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G009082F03AtanDown ^ 2) 5 0 q11EdgeS002G009082F03AtanH6 q11EdgeS002G009082F03AtanH5 q11EdgeS002G009082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_1577a7974199488d : q11EdgeS002G009082F03AtanH4 = N3.frac (13290493886511341422779647) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G009082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082F03AtanH4_exact : hsum (-q11EdgeS002G009082F03AtanDown ^ 2) 4 2 = q11EdgeS002G009082F03AtanH4 := by
  have hBridge1 : q11EdgeS002G009082F03AtanDown = N3.frac (29231127339) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29231127339 : Int) * (29231127339 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (854458805508833220921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G009082F03AtanDown * q11EdgeS002G009082F03AtanDown) = N3.frac (854458805508833220921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082F03AtanDown ^ 2) = (q11EdgeS002G009082F03AtanDown * q11EdgeS002G009082F03AtanDown) := pow_two q11EdgeS002G009082F03AtanDown
  have hBridge8 : (q11EdgeS002G009082F03AtanDown ^ 2) = N3.frac (854458805508833220921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G009082F03AtanDown ^ 2)) = N3.frac (-854458805508833220921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (854458805508833220921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G009082F03AtanH4 = N3.frac (13290493886511341422779647) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1577a7974199488d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G009082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-854458805508833220921 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-854458805508833220921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G009082F03AtanDown ^ 2)) * q11EdgeS002G009082F03AtanH5) = N3.frac (-854458805508833220921) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-854458805508833220921 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13290493886511341422779647 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G009082F03AtanDown ^ 2)) * q11EdgeS002G009082F03AtanH5)) = N3.frac (13290493886511341422779647) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13290493886511341422779647 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13290493886511341422779647 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G009082F03AtanDown ^ 2)) * q11EdgeS002G009082F03AtanH5)) = q11EdgeS002G009082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G009082F03AtanDown ^ 2) 4 1 q11EdgeS002G009082F03AtanH5 q11EdgeS002G009082F03AtanH4 q11EdgeS002G009082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f6dff65cf3f1f194 : q11EdgeS002G009082F03AtanH3 = N3.frac (16067685426560350264844897820354375670983371998935) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G009082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082F03AtanH3_exact : hsum (-q11EdgeS002G009082F03AtanDown ^ 2) 3 3 = q11EdgeS002G009082F03AtanH3 := by
  have hBridge1 : q11EdgeS002G009082F03AtanDown = N3.frac (29231127339) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29231127339 : Int) * (29231127339 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (854458805508833220921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G009082F03AtanDown * q11EdgeS002G009082F03AtanDown) = N3.frac (854458805508833220921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082F03AtanDown ^ 2) = (q11EdgeS002G009082F03AtanDown * q11EdgeS002G009082F03AtanDown) := pow_two q11EdgeS002G009082F03AtanDown
  have hBridge8 : (q11EdgeS002G009082F03AtanDown ^ 2) = N3.frac (854458805508833220921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G009082F03AtanDown ^ 2)) = N3.frac (-854458805508833220921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (854458805508833220921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G009082F03AtanH3 = N3.frac (16067685426560350264844897820354375670983371998935) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f6dff65cf3f1f194
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G009082F03AtanH4 = N3.frac (13290493886511341422779647) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1577a7974199488d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-854458805508833220921 : Int) * (13290493886511341422779647 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-1261797725654547913662191360676792175983710543 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G009082F03AtanDown ^ 2)) * q11EdgeS002G009082F03AtanH4) = N3.frac (-1261797725654547913662191360676792175983710543) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-1261797725654547913662191360676792175983710543 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16067685426560350264844897820354375670983371998935 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G009082F03AtanDown ^ 2)) * q11EdgeS002G009082F03AtanH4)) = N3.frac (16067685426560350264844897820354375670983371998935) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16067685426560350264844897820354375670983371998935 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16067685426560350264844897820354375670983371998935 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G009082F03AtanDown ^ 2)) * q11EdgeS002G009082F03AtanH4)) = q11EdgeS002G009082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G009082F03AtanDown ^ 2) 3 2 q11EdgeS002G009082F03AtanH4 q11EdgeS002G009082F03AtanH3 q11EdgeS002G009082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_3d2612745ce758ba : q11EdgeS002G009082F03AtanH2 = N3.frac (135978578111451241156533792958557835372392392186325744919832044408373127077) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G009082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082F03AtanH2_exact : hsum (-q11EdgeS002G009082F03AtanDown ^ 2) 2 4 = q11EdgeS002G009082F03AtanH2 := by
  have hBridge1 : q11EdgeS002G009082F03AtanDown = N3.frac (29231127339) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29231127339 : Int) * (29231127339 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (854458805508833220921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G009082F03AtanDown * q11EdgeS002G009082F03AtanDown) = N3.frac (854458805508833220921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082F03AtanDown ^ 2) = (q11EdgeS002G009082F03AtanDown * q11EdgeS002G009082F03AtanDown) := pow_two q11EdgeS002G009082F03AtanDown
  have hBridge8 : (q11EdgeS002G009082F03AtanDown ^ 2) = N3.frac (854458805508833220921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G009082F03AtanDown ^ 2)) = N3.frac (-854458805508833220921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (854458805508833220921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G009082F03AtanH2 = N3.frac (135978578111451241156533792958557835372392392186325744919832044408373127077) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3d2612745ce758ba
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G009082F03AtanH3 = N3.frac (16067685426560350264844897820354375670983371998935) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f6dff65cf3f1f194
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-854458805508833220921 : Int) * (16067685426560350264844897820354375670983371998935 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-13729175296870444276022919729378069264773574619382971106326618231719135 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G009082F03AtanDown ^ 2)) * q11EdgeS002G009082F03AtanH3) = N3.frac (-13729175296870444276022919729378069264773574619382971106326618231719135) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-13729175296870444276022919729378069264773574619382971106326618231719135 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135978578111451241156533792958557835372392392186325744919832044408373127077 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G009082F03AtanDown ^ 2)) * q11EdgeS002G009082F03AtanH3)) = N3.frac (135978578111451241156533792958557835372392392186325744919832044408373127077) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135978578111451241156533792958557835372392392186325744919832044408373127077 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135978578111451241156533792958557835372392392186325744919832044408373127077 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G009082F03AtanDown ^ 2)) * q11EdgeS002G009082F03AtanH3)) = q11EdgeS002G009082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G009082F03AtanDown ^ 2) 2 3 q11EdgeS002G009082F03AtanH3 q11EdgeS002G009082F03AtanH2 q11EdgeS002G009082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_34d72f267ec4e0f3 : q11EdgeS002G009082F03AtanH1 = N3.frac (822006444549266681115450098254203137273388945907324670470383282397276749746817649651548891226648009) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G009082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082F03AtanH1_exact : hsum (-q11EdgeS002G009082F03AtanDown ^ 2) 1 5 = q11EdgeS002G009082F03AtanH1 := by
  have hBridge1 : q11EdgeS002G009082F03AtanDown = N3.frac (29231127339) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29231127339 : Int) * (29231127339 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (854458805508833220921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G009082F03AtanDown * q11EdgeS002G009082F03AtanDown) = N3.frac (854458805508833220921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082F03AtanDown ^ 2) = (q11EdgeS002G009082F03AtanDown * q11EdgeS002G009082F03AtanDown) := pow_two q11EdgeS002G009082F03AtanDown
  have hBridge8 : (q11EdgeS002G009082F03AtanDown ^ 2) = N3.frac (854458805508833220921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G009082F03AtanDown ^ 2)) = N3.frac (-854458805508833220921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (854458805508833220921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G009082F03AtanH1 = N3.frac (822006444549266681115450098254203137273388945907324670470383282397276749746817649651548891226648009) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_34d72f267ec4e0f3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G009082F03AtanH2 = N3.frac (135978578111451241156533792958557835372392392186325744919832044408373127077) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3d2612745ce758ba
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-854458805508833220921 : Int) * (135978578111451241156533792958557835372392392186325744919832044408373127077 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-116188093427900202211086207024808949550765066662215319742578871425948226242987369097170747977917 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G009082F03AtanDown ^ 2)) * q11EdgeS002G009082F03AtanH2) = N3.frac (-116188093427900202211086207024808949550765066662215319742578871425948226242987369097170747977917) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-116188093427900202211086207024808949550765066662215319742578871425948226242987369097170747977917 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (822006444549266681115450098254203137273388945907324670470383282397276749746817649651548891226648009 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G009082F03AtanDown ^ 2)) * q11EdgeS002G009082F03AtanH2)) = N3.frac (822006444549266681115450098254203137273388945907324670470383282397276749746817649651548891226648009) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (822006444549266681115450098254203137273388945907324670470383282397276749746817649651548891226648009 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (822006444549266681115450098254203137273388945907324670470383282397276749746817649651548891226648009 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G009082F03AtanDown ^ 2)) * q11EdgeS002G009082F03AtanH2)) = q11EdgeS002G009082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G009082F03AtanDown ^ 2) 1 4 q11EdgeS002G009082F03AtanH2 q11EdgeS002G009082F03AtanH1 q11EdgeS002G009082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_76ba1a831eebf84c : q11EdgeS002G009082F03AtanH0 = N3.frac (993932079515216430564605532452022244524452329246455977811215731088079106246963010428291170870206916703634344266159184350997) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G009082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082F03AtanH0_exact : hsum (-q11EdgeS002G009082F03AtanDown ^ 2) 0 6 = q11EdgeS002G009082F03AtanH0 := by
  have hBridge1 : q11EdgeS002G009082F03AtanDown = N3.frac (29231127339) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29231127339 : Int) * (29231127339 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (854458805508833220921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G009082F03AtanDown * q11EdgeS002G009082F03AtanDown) = N3.frac (854458805508833220921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082F03AtanDown ^ 2) = (q11EdgeS002G009082F03AtanDown * q11EdgeS002G009082F03AtanDown) := pow_two q11EdgeS002G009082F03AtanDown
  have hBridge8 : (q11EdgeS002G009082F03AtanDown ^ 2) = N3.frac (854458805508833220921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G009082F03AtanDown ^ 2)) = N3.frac (-854458805508833220921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (854458805508833220921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G009082F03AtanH0 = N3.frac (993932079515216430564605532452022244524452329246455977811215731088079106246963010428291170870206916703634344266159184350997) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_76ba1a831eebf84c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G009082F03AtanH1 = N3.frac (822006444549266681115450098254203137273388945907324670470383282397276749746817649651548891226648009) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_34d72f267ec4e0f3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-854458805508833220921 : Int) * (822006444549266681115450098254203137273388945907324670470383282397276749746817649651548891226648009 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-234123548243376452923348769137327092484400992795074628588121180070228229520849504122290142646148399188376943348600598763 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G009082F03AtanDown ^ 2)) * q11EdgeS002G009082F03AtanH1) = N3.frac (-234123548243376452923348769137327092484400992795074628588121180070228229520849504122290142646148399188376943348600598763) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-234123548243376452923348769137327092484400992795074628588121180070228229520849504122290142646148399188376943348600598763 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (993932079515216430564605532452022244524452329246455977811215731088079106246963010428291170870206916703634344266159184350997 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G009082F03AtanDown ^ 2)) * q11EdgeS002G009082F03AtanH1)) = N3.frac (993932079515216430564605532452022244524452329246455977811215731088079106246963010428291170870206916703634344266159184350997) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (993932079515216430564605532452022244524452329246455977811215731088079106246963010428291170870206916703634344266159184350997 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (993932079515216430564605532452022244524452329246455977811215731088079106246963010428291170870206916703634344266159184350997 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G009082F03AtanDown ^ 2)) * q11EdgeS002G009082F03AtanH1)) = q11EdgeS002G009082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G009082F03AtanDown ^ 2) 0 5 q11EdgeS002G009082F03AtanH1 q11EdgeS002G009082F03AtanH0 q11EdgeS002G009082F03AtanH1_exact hBridge33
theorem q11EdgeS002G009082F03AtanP0_exact : (q11EdgeS002G009082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G009082F03AtanP0 := by
  have hBridge1 : q11EdgeS002G009082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G009082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d9fbe56b0022c1a6 : q11EdgeS002G009082F03AtanP1 = N3.frac (854458805508833220921) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G009082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082F03AtanP1_exact : (q11EdgeS002G009082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G009082F03AtanP1 := by
  have hBridge1 : q11EdgeS002G009082F03AtanP1 = N3.frac (854458805508833220921) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d9fbe56b0022c1a6
  have hBridge2 : q11EdgeS002G009082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G009082F03AtanDown = N3.frac (29231127339) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29231127339 : Int) * (29231127339 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (854458805508833220921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G009082F03AtanDown * q11EdgeS002G009082F03AtanDown) = N3.frac (854458805508833220921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082F03AtanDown ^ 2) = (q11EdgeS002G009082F03AtanDown * q11EdgeS002G009082F03AtanDown) := pow_two q11EdgeS002G009082F03AtanDown
  have hBridge10 : (q11EdgeS002G009082F03AtanDown ^ 2) = N3.frac (854458805508833220921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (854458805508833220921 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (854458805508833220921 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G009082F03AtanP0 * (q11EdgeS002G009082F03AtanDown ^ 2)) = N3.frac (854458805508833220921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (854458805508833220921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (854458805508833220921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G009082F03AtanP0 * (q11EdgeS002G009082F03AtanDown ^ 2)) = q11EdgeS002G009082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082F03AtanDown ^ 2) 0 q11EdgeS002G009082F03AtanP0 q11EdgeS002G009082F03AtanP1 q11EdgeS002G009082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_4ee4c9dca640e8cc : q11EdgeS002G009082F03AtanP2 = N3.frac (730099850311582077043828565522839192088241) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G009082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082F03AtanP2_exact : (q11EdgeS002G009082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G009082F03AtanP2 := by
  have hBridge1 : q11EdgeS002G009082F03AtanP2 = N3.frac (730099850311582077043828565522839192088241) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4ee4c9dca640e8cc
  have hBridge2 : q11EdgeS002G009082F03AtanP1 = N3.frac (854458805508833220921) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d9fbe56b0022c1a6
  have hBridge3 : q11EdgeS002G009082F03AtanDown = N3.frac (29231127339) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29231127339 : Int) * (29231127339 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (854458805508833220921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G009082F03AtanDown * q11EdgeS002G009082F03AtanDown) = N3.frac (854458805508833220921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082F03AtanDown ^ 2) = (q11EdgeS002G009082F03AtanDown * q11EdgeS002G009082F03AtanDown) := pow_two q11EdgeS002G009082F03AtanDown
  have hBridge10 : (q11EdgeS002G009082F03AtanDown ^ 2) = N3.frac (854458805508833220921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (854458805508833220921 : Int) * (854458805508833220921 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (730099850311582077043828565522839192088241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G009082F03AtanP1 * (q11EdgeS002G009082F03AtanDown ^ 2)) = N3.frac (730099850311582077043828565522839192088241) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (730099850311582077043828565522839192088241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (730099850311582077043828565522839192088241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G009082F03AtanP1 * (q11EdgeS002G009082F03AtanDown ^ 2)) = q11EdgeS002G009082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082F03AtanDown ^ 2) 1 q11EdgeS002G009082F03AtanP1 q11EdgeS002G009082F03AtanP2 q11EdgeS002G009082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_61ce365d778d6202 : q11EdgeS002G009082F03AtanP3 = N3.frac (623840245999412357638269962414975839359217217910998088079289961) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G009082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082F03AtanP3_exact : (q11EdgeS002G009082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G009082F03AtanP3 := by
  have hBridge1 : q11EdgeS002G009082F03AtanP3 = N3.frac (623840245999412357638269962414975839359217217910998088079289961) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_61ce365d778d6202
  have hBridge2 : q11EdgeS002G009082F03AtanP2 = N3.frac (730099850311582077043828565522839192088241) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4ee4c9dca640e8cc
  have hBridge3 : q11EdgeS002G009082F03AtanDown = N3.frac (29231127339) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29231127339 : Int) * (29231127339 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (854458805508833220921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G009082F03AtanDown * q11EdgeS002G009082F03AtanDown) = N3.frac (854458805508833220921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082F03AtanDown ^ 2) = (q11EdgeS002G009082F03AtanDown * q11EdgeS002G009082F03AtanDown) := pow_two q11EdgeS002G009082F03AtanDown
  have hBridge10 : (q11EdgeS002G009082F03AtanDown ^ 2) = N3.frac (854458805508833220921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (730099850311582077043828565522839192088241 : Int) * (854458805508833220921 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (623840245999412357638269962414975839359217217910998088079289961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G009082F03AtanP2 * (q11EdgeS002G009082F03AtanDown ^ 2)) = N3.frac (623840245999412357638269962414975839359217217910998088079289961) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (623840245999412357638269962414975839359217217910998088079289961 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (623840245999412357638269962414975839359217217910998088079289961 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G009082F03AtanP2 * (q11EdgeS002G009082F03AtanDown ^ 2)) = q11EdgeS002G009082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082F03AtanDown ^ 2) 2 q11EdgeS002G009082F03AtanP2 q11EdgeS002G009082F03AtanP3 q11EdgeS002G009082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_5a8cef8ede1696c1 : q11EdgeS002G009082F03AtanP4 = N3.frac (533045791424994555521858748962826451392486477699202004416448733591814570290330474081) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G009082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082F03AtanP4_exact : (q11EdgeS002G009082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G009082F03AtanP4 := by
  have hBridge1 : q11EdgeS002G009082F03AtanP4 = N3.frac (533045791424994555521858748962826451392486477699202004416448733591814570290330474081) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5a8cef8ede1696c1
  have hBridge2 : q11EdgeS002G009082F03AtanP3 = N3.frac (623840245999412357638269962414975839359217217910998088079289961) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_61ce365d778d6202
  have hBridge3 : q11EdgeS002G009082F03AtanDown = N3.frac (29231127339) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29231127339 : Int) * (29231127339 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (854458805508833220921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G009082F03AtanDown * q11EdgeS002G009082F03AtanDown) = N3.frac (854458805508833220921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082F03AtanDown ^ 2) = (q11EdgeS002G009082F03AtanDown * q11EdgeS002G009082F03AtanDown) := pow_two q11EdgeS002G009082F03AtanDown
  have hBridge10 : (q11EdgeS002G009082F03AtanDown ^ 2) = N3.frac (854458805508833220921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (623840245999412357638269962414975839359217217910998088079289961 : Int) * (854458805508833220921 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (533045791424994555521858748962826451392486477699202004416448733591814570290330474081 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G009082F03AtanP3 * (q11EdgeS002G009082F03AtanDown ^ 2)) = N3.frac (533045791424994555521858748962826451392486477699202004416448733591814570290330474081) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (533045791424994555521858748962826451392486477699202004416448733591814570290330474081 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (533045791424994555521858748962826451392486477699202004416448733591814570290330474081 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G009082F03AtanP3 * (q11EdgeS002G009082F03AtanDown ^ 2)) = q11EdgeS002G009082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082F03AtanDown ^ 2) 3 q11EdgeS002G009082F03AtanP3 q11EdgeS002G009082F03AtanP4 q11EdgeS002G009082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_a3ff507192bcd875 : q11EdgeS002G009082F03AtanP5 = N3.frac (455465670222511501991877120088647832334773133071494834133906700547266111657858737020141142433156137448601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G009082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082F03AtanP5_exact : (q11EdgeS002G009082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G009082F03AtanP5 := by
  have hBridge1 : q11EdgeS002G009082F03AtanP5 = N3.frac (455465670222511501991877120088647832334773133071494834133906700547266111657858737020141142433156137448601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a3ff507192bcd875
  have hBridge2 : q11EdgeS002G009082F03AtanP4 = N3.frac (533045791424994555521858748962826451392486477699202004416448733591814570290330474081) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5a8cef8ede1696c1
  have hBridge3 : q11EdgeS002G009082F03AtanDown = N3.frac (29231127339) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29231127339 : Int) * (29231127339 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (854458805508833220921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G009082F03AtanDown * q11EdgeS002G009082F03AtanDown) = N3.frac (854458805508833220921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082F03AtanDown ^ 2) = (q11EdgeS002G009082F03AtanDown * q11EdgeS002G009082F03AtanDown) := pow_two q11EdgeS002G009082F03AtanDown
  have hBridge10 : (q11EdgeS002G009082F03AtanDown ^ 2) = N3.frac (854458805508833220921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (533045791424994555521858748962826451392486477699202004416448733591814570290330474081 : Int) * (854458805508833220921 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (455465670222511501991877120088647832334773133071494834133906700547266111657858737020141142433156137448601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G009082F03AtanP4 * (q11EdgeS002G009082F03AtanDown ^ 2)) = N3.frac (455465670222511501991877120088647832334773133071494834133906700547266111657858737020141142433156137448601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (455465670222511501991877120088647832334773133071494834133906700547266111657858737020141142433156137448601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (455465670222511501991877120088647832334773133071494834133906700547266111657858737020141142433156137448601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G009082F03AtanP4 * (q11EdgeS002G009082F03AtanDown ^ 2)) = q11EdgeS002G009082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082F03AtanDown ^ 2) 4 q11EdgeS002G009082F03AtanP4 q11EdgeS002G009082F03AtanP5 q11EdgeS002G009082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_08392df288250412 : q11EdgeS002G009082F03AtanP6 = N3.frac (389176652528607326088996970058283863076162800804942840388314391555678247640539794288818949794748904737038823743476033915381521) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G009082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082F03AtanP6_exact : (q11EdgeS002G009082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G009082F03AtanP6 := by
  have hBridge1 : q11EdgeS002G009082F03AtanP6 = N3.frac (389176652528607326088996970058283863076162800804942840388314391555678247640539794288818949794748904737038823743476033915381521) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_08392df288250412
  have hBridge2 : q11EdgeS002G009082F03AtanP5 = N3.frac (455465670222511501991877120088647832334773133071494834133906700547266111657858737020141142433156137448601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a3ff507192bcd875
  have hBridge3 : q11EdgeS002G009082F03AtanDown = N3.frac (29231127339) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29231127339 : Int) * (29231127339 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (854458805508833220921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G009082F03AtanDown * q11EdgeS002G009082F03AtanDown) = N3.frac (854458805508833220921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082F03AtanDown ^ 2) = (q11EdgeS002G009082F03AtanDown * q11EdgeS002G009082F03AtanDown) := pow_two q11EdgeS002G009082F03AtanDown
  have hBridge10 : (q11EdgeS002G009082F03AtanDown ^ 2) = N3.frac (854458805508833220921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (455465670222511501991877120088647832334773133071494834133906700547266111657858737020141142433156137448601 : Int) * (854458805508833220921 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (389176652528607326088996970058283863076162800804942840388314391555678247640539794288818949794748904737038823743476033915381521 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G009082F03AtanP5 * (q11EdgeS002G009082F03AtanDown ^ 2)) = N3.frac (389176652528607326088996970058283863076162800804942840388314391555678247640539794288818949794748904737038823743476033915381521) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (389176652528607326088996970058283863076162800804942840388314391555678247640539794288818949794748904737038823743476033915381521 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (389176652528607326088996970058283863076162800804942840388314391555678247640539794288818949794748904737038823743476033915381521 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G009082F03AtanP5 * (q11EdgeS002G009082F03AtanDown ^ 2)) = q11EdgeS002G009082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082F03AtanDown ^ 2) 5 q11EdgeS002G009082F03AtanP5 q11EdgeS002G009082F03AtanP6 q11EdgeS002G009082F03AtanP5_exact hBridge19
def q11EdgeS002G009082F03AtanSeries : QI := ⟨((456609852361511657784407305195277070607622521236164786947585229901880660726634271502113298066931890133808197528166326092232315559245665146339569924399065242789 : Rat) / (5005 * 2 ^ 520)), ((456609852377136009287498421974662662101448859400926847358732289928015356727924778098996584612909628349317040226153505806377310575144272220378311785518294590299 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS002G009082F03AtanShifted : QI := ⟨((456609852361511657784407305195277070607622521236164786947585229901880660726634271502113298066931890133808197528166326092232315559245665146339569924399065242789 : Rat) / (5005 * 2 ^ 520)), ((456609852377136009287498421974662662101448859400926847358732289928015356727924778098996584612909628349317040226153505806377310575144272220378311785518294590299 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS002G009082F03AtanPositive : QI := ⟨((505988035522519675794910578667437058692125383352505358796456234826784184434917140956383274164490984046895944877073216991394062684637158641290850410446202565064530758180718673 : Rat) / (95462799072265625 * 2 ^ 520)), ((505988035522817686651328938376256826559262097752096194235036382936586007191423845871047397616262546805679139804322431732782353378152640805868872999862051942757989935750920111 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS002G009082F03AtanValue : QI := ⟨((1697884582693 : Rat) / 1099511627776), ((1697884582695 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_4050ce7bcc72c49d : q11EdgeS002G009082F03AtanSeries.lo = N3.frac (456609852361511657784407305195277070607622521236164786947585229901880660726634271502113298066931890133808197528166326092232315559245665146339569924399065242789) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G009082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_446dc7cd653b0214 : q11EdgeS002G009082F03AtanSeries.hi = N3.frac (456609852377136009287498421974662662101448859400926847358732289928015356727924778098996584612909628349317040226153505806377310575144272220378311785518294590299) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G009082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082F03AtanSeries_exact : atser q11EdgeS002G009082F03AtanRatio = q11EdgeS002G009082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G009082F03AtanRatio q11EdgeS002G009082F03AtanDown q11EdgeS002G009082F03AtanUp q11EdgeS002G009082F03AtanH0 q11EdgeS002G009082F03AtanP6 q11EdgeS002G009082F03AtanSeries
    q11EdgeS002G009082F03AtanDown_exact q11EdgeS002G009082F03AtanUp_exact q11EdgeS002G009082F03AtanH0_exact q11EdgeS002G009082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G009082F03AtanDown = N3.frac (29231127339) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G009082F03AtanUp = N3.frac (7307781835) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G009082F03AtanH0 = N3.frac (993932079515216430564605532452022244524452329246455977811215731088079106246963010428291170870206916703634344266159184350997) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_76ba1a831eebf84c
  have hBridge7 : q11EdgeS002G009082F03AtanP6 = N3.frac (389176652528607326088996970058283863076162800804942840388314391555678247640539794288818949794748904737038823743476033915381521) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_08392df288250412
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (29231127339 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29231127339 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G009082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (29231127339 : Int) * (993932079515216430564605532452022244524452329246455977811215731088079106246963010428291170870206916703634344266159184350997 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (29053755182626364869979035985408959137754861535438308601857405537835621379610286139852164143876425823442501641337863626208369378606983 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G009082F03AtanDown * q11EdgeS002G009082F03AtanH0) = N3.frac (29053755182626364869979035985408959137754861535438308601857405537835621379610286139852164143876425823442501641337863626208369378606983) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (29231127339 : Int) * (389176652528607326088996970058283863076162800804942840388314391555678247640539794288818949794748904737038823743476033915381521 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (11376072287429477089235767278558865853388155085824175868007170187130337165292995025553331665366553147899162166632324617875199991118502619 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G009082F03AtanDown * q11EdgeS002G009082F03AtanP6) = N3.frac (11376072287429477089235767278558865853388155085824175868007170187130337165292995025553331665366553147899162166632324617875199991118502619) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11376072287429477089235767278558865853388155085824175868007170187130337165292995025553331665366553147899162166632324617875199991118502619 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (11376072287429477089235767278558865853388155085824175868007170187130337165292995025553331665366553147899162166632324617875199991118502619 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G009082F03AtanDown * q11EdgeS002G009082F03AtanP6) / (13 : Rat)) = N3.frac (11376072287429477089235767278558865853388155085824175868007170187130337165292995025553331665366553147899162166632324617875199991118502619) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((29053755182626364869979035985408959137754861535438308601857405537835621379610286139852164143876425823442501641337863626208369378606983 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (11376072287429477089235767278558865853388155085824175868007170187130337165292995025553331665366553147899162166632324617875199991118502619 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (456609852361511657784407305195277070607622521236164786947585229901880660726634271502113298066931890133808197528166326092232315559245665146339569924399065242789 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G009082F03AtanDown * q11EdgeS002G009082F03AtanH0) - ((q11EdgeS002G009082F03AtanDown * q11EdgeS002G009082F03AtanP6) / (13 : Rat))) = N3.frac (456609852361511657784407305195277070607622521236164786947585229901880660726634271502113298066931890133808197528166326092232315559245665146339569924399065242789) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((29053755182626364869979035985408959137754861535438308601857405537835621379610286139852164143876425823442501641337863626208369378606983 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (11376072287429477089235767278558865853388155085824175868007170187130337165292995025553331665366553147899162166632324617875199991118502619 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (456609852361511657793166880856597767966334062040655113654694109317965276144999792546203657684207496303484262910498572016114670427552555102103473917560312259419 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G009082F03AtanDown * q11EdgeS002G009082F03AtanH0) + ((q11EdgeS002G009082F03AtanDown * q11EdgeS002G009082F03AtanP6) / (13 : Rat))) = N3.frac (456609852361511657793166880856597767966334062040655113654694109317965276144999792546203657684207496303484262910498572016114670427552555102103473917560312259419) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((7307781835 : Int) * 1099511627776 - (29231127339 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G009082F03AtanUp - q11EdgeS002G009082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((456609852361511657793166880856597767966334062040655113654694109317965276144999792546203657684207496303484262910498572016114670427552555102103473917560312259419 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (456609852377136009287498421974662662101448859400926847358732289928015356727924778098996584612909628349317040226153505806377310575144272220378311785518294590299 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G009082F03AtanDown * q11EdgeS002G009082F03AtanH0) + ((q11EdgeS002G009082F03AtanDown * q11EdgeS002G009082F03AtanP6) / (13 : Rat))) + (q11EdgeS002G009082F03AtanUp - q11EdgeS002G009082F03AtanDown)) = N3.frac (456609852377136009287498421974662662101448859400926847358732289928015356727924778098996584612909628349317040226153505806377310575144272220378311785518294590299) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G009082F03AtanSeries.lo = N3.frac (456609852361511657784407305195277070607622521236164786947585229901880660726634271502113298066931890133808197528166326092232315559245665146339569924399065242789) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4050ce7bcc72c49d
  have hBridge52 : q11EdgeS002G009082F03AtanSeries.hi = N3.frac (456609852377136009287498421974662662101448859400926847358732289928015356727924778098996584612909628349317040226153505806377310575144272220378311785518294590299) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_446dc7cd653b0214
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (456609852361511657784407305195277070607622521236164786947585229901880660726634271502113298066931890133808197528166326092232315559245665146339569924399065242789 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (456609852361511657784407305195277070607622521236164786947585229901880660726634271502113298066931890133808197528166326092232315559245665146339569924399065242789 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G009082F03AtanDown * q11EdgeS002G009082F03AtanH0) - ((q11EdgeS002G009082F03AtanDown * q11EdgeS002G009082F03AtanP6) / (13 : Rat))) = q11EdgeS002G009082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (456609852377136009287498421974662662101448859400926847358732289928015356727924778098996584612909628349317040226153505806377310575144272220378311785518294590299 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (456609852377136009287498421974662662101448859400926847358732289928015356727924778098996584612909628349317040226153505806377310575144272220378311785518294590299 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G009082F03AtanDown * q11EdgeS002G009082F03AtanH0) + ((q11EdgeS002G009082F03AtanDown * q11EdgeS002G009082F03AtanP6) / (13 : Rat))) + (q11EdgeS002G009082F03AtanUp - q11EdgeS002G009082F03AtanDown)) = q11EdgeS002G009082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_efd1eeeb44d1d0f5 : q11EdgeS002G009082F03AtanShifted.lo = N3.frac (456609852361511657784407305195277070607622521236164786947585229901880660726634271502113298066931890133808197528166326092232315559245665146339569924399065242789) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G009082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5d88b9e3230d4de1 : q11EdgeS002G009082F03AtanShifted.hi = N3.frac (456609852377136009287498421974662662101448859400926847358732289928015356727924778098996584612909628349317040226153505806377310575144272220378311785518294590299) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G009082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082F03AtanShifted_exact : atanS q11EdgeS002G009082F03AtanReduced = q11EdgeS002G009082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G009082F03AtanReduced q11EdgeS002G009082F03AtanRatio q11EdgeS002G009082F03AtanIndex q11EdgeS002G009082F03AtanSeries q11EdgeS002G009082F03AtanShifted
    q11EdgeS002G009082F03AtanIndex_exact q11EdgeS002G009082F03AtanRatio_exact q11EdgeS002G009082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G009082F03AtanSeries.lo = N3.frac (456609852361511657784407305195277070607622521236164786947585229901880660726634271502113298066931890133808197528166326092232315559245665146339569924399065242789) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4050ce7bcc72c49d
  have hBridge5 : q11EdgeS002G009082F03AtanSeries.hi = N3.frac (456609852377136009287498421974662662101448859400926847358732289928015356727924778098996584612909628349317040226153505806377310575144272220378311785518294590299) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_446dc7cd653b0214
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (456609852361511657784407305195277070607622521236164786947585229901880660726634271502113298066931890133808197528166326092232315559245665146339569924399065242789 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (456609852361511657784407305195277070607622521236164786947585229901880660726634271502113298066931890133808197528166326092232315559245665146339569924399065242789 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G009082F03AtanSeries.lo) = N3.frac (456609852361511657784407305195277070607622521236164786947585229901880660726634271502113298066931890133808197528166326092232315559245665146339569924399065242789) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (456609852377136009287498421974662662101448859400926847358732289928015356727924778098996584612909628349317040226153505806377310575144272220378311785518294590299 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (456609852377136009287498421974662662101448859400926847358732289928015356727924778098996584612909628349317040226153505806377310575144272220378311785518294590299 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G009082F03AtanSeries.hi) = N3.frac (456609852377136009287498421974662662101448859400926847358732289928015356727924778098996584612909628349317040226153505806377310575144272220378311785518294590299) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G009082F03AtanShifted.lo = N3.frac (456609852361511657784407305195277070607622521236164786947585229901880660726634271502113298066931890133808197528166326092232315559245665146339569924399065242789) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_efd1eeeb44d1d0f5
  have hBridge17 : q11EdgeS002G009082F03AtanShifted.hi = N3.frac (456609852377136009287498421974662662101448859400926847358732289928015356727924778098996584612909628349317040226153505806377310575144272220378311785518294590299) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5d88b9e3230d4de1
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (456609852361511657784407305195277070607622521236164786947585229901880660726634271502113298066931890133808197528166326092232315559245665146339569924399065242789 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (456609852361511657784407305195277070607622521236164786947585229901880660726634271502113298066931890133808197528166326092232315559245665146339569924399065242789 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G009082F03AtanSeries.lo) = q11EdgeS002G009082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (456609852377136009287498421974662662101448859400926847358732289928015356727924778098996584612909628349317040226153505806377310575144272220378311785518294590299 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (456609852377136009287498421974662662101448859400926847358732289928015356727924778098996584612909628349317040226153505806377310575144272220378311785518294590299 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G009082F03AtanSeries.hi) = q11EdgeS002G009082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G009082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_656f35467f31b80b : q11EdgeS002G009082F03AtanPositive.lo = N3.frac (505988035522519675794910578667437058692125383352505358796456234826784184434917140956383274164490984046895944877073216991394062684637158641290850410446202565064530758180718673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G009082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c4fcf393560204c0 : q11EdgeS002G009082F03AtanPositive.hi = N3.frac (505988035522817686651328938376256826559262097752096194235036382936586007191423845871047397616262546805679139804322431732782353378152640805868872999862051942757989935750920111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G009082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082F03AtanPositive_exact : atanP q11EdgeS002G009082F03AtanMagnitude = q11EdgeS002G009082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G009082F03AtanMagnitude q11EdgeS002G009082F03AtanReduced q11EdgeS002G009082F03AtanShifted q11EdgeS002G009082F03AtanPositive
    q11EdgeS002G009082F03AtanReduced_exact q11EdgeS002G009082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G009082F03AtanMagnitude = N3.frac (1850698352680999674861) (49201843662500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (49201843662500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49201843662499999999 rfl
  have hInt7 : (1 : Int) * 49201843662500000000 < (1850698352680999674861 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1801496509018499674860 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G009082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G009082F03AtanShifted.lo = N3.frac (456609852361511657784407305195277070607622521236164786947585229901880660726634271502113298066931890133808197528166326092232315559245665146339569924399065242789) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_efd1eeeb44d1d0f5
  have hBridge24 : q11EdgeS002G009082F03AtanShifted.hi = N3.frac (456609852377136009287498421974662662101448859400926847358732289928015356727924778098996584612909628349317040226153505806377310575144272220378311785518294590299) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5d88b9e3230d4de1
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (456609852377136009287498421974662662101448859400926847358732289928015356727924778098996584612909628349317040226153505806377310575144272220378311785518294590299 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (505988035522519675794910578667437058692125383352505358796456234826784184434917140956383274164490984046895944877073216991394062684637158641290850410446202565064530758180718673 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G009082F03AtanShifted.hi) = N3.frac (505988035522519675794910578667437058692125383352505358796456234826784184434917140956383274164490984046895944877073216991394062684637158641290850410446202565064530758180718673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (456609852361511657784407305195277070607622521236164786947585229901880660726634271502113298066931890133808197528166326092232315559245665146339569924399065242789 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (505988035522817686651328938376256826559262097752096194235036382936586007191423845871047397616262546805679139804322431732782353378152640805868872999862051942757989935750920111 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G009082F03AtanShifted.lo) = N3.frac (505988035522817686651328938376256826559262097752096194235036382936586007191423845871047397616262546805679139804322431732782353378152640805868872999862051942757989935750920111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G009082F03AtanPositive.lo = N3.frac (505988035522519675794910578667437058692125383352505358796456234826784184434917140956383274164490984046895944877073216991394062684637158641290850410446202565064530758180718673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_656f35467f31b80b
  have hBridge46 : q11EdgeS002G009082F03AtanPositive.hi = N3.frac (505988035522817686651328938376256826559262097752096194235036382936586007191423845871047397616262546805679139804322431732782353378152640805868872999862051942757989935750920111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c4fcf393560204c0
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (505988035522519675794910578667437058692125383352505358796456234826784184434917140956383274164490984046895944877073216991394062684637158641290850410446202565064530758180718673 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (505988035522519675794910578667437058692125383352505358796456234826784184434917140956383274164490984046895944877073216991394062684637158641290850410446202565064530758180718673 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G009082F03AtanShifted.hi) = q11EdgeS002G009082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (505988035522817686651328938376256826559262097752096194235036382936586007191423845871047397616262546805679139804322431732782353378152640805868872999862051942757989935750920111 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (505988035522817686651328938376256826559262097752096194235036382936586007191423845871047397616262546805679139804322431732782353378152640805868872999862051942757989935750920111 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G009082F03AtanShifted.lo) = q11EdgeS002G009082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G009082F03AtanValue_exact : atanI q11EdgeS002G009082F03AtanArgument = q11EdgeS002G009082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G009082F03AtanArgument q11EdgeS002G009082F03AtanMagnitude q11EdgeS002G009082F03AtanPositive q11EdgeS002G009082F03AtanValue
    q11EdgeS002G009082F03AtanMagnitude_exact q11EdgeS002G009082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G009082F03AtanArgument = N3.frac (1850698352680999674861) (49201843662500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (49201843662500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49201843662499999999 rfl
  have hInt7 : (0 : Int) * 49201843662500000000 ≤ (1850698352680999674861 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1850698352680999674861 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G009082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G009082F03AtanPositive.lo = N3.frac (505988035522519675794910578667437058692125383352505358796456234826784184434917140956383274164490984046895944877073216991394062684637158641290850410446202565064530758180718673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_656f35467f31b80b
  have hBridge10 : q11EdgeS002G009082F03AtanPositive.hi = N3.frac (505988035522817686651328938376256826559262097752096194235036382936586007191423845871047397616262546805679139804322431732782353378152640805868872999862051942757989935750920111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c4fcf393560204c0
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1697884582693 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (505988035522519675794910578667437058692125383352505358796456234826784184434917140956383274164490984046895944877073216991394062684637158641290850410446202565064530758180718673 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 25583830077786282717886578708399868814945182994649047176658231482355879354108934138834549912090607447571958568540918249990032246693105756969214062945007608901416527748661248 rfl
  have hInt13 : (505988035522519675794910578667437058692125383352505358796456234826784184434917140956383274164490984046895944877073216991394062684637158641290850410446202565064530758180718673 : Int) * 1099511627776 < ((1697884582693 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 302082569772617518470433709944042806321940685814261738250619234464067113665998988804980786329732398683231798512627844858032615133550022087668971548751529991098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS002G009082F03AtanPositive.lo) = N3.frac (1697884582693) 1099511627776 := root129_rdn_cert (1697884582693 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1697884582695 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (505988035522817686651328938376256826559262097752096194235036382936586007191423845871047397616262546805679139804322431732782353378152640805868872999862051942757989935750920111 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 25583832062852982225882641457905739504597295630743780196752485314459302514450559960586013487319496850458199808986533635447107499127523356250086692620394687319828135344603135 rfl
  have hInt17 : (505988035522817686651328938376256826559262097752096194235036382936586007191423845871047397616262546805679139804322431732782353378152640805868872999862051942757989935750920111 : Int) * 1099511627776 ≤ (1697884582695 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 302082567787550818962437647194536935632288573178167005230524980631963690505657362983229322754503509280345557272182229472575539881115604488388098919076142912680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS002G009082F03AtanPositive.hi) = N3.frac (1697884582695) 1099511627776 := root129_rup_cert (1697884582695 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G009082F03AtanValue.lo = N3.frac (1697884582693) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G009082F03AtanValue.hi = N3.frac (1697884582695) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1697884582693 : Int) * 1099511627776 = (1697884582693 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G009082F03AtanPositive.lo) = q11EdgeS002G009082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1697884582695 : Int) * 1099511627776 = (1697884582695 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G009082F03AtanPositive.hi) = q11EdgeS002G009082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G009082F03 : EV := ⟨⟨((5284583338919 : Rat) / 1099511627776), ((2642291669463 : Rat) / 549755813888)⟩, ⟨((3901839568331 : Rat) / 2199023255552), ((3901839568333 : Rat) / 2199023255552)⟩, ⟨((1697884582693 : Rat) / 1099511627776), ((1697884582695 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G009082F03AtU_exact : edge q11EdgeS002G009082F03U q11EdgeS002G009082Y = q11EdgeS002G009082F03 := by
  refine q11Edge082_exact q11EdgeS002G009082F03U q11EdgeS002G009082Y q11EdgeS002G009082F03LogArgument q11EdgeS002G009082F03AtanArgument q11EdgeS002G009082F03LogValue q11EdgeS002G009082F03AtanValue q11EdgeS002G009082F03
    q11EdgeS002G009082F03LogArgument_exact q11EdgeS002G009082F03AtanArgument_exact q11EdgeS002G009082F03LogValue_exact q11EdgeS002G009082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G009082F03U = N3.frac (1850698352680999674861) (313977208394829445000) := rfl
  have hBridge5 : q11EdgeS002G009082Y = N3.frac (9840368732500000) (62795441678965889) := rfl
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
  have hInt17 : 0 < (313977208394829445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 313977208394829444999 rfl
  have hInt18 : (0 : Int) * 313977208394829445000 ≤ (1850698352680999674861 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1850698352680999674861 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G009082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62795441678965889 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62795441678965888 rfl
  have hInt22 : (0 : Int) * 62795441678965889 ≤ (9840368732500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9840368732500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G009082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G009082F03LogValue.lo = N3.frac (3901839568331) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G009082F03LogValue.hi = N3.frac (3901839568333) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3901839568331 : Int) * (2199023255552 : Int) = (3901839568331 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082F03LogValue.lo) = N3.frac (3901839568331) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3901839568333 : Int) * (2199023255552 : Int) = (3901839568333 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082F03LogValue.hi) = N3.frac (3901839568333) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G009082F03AtanValue.lo = N3.frac (1697884582693) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G009082F03AtanValue.hi = N3.frac (1697884582695) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3901839568331 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1702816312779 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082F03LogValue.lo) - (1 : Rat)) = N3.frac (1702816312779) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (313977208394829445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (690443182973526590347689328640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1850698352680999674861 : Int) * (1702816312779 : Int) * (690443182973526590347689328640000 : Int) = (3151399344978429195558505879348719 : Int) * 313977208394829445000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G009082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082F03LogValue.lo) - (1 : Rat))) = N3.frac (3151399344978429195558505879348719) (690443182973526590347689328640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62795441678965889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2157634946792270594836529152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (9840368732500000 : Int) * (1697884582693 : Int) * (2157634946792270594836529152 : Int) = (522119073716437745206953125 : Int) * 62795441678965889 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G009082Y * q11EdgeS002G009082F03AtanValue.lo) = N3.frac (522119073716437745206953125) (2157634946792270594836529152) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (690443182973526590347689328640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2157634946792270594836529152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (690443182973526590347689328640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((3151399344978429195558505879348719 : Int) * 2157634946792270594836529152 + (522119073716437745206953125 : Int) * 690443182973526590347689328640000) * (690443182973526590347689328640000 : Int) = (3318477448567689274024730879348719 : Int) * 690443182973526590347689328640000 * 2157634946792270594836529152 := rfl
  have hBridge57 : ((q11EdgeS002G009082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G009082Y * q11EdgeS002G009082F03AtanValue.lo)) = N3.frac (3318477448567689274024730879348719) (690443182973526590347689328640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3901839568333 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1702816312781 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082F03LogValue.hi) - (1 : Rat)) = N3.frac (1702816312781) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (313977208394829445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (690443182973526590347689328640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1850698352680999674861 : Int) * (1702816312781 : Int) * (690443182973526590347689328640000 : Int) = (3151399344982130592263867878698441 : Int) * 313977208394829445000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G009082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082F03LogValue.hi) - (1 : Rat))) = N3.frac (3151399344982130592263867878698441) (690443182973526590347689328640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62795441678965889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2157634946792270594836529152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (9840368732500000 : Int) * (1697884582695 : Int) * (2157634946792270594836529152 : Int) = (522119073717052768252734375 : Int) * 62795441678965889 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G009082Y * q11EdgeS002G009082F03AtanValue.hi) = N3.frac (522119073717052768252734375) (2157634946792270594836529152) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (690443182973526590347689328640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2157634946792270594836529152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (690443182973526590347689328640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((3151399344982130592263867878698441 : Int) * 2157634946792270594836529152 + (522119073717052768252734375 : Int) * 690443182973526590347689328640000) * (690443182973526590347689328640000 : Int) = (3318477448571587478104742878698441 : Int) * 690443182973526590347689328640000 * 2157634946792270594836529152 := rfl
  have hBridge77 : ((q11EdgeS002G009082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G009082Y * q11EdgeS002G009082F03AtanValue.hi)) = N3.frac (3318477448571587478104742878698441) (690443182973526590347689328640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (690443182973526590347689328640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5284583338919 : Int) * 690443182973526590347689328640000 ≤ (3318477448567689274024730879348719 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 506153797885974572165197090258944 rfl
  have hInt80 : (3318477448567689274024730879348719 : Int) * 1099511627776 < ((5284583338919 : Int)+1) * 690443182973526590347689328640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 184289385087552018182492238381055 rfl
  have hBridge81 : (rdn ((q11EdgeS002G009082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G009082Y * q11EdgeS002G009082F03AtanValue.lo))) = N3.frac (5284583338919) 1099511627776 := root129_rdn_cert (5284583338919 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (690443182973526590347689328640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5284583338926 : Int)-1) * 690443182973526590347689328640000 < (3318477448571587478104742878698441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 649615413461852980704150831497215 rfl
  have hInt84 : (3318477448571587478104742878698441 : Int) * 1099511627776 ≤ (5284583338926 : Int) * 690443182973526590347689328640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40827769511673609643538497142784 rfl
  have hBridge85 : (rup ((q11EdgeS002G009082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G009082Y * q11EdgeS002G009082F03AtanValue.hi))) = N3.frac (5284583338926) 1099511627776 := root129_rup_cert (5284583338926 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G009082F03.g.lo = N3.frac (5284583338919) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5284583338919 : Int) * 1099511627776 = (5284583338919 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G009082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G009082Y * q11EdgeS002G009082F03AtanValue.lo))) = q11EdgeS002G009082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G009082F03.g.hi = N3.frac (2642291669463) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5284583338926 : Int) * 549755813888 = (2642291669463 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G009082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G009082Y * q11EdgeS002G009082F03AtanValue.hi))) = q11EdgeS002G009082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G009082F03.l.lo = N3.frac (3901839568331) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3901839568331 : Int) * 2199023255552 = (3901839568331 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082F03LogValue.lo) = q11EdgeS002G009082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G009082F03.l.hi = N3.frac (3901839568333) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3901839568333 : Int) * 2199023255552 = (3901839568333 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082F03LogValue.hi) = q11EdgeS002G009082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G009082F03.a.lo = N3.frac (1697884582693) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1697884582693 : Int) * 1099511627776 = (1697884582693 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G009082F03AtanValue.lo = q11EdgeS002G009082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G009082F03.a.hi = N3.frac (1697884582695) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1697884582695 : Int) * 1099511627776 = (1697884582695 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G009082F03AtanValue.hi = q11EdgeS002G009082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G009082F03_exact : edge (q11EdgeS002G009082X + frequencyEdge 3) q11EdgeS002G009082Y = q11EdgeS002G009082F03 := by
  rw [q11EdgeS002G009082F03U_exact]
  exact q11EdgeS002G009082F03AtU_exact

end Li2Lean.P0.Q11Data
end
