/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G013.Coordinates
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
def q11EdgeS000G013082P00U : Rat := ((26954463628746060831 : Rat) / 12501340258005845000)
def q11EdgeS000G013082P00LogArgument : Rat := ((726630965100999908507736516499552410561 : Rat) / 156283508246437647231616054164025000000)
def q11EdgeS000G013082P00AtanArgument : Rat := ((8984821209582020277 : Rat) / 98801477500000000)
theorem q11EdgeS000G013082P00U_exact : q11EdgeS000G013082X - pinnedEdge 0 = q11EdgeS000G013082P00U := by
  have hBridge1 : q11EdgeS000G013082X = N3.frac (30079798693247522081) (12501340258005845000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (12501340258005845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12501340258005845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((30079798693247522081 : Int) * 32 - (8 : Int) * 12501340258005845000) * (12501340258005845000 : Int) = (26954463628746060831 : Int) * 12501340258005845000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G013082X - pinnedEdge 0) = N3.frac (26954463628746060831) (12501340258005845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G013082P00U = N3.frac (26954463628746060831) (12501340258005845000) := rfl
  have hInt9 : (12501340258005845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12501340258005845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (26954463628746060831 : Int) * 12501340258005845000 = (26954463628746060831 : Int) * 12501340258005845000 := rfl
  have hBridge12 : (q11EdgeS000G013082X - pinnedEdge 0) = q11EdgeS000G013082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G013082P00LogArgument_exact : q11EdgeS000G013082P00U ^ 2 + q11EdgeS000G013082Y ^ 2 = q11EdgeS000G013082P00LogArgument := by
  have hBridge1 : q11EdgeS000G013082P00U = N3.frac (26954463628746060831) (12501340258005845000) := rfl
  have hInt2 : (12501340258005845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (12501340258005845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (156283508246437647231616054164025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (26954463628746060831 : Int) * (26954463628746060831 : Int) * (156283508246437647231616054164025000000 : Int) = (726543109513394261451486516499552410561 : Int) * 12501340258005845000 * 12501340258005845000 := rfl
  have hBridge6 : (q11EdgeS000G013082P00U * q11EdgeS000G013082P00U) = N3.frac (726543109513394261451486516499552410561) (156283508246437647231616054164025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P00U ^ 2) = (q11EdgeS000G013082P00U * q11EdgeS000G013082P00U) := pow_two q11EdgeS000G013082P00U
  have hBridge8 : (q11EdgeS000G013082P00U ^ 2) = N3.frac (726543109513394261451486516499552410561) (156283508246437647231616054164025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082Y = N3.frac (59280886500000) (2500268051601169) := rfl
  have hInt10 : (2500268051601169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2500268051601169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6251340329857505889264642166561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (59280886500000 : Int) * (59280886500000 : Int) * (6251340329857505889264642166561 : Int) = (3514223504225882250000000000 : Int) * 2500268051601169 * 2500268051601169 := rfl
  have hBridge14 : (q11EdgeS000G013082Y * q11EdgeS000G013082Y) = N3.frac (3514223504225882250000000000) (6251340329857505889264642166561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G013082Y ^ 2) = (q11EdgeS000G013082Y * q11EdgeS000G013082Y) := pow_two q11EdgeS000G013082Y
  have hBridge16 : (q11EdgeS000G013082Y ^ 2) = N3.frac (3514223504225882250000000000) (6251340329857505889264642166561) := hBridge15.trans hBridge14
  have hInt17 : (156283508246437647231616054164025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6251340329857505889264642166561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (156283508246437647231616054164025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((726543109513394261451486516499552410561 : Int) * 6251340329857505889264642166561 + (3514223504225882250000000000 : Int) * 156283508246437647231616054164025000000) * (156283508246437647231616054164025000000 : Int) = (726630965100999908507736516499552410561 : Int) * 156283508246437647231616054164025000000 * 6251340329857505889264642166561 := rfl
  have hBridge21 : ((q11EdgeS000G013082P00U ^ 2) + (q11EdgeS000G013082Y ^ 2)) = N3.frac (726630965100999908507736516499552410561) (156283508246437647231616054164025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G013082P00LogArgument = N3.frac (726630965100999908507736516499552410561) (156283508246437647231616054164025000000) := rfl
  have hInt23 : (156283508246437647231616054164025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (156283508246437647231616054164025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (726630965100999908507736516499552410561 : Int) * 156283508246437647231616054164025000000 = (726630965100999908507736516499552410561 : Int) * 156283508246437647231616054164025000000 := rfl
  have hBridge26 : ((q11EdgeS000G013082P00U ^ 2) + (q11EdgeS000G013082Y ^ 2)) = q11EdgeS000G013082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G013082P00AtanArgument_exact : q11EdgeS000G013082P00U / q11EdgeS000G013082Y = q11EdgeS000G013082P00AtanArgument := by
  have hBridge1 : q11EdgeS000G013082P00U = N3.frac (26954463628746060831) (12501340258005845000) := rfl
  have hBridge2 : q11EdgeS000G013082Y = N3.frac (59280886500000) (2500268051601169) := rfl
  have hInt3 : (12501340258005845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2500268051601169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (98801477500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (59280886500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (26954463628746060831 : Int) * 2500268051601169 * (98801477500000000 : Int) = (8984821209582020277 : Int) * 12501340258005845000 * (59280886500000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G013082P00U / q11EdgeS000G013082Y) = N3.frac (8984821209582020277) (98801477500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G013082P00AtanArgument = N3.frac (8984821209582020277) (98801477500000000) := rfl
  have hInt10 : (98801477500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (98801477500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8984821209582020277 : Int) * 98801477500000000 = (8984821209582020277 : Int) * 98801477500000000 := rfl
  have hBridge13 : (q11EdgeS000G013082P00U / q11EdgeS000G013082Y) = q11EdgeS000G013082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G013082P00LogK : Int := 2
def q11EdgeS000G013082P00LogDown : Rat := ((639014317789 : Rat) / 549755813888)
def q11EdgeS000G013082P00LogUp : Rat := ((1278028635579 : Rat) / 1099511627776)
def q11EdgeS000G013082P00LogY : Rat := ((89258503901 : Rat) / 1188770131677)
theorem q11EdgeS000G013082P00LogK_exact : logRed q11EdgeS000G013082P00LogArgument = q11EdgeS000G013082P00LogK := by
  have hBridge1 : q11EdgeS000G013082P00LogArgument = N3.frac (726630965100999908507736516499552410561) (156283508246437647231616054164025000000) := rfl
  have hInt2 : (156283508246437647231616054164025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (33452080515461825997099455484921847041 : Int) * 726630965100999908507736516499552410561 + (-155533477731105682619978755775703392483 : Int) * 156283508246437647231616054164025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G013082P00LogArgument.num = (726630965100999908507736516499552410561 : Int) ∧ q11EdgeS000G013082P00LogArgument.den = (156283508246437647231616054164025000000 : Nat) := N3.canonical hInt2 (33452080515461825997099455484921847041) (-155533477731105682619978755775703392483) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 129 ≤ 726630965100999908507736516499552410561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (726630965100999908507736516499552410561 : Nat) < 2 ^ (129 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 726630965100999908507736516499552410561 = 129 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 126 ≤ 156283508246437647231616054164025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (156283508246437647231616054164025000000 : Nat) < 2 ^ (126 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 156283508246437647231616054164025000000 = 126 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (156283508246437647231616054164025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1250268065971501177852928433312200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (726630965100999908507736516499552410561 : Int) * 1 * (1250268065971501177852928433312200000000 : Int) = (726630965100999908507736516499552410561 : Int) * 156283508246437647231616054164025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS000G013082P00LogArgument / pow2z (3 : Int)) = N3.frac (726630965100999908507736516499552410561) (1250268065971501177852928433312200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1250268065971501177852928433312200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1250268065971501177852928433312199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (726630965100999908507736516499552410561 : Int) * 3 ≤ (4 : Int) * 1250268065971501177852928433312200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2821179368583004985888504183750142768317 rfl
  have hBridge42 : (q11EdgeS000G013082P00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (1250268065971501177852928433312200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1250268065971501177852928433312199999999 rfl
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : (726630965100999908507736516499552410561 : Int) * 3 < (2 : Int) * 1250268065971501177852928433312200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 320643236640002630182647317125742768316 rfl
  have hBridge46 : (q11EdgeS000G013082P00LogArgument / pow2z (3 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (129 : Int) - 126 = 3 := rfl
  have he : (Nat.log2 q11EdgeS000G013082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G013082P00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 726630965100999908507736516499552410561 : Int) - (Nat.log2 156283508246437647231616054164025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS000G013082P00LogArgument 3 he hBridge42 hBridge46
theorem q11EdgeS000G013082P00LogDown_exact : rdn (q11EdgeS000G013082P00LogArgument / pow2z q11EdgeS000G013082P00LogK) = q11EdgeS000G013082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G013082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G013082P00LogK]
  have hBridge8 : pow2z q11EdgeS000G013082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082P00LogArgument = N3.frac (726630965100999908507736516499552410561) (156283508246437647231616054164025000000) := rfl
  have hInt10 : (156283508246437647231616054164025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (625134032985750588926464216656100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (726630965100999908507736516499552410561 : Int) * 1 * (625134032985750588926464216656100000000 : Int) = (726630965100999908507736516499552410561 : Int) * 156283508246437647231616054164025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G013082P00LogArgument / pow2z q11EdgeS000G013082P00LogK) = N3.frac (726630965100999908507736516499552410561) (625134032985750588926464216656100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (625134032985750588926464216656100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1278028635578 : Int) * 625134032985750588926464216656100000000 ≤ (726630965100999908507736516499552410561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 494986966669429756902687860623963342336 rfl
  have hInt18 : (726630965100999908507736516499552410561 : Int) * 1099511627776 < ((1278028635578 : Int)+1) * 625134032985750588926464216656100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 130147066316320832023776356032136657663 rfl
  have hBridge19 : (rdn (q11EdgeS000G013082P00LogArgument / pow2z q11EdgeS000G013082P00LogK)) = N3.frac (1278028635578) 1099511627776 := root129_rdn_cert (1278028635578 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G013082P00LogDown = N3.frac (639014317789) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1278028635578 : Int) * 549755813888 = (639014317789 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G013082P00LogArgument / pow2z q11EdgeS000G013082P00LogK)) = q11EdgeS000G013082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G013082P00LogUp_exact : rup (q11EdgeS000G013082P00LogArgument / pow2z q11EdgeS000G013082P00LogK) = q11EdgeS000G013082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G013082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G013082P00LogK]
  have hBridge8 : pow2z q11EdgeS000G013082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082P00LogArgument = N3.frac (726630965100999908507736516499552410561) (156283508246437647231616054164025000000) := rfl
  have hInt10 : (156283508246437647231616054164025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (625134032985750588926464216656100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (726630965100999908507736516499552410561 : Int) * 1 * (625134032985750588926464216656100000000 : Int) = (726630965100999908507736516499552410561 : Int) * 156283508246437647231616054164025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G013082P00LogArgument / pow2z q11EdgeS000G013082P00LogK) = N3.frac (726630965100999908507736516499552410561) (625134032985750588926464216656100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (625134032985750588926464216656100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1278028635579 : Int)-1) * 625134032985750588926464216656100000000 < (726630965100999908507736516499552410561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 494986966669429756902687860623963342335 rfl
  have hInt18 : (726630965100999908507736516499552410561 : Int) * 1099511627776 ≤ (1278028635579 : Int) * 625134032985750588926464216656100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 130147066316320832023776356032136657664 rfl
  have hBridge19 : (rup (q11EdgeS000G013082P00LogArgument / pow2z q11EdgeS000G013082P00LogK)) = N3.frac (1278028635579) 1099511627776 := root129_rup_cert (1278028635579 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G013082P00LogUp = N3.frac (1278028635579) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1278028635579 : Int) * 1099511627776 = (1278028635579 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G013082P00LogArgument / pow2z q11EdgeS000G013082P00LogK)) = q11EdgeS000G013082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G013082P00LogY_exact : logCoordinate q11EdgeS000G013082P00LogDown = q11EdgeS000G013082P00LogY := by
  have hBridge1 : q11EdgeS000G013082P00LogDown = N3.frac (639014317789) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((639014317789 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (89258503901 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G013082P00LogDown - (1 : Rat)) = N3.frac (89258503901) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((639014317789 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1188770131677 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G013082P00LogDown + (1 : Rat)) = N3.frac (1188770131677) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1188770131677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1188770131677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (89258503901 : Int) * 549755813888 * (1188770131677 : Int) = (89258503901 : Int) * 549755813888 * (1188770131677 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G013082P00LogDown - (1 : Rat)) / (q11EdgeS000G013082P00LogDown + (1 : Rat))) = N3.frac (89258503901) (1188770131677) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G013082P00LogDown = ((q11EdgeS000G013082P00LogDown - (1 : Rat)) / (q11EdgeS000G013082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G013082P00LogDown = N3.frac (89258503901) (1188770131677) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G013082P00LogY = N3.frac (89258503901) (1188770131677) := rfl
  have hInt23 : (1188770131677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1188770131677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (89258503901 : Int) * 1188770131677 = (89258503901 : Int) * 1188770131677 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G013082P00LogDown = q11EdgeS000G013082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G013082P00LogH0 : Rat := ((103523375992072085633060561922885282061003288570965761266859811295193334981674147343280023452932245723533883475807169447228 : Rat) / 103328537407828237062632049681110468455958816701489275673545881192786353621312339294425652924063727693709089608394355698565)
def q11EdgeS000G013082P00LogH1 : Rat := ((24455455644998277991247234592701994265944196095157527607227030392559322383147877877840664507867263 : Rat) / 73118035190240132898034509172329882776521905343715434256311711603407337432370901763804591961611485)
def q11EdgeS000G013082P00LogH2 : Rat := ((10389909836840345666114849362749180406086664709915295304682660407379046368 : Rat) / 51740276250887485022115170915554582197799302890733387974938570193464366965)
def q11EdgeS000G013082P00LogH3 : Rat := ((7354817262215286079003562244771831336354295705165 : Rat) / 51257923594009301638002281102232796734374932815519)
def q11EdgeS000G013082P00LogH4 : Rat := ((578393422604024985078364 : Rat) / 5181639561880290369051873)
def q11EdgeS000G013082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G013082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G013082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G013082P00LogP1 : Rat := ((7967080518644832217801 : Rat) / 1413174425967351918832329)
def q11EdgeS000G013082P00LogP2 : Rat := ((63474371990570008724057968390950156301275601 : Rat) / 1997061958208154609272816146840238833806815564241)
def q11EdgeS000G013082P00LogP3 : Rat := ((505705432519285516284737211653889015758970523981240458918159173401 : Rat) / 2822196886412044637569918413575704483516325612221821162269376556007147289)
def q11EdgeS000G013082P00LogP4 : Rat := ((4028995899597258451677126405887166134384739042585762659959655648069358510654499757911201 : Rat) / 3988256464922189067165518682127084515083013018748114595798820632913127496311140096207523197906081)
def q11EdgeS000G013082P00LogP5 : Rat := ((32099334741381228218016113504661354623776865784097253313775641901490848275721780842586761228036215336049489001 : Rat) / 5636102040426994748870839073515116461234117274626687764011593519606528379344309416059581068585294237838677615003328492649)
def q11EdgeS000G013082P00LogP6 : Rat := ((255737984479517636957889580674916834226147215021089003424009002307306656165067621001177082789371582314728937938813583016407585906801 : Rat) / 7964795265673839182255425491484952058279665995941095932271210104980184734085827791722815697800874208945415460144822448828531396191164451740049521)
theorem q11EdgeS000G013082P00LogH6_exact : hsum (q11EdgeS000G013082P00LogY ^ 2) 6 0 = q11EdgeS000G013082P00LogH6 := by
  have hBridge1 : q11EdgeS000G013082P00LogY = N3.frac (89258503901) (1188770131677) := rfl
  have hInt2 : (1188770131677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1188770131677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1413174425967351918832329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (89258503901 : Int) * (89258503901 : Int) * (1413174425967351918832329 : Int) = (7967080518644832217801 : Int) * 1188770131677 * 1188770131677 := rfl
  have hBridge6 : (q11EdgeS000G013082P00LogY * q11EdgeS000G013082P00LogY) = N3.frac (7967080518644832217801) (1413174425967351918832329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P00LogY ^ 2) = (q11EdgeS000G013082P00LogY * q11EdgeS000G013082P00LogY) := pow_two q11EdgeS000G013082P00LogY
  have hBridge8 : (q11EdgeS000G013082P00LogY ^ 2) = N3.frac (7967080518644832217801) (1413174425967351918832329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G013082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G013082P00LogH5_exact : hsum (q11EdgeS000G013082P00LogY ^ 2) 5 1 = q11EdgeS000G013082P00LogH5 := by
  have hBridge1 : q11EdgeS000G013082P00LogY = N3.frac (89258503901) (1188770131677) := rfl
  have hInt2 : (1188770131677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1188770131677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1413174425967351918832329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (89258503901 : Int) * (89258503901 : Int) * (1413174425967351918832329 : Int) = (7967080518644832217801 : Int) * 1188770131677 * 1188770131677 := rfl
  have hBridge6 : (q11EdgeS000G013082P00LogY * q11EdgeS000G013082P00LogY) = N3.frac (7967080518644832217801) (1413174425967351918832329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P00LogY ^ 2) = (q11EdgeS000G013082P00LogY * q11EdgeS000G013082P00LogY) := pow_two q11EdgeS000G013082P00LogY
  have hBridge8 : (q11EdgeS000G013082P00LogY ^ 2) = N3.frac (7967080518644832217801) (1413174425967351918832329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G013082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1413174425967351918832329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7967080518644832217801 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1413174425967351918832329 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G013082P00LogY ^ 2) * q11EdgeS000G013082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G013082P00LogY ^ 2) * q11EdgeS000G013082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G013082P00LogY ^ 2) * q11EdgeS000G013082P00LogH6)) = q11EdgeS000G013082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G013082P00LogY ^ 2) 5 0 q11EdgeS000G013082P00LogH6 q11EdgeS000G013082P00LogH5 q11EdgeS000G013082P00LogH6_exact hBridge32
theorem q11EdgeS000G013082P00LogH4_exact : hsum (q11EdgeS000G013082P00LogY ^ 2) 4 2 = q11EdgeS000G013082P00LogH4 := by
  have hBridge1 : q11EdgeS000G013082P00LogY = N3.frac (89258503901) (1188770131677) := rfl
  have hInt2 : (1188770131677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1188770131677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1413174425967351918832329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (89258503901 : Int) * (89258503901 : Int) * (1413174425967351918832329 : Int) = (7967080518644832217801 : Int) * 1188770131677 * 1188770131677 := rfl
  have hBridge6 : (q11EdgeS000G013082P00LogY * q11EdgeS000G013082P00LogY) = N3.frac (7967080518644832217801) (1413174425967351918832329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P00LogY ^ 2) = (q11EdgeS000G013082P00LogY * q11EdgeS000G013082P00LogY) := pow_two q11EdgeS000G013082P00LogY
  have hBridge8 : (q11EdgeS000G013082P00LogY ^ 2) = N3.frac (7967080518644832217801) (1413174425967351918832329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082P00LogH4 = N3.frac (578393422604024985078364) (5181639561880290369051873) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G013082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1413174425967351918832329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15544918685640871107155619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7967080518644832217801 : Int) * (1 : Int) * (15544918685640871107155619 : Int) = (7967080518644832217801 : Int) * 1413174425967351918832329 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G013082P00LogY ^ 2) * q11EdgeS000G013082P00LogH5) = N3.frac (7967080518644832217801) (15544918685640871107155619) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15544918685640871107155619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5181639561880290369051873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15544918685640871107155619 + (7967080518644832217801 : Int) * 9) * (5181639561880290369051873 : Int) = (578393422604024985078364 : Int) * 9 * 15544918685640871107155619 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G013082P00LogY ^ 2) * q11EdgeS000G013082P00LogH5)) = N3.frac (578393422604024985078364) (5181639561880290369051873) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5181639561880290369051873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5181639561880290369051873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (578393422604024985078364 : Int) * 5181639561880290369051873 = (578393422604024985078364 : Int) * 5181639561880290369051873 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G013082P00LogY ^ 2) * q11EdgeS000G013082P00LogH5)) = q11EdgeS000G013082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G013082P00LogY ^ 2) 4 1 q11EdgeS000G013082P00LogH5 q11EdgeS000G013082P00LogH4 q11EdgeS000G013082P00LogH5_exact hBridge32
theorem q11EdgeS000G013082P00LogH3_exact : hsum (q11EdgeS000G013082P00LogY ^ 2) 3 3 = q11EdgeS000G013082P00LogH3 := by
  have hBridge1 : q11EdgeS000G013082P00LogY = N3.frac (89258503901) (1188770131677) := rfl
  have hInt2 : (1188770131677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1188770131677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1413174425967351918832329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (89258503901 : Int) * (89258503901 : Int) * (1413174425967351918832329 : Int) = (7967080518644832217801 : Int) * 1188770131677 * 1188770131677 := rfl
  have hBridge6 : (q11EdgeS000G013082P00LogY * q11EdgeS000G013082P00LogY) = N3.frac (7967080518644832217801) (1413174425967351918832329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P00LogY ^ 2) = (q11EdgeS000G013082P00LogY * q11EdgeS000G013082P00LogY) := pow_two q11EdgeS000G013082P00LogY
  have hBridge8 : (q11EdgeS000G013082P00LogY ^ 2) = N3.frac (7967080518644832217801) (1413174425967351918832329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082P00LogH3 = N3.frac (7354817262215286079003562244771831336354295705165) (51257923594009301638002281102232796734374932815519) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G013082P00LogH4 = N3.frac (578393422604024985078364) (5181639561880290369051873) := rfl
  have hInt19 : (1413174425967351918832329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5181639561880290369051873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7322560513429900234000325871747542390624990402217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7967080518644832217801 : Int) * (578393422604024985078364 : Int) * (7322560513429900234000325871747542390624990402217 : Int) = (4608106969340835000462339003469849389900757564 : Int) * 1413174425967351918832329 * 5181639561880290369051873 := rfl
  have hBridge23 : ((q11EdgeS000G013082P00LogY ^ 2) * q11EdgeS000G013082P00LogH4) = N3.frac (4608106969340835000462339003469849389900757564) (7322560513429900234000325871747542390624990402217) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7322560513429900234000325871747542390624990402217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (51257923594009301638002281102232796734374932815519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7322560513429900234000325871747542390624990402217 + (4608106969340835000462339003469849389900757564 : Int) * 7) * (51257923594009301638002281102232796734374932815519 : Int) = (7354817262215286079003562244771831336354295705165 : Int) * 7 * 7322560513429900234000325871747542390624990402217 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G013082P00LogY ^ 2) * q11EdgeS000G013082P00LogH4)) = N3.frac (7354817262215286079003562244771831336354295705165) (51257923594009301638002281102232796734374932815519) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (51257923594009301638002281102232796734374932815519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (51257923594009301638002281102232796734374932815519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7354817262215286079003562244771831336354295705165 : Int) * 51257923594009301638002281102232796734374932815519 = (7354817262215286079003562244771831336354295705165 : Int) * 51257923594009301638002281102232796734374932815519 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G013082P00LogY ^ 2) * q11EdgeS000G013082P00LogH4)) = q11EdgeS000G013082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G013082P00LogY ^ 2) 3 2 q11EdgeS000G013082P00LogH4 q11EdgeS000G013082P00LogH3 q11EdgeS000G013082P00LogH4_exact hBridge32
theorem q11EdgeS000G013082P00LogH2_exact : hsum (q11EdgeS000G013082P00LogY ^ 2) 2 4 = q11EdgeS000G013082P00LogH2 := by
  have hBridge1 : q11EdgeS000G013082P00LogY = N3.frac (89258503901) (1188770131677) := rfl
  have hInt2 : (1188770131677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1188770131677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1413174425967351918832329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (89258503901 : Int) * (89258503901 : Int) * (1413174425967351918832329 : Int) = (7967080518644832217801 : Int) * 1188770131677 * 1188770131677 := rfl
  have hBridge6 : (q11EdgeS000G013082P00LogY * q11EdgeS000G013082P00LogY) = N3.frac (7967080518644832217801) (1413174425967351918832329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P00LogY ^ 2) = (q11EdgeS000G013082P00LogY * q11EdgeS000G013082P00LogY) := pow_two q11EdgeS000G013082P00LogY
  have hBridge8 : (q11EdgeS000G013082P00LogY ^ 2) = N3.frac (7967080518644832217801) (1413174425967351918832329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082P00LogH2 = N3.frac (10389909836840345666114849362749180406086664709915295304682660407379046368) (51740276250887485022115170915554582197799302890733387974938570193464366965) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G013082P00LogH3 = N3.frac (7354817262215286079003562244771831336354295705165) (51257923594009301638002281102232796734374932815519) := rfl
  have hInt19 : (1413174425967351918832329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (51257923594009301638002281102232796734374932815519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10348055250177497004423034183110916439559860578146677594987714038692873393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7967080518644832217801 : Int) * (7354817262215286079003562244771831336354295705165 : Int) * (10348055250177497004423034183110916439559860578146677594987714038692873393 : Int) = (8370917332569732338363035927652793305360826353723541938989273737234595 : Int) * 1413174425967351918832329 * 51257923594009301638002281102232796734374932815519 := rfl
  have hBridge23 : ((q11EdgeS000G013082P00LogY ^ 2) * q11EdgeS000G013082P00LogH3) = N3.frac (8370917332569732338363035927652793305360826353723541938989273737234595) (10348055250177497004423034183110916439559860578146677594987714038692873393) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10348055250177497004423034183110916439559860578146677594987714038692873393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (51740276250887485022115170915554582197799302890733387974938570193464366965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10348055250177497004423034183110916439559860578146677594987714038692873393 + (8370917332569732338363035927652793305360826353723541938989273737234595 : Int) * 5) * (51740276250887485022115170915554582197799302890733387974938570193464366965 : Int) = (10389909836840345666114849362749180406086664709915295304682660407379046368 : Int) * 5 * 10348055250177497004423034183110916439559860578146677594987714038692873393 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G013082P00LogY ^ 2) * q11EdgeS000G013082P00LogH3)) = N3.frac (10389909836840345666114849362749180406086664709915295304682660407379046368) (51740276250887485022115170915554582197799302890733387974938570193464366965) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (51740276250887485022115170915554582197799302890733387974938570193464366965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (51740276250887485022115170915554582197799302890733387974938570193464366965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10389909836840345666114849362749180406086664709915295304682660407379046368 : Int) * 51740276250887485022115170915554582197799302890733387974938570193464366965 = (10389909836840345666114849362749180406086664709915295304682660407379046368 : Int) * 51740276250887485022115170915554582197799302890733387974938570193464366965 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G013082P00LogY ^ 2) * q11EdgeS000G013082P00LogH3)) = q11EdgeS000G013082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G013082P00LogY ^ 2) 2 3 q11EdgeS000G013082P00LogH3 q11EdgeS000G013082P00LogH2 q11EdgeS000G013082P00LogH3_exact hBridge32
theorem q11EdgeS000G013082P00LogH1_exact : hsum (q11EdgeS000G013082P00LogY ^ 2) 1 5 = q11EdgeS000G013082P00LogH1 := by
  have hBridge1 : q11EdgeS000G013082P00LogY = N3.frac (89258503901) (1188770131677) := rfl
  have hInt2 : (1188770131677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1188770131677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1413174425967351918832329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (89258503901 : Int) * (89258503901 : Int) * (1413174425967351918832329 : Int) = (7967080518644832217801 : Int) * 1188770131677 * 1188770131677 := rfl
  have hBridge6 : (q11EdgeS000G013082P00LogY * q11EdgeS000G013082P00LogY) = N3.frac (7967080518644832217801) (1413174425967351918832329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P00LogY ^ 2) = (q11EdgeS000G013082P00LogY * q11EdgeS000G013082P00LogY) := pow_two q11EdgeS000G013082P00LogY
  have hBridge8 : (q11EdgeS000G013082P00LogY ^ 2) = N3.frac (7967080518644832217801) (1413174425967351918832329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082P00LogH1 = N3.frac (24455455644998277991247234592701994265944196095157527607227030392559322383147877877840664507867263) (73118035190240132898034509172329882776521905343715434256311711603407337432370901763804591961611485) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G013082P00LogH2 = N3.frac (10389909836840345666114849362749180406086664709915295304682660407379046368) (51740276250887485022115170915554582197799302890733387974938570193464366965) := rfl
  have hInt19 : (1413174425967351918832329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (51740276250887485022115170915554582197799302890733387974938570193464366965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (73118035190240132898034509172329882776521905343715434256311711603407337432370901763804591961611485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7967080518644832217801 : Int) * (10389909836840345666114849362749180406086664709915295304682660407379046368 : Int) * (73118035190240132898034509172329882776521905343715434256311711603407337432370901763804591961611485 : Int) = (82777248251567025235731535258700007103560980585716188456459858090209905690910623239133853996768 : Int) * 1413174425967351918832329 * 51740276250887485022115170915554582197799302890733387974938570193464366965 := rfl
  have hBridge23 : ((q11EdgeS000G013082P00LogY ^ 2) * q11EdgeS000G013082P00LogH2) = N3.frac (82777248251567025235731535258700007103560980585716188456459858090209905690910623239133853996768) (73118035190240132898034509172329882776521905343715434256311711603407337432370901763804591961611485) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (73118035190240132898034509172329882776521905343715434256311711603407337432370901763804591961611485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (73118035190240132898034509172329882776521905343715434256311711603407337432370901763804591961611485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 73118035190240132898034509172329882776521905343715434256311711603407337432370901763804591961611485 + (82777248251567025235731535258700007103560980585716188456459858090209905690910623239133853996768 : Int) * 3) * (73118035190240132898034509172329882776521905343715434256311711603407337432370901763804591961611485 : Int) = (24455455644998277991247234592701994265944196095157527607227030392559322383147877877840664507867263 : Int) * 3 * 73118035190240132898034509172329882776521905343715434256311711603407337432370901763804591961611485 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G013082P00LogY ^ 2) * q11EdgeS000G013082P00LogH2)) = N3.frac (24455455644998277991247234592701994265944196095157527607227030392559322383147877877840664507867263) (73118035190240132898034509172329882776521905343715434256311711603407337432370901763804591961611485) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (73118035190240132898034509172329882776521905343715434256311711603407337432370901763804591961611485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (73118035190240132898034509172329882776521905343715434256311711603407337432370901763804591961611485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (24455455644998277991247234592701994265944196095157527607227030392559322383147877877840664507867263 : Int) * 73118035190240132898034509172329882776521905343715434256311711603407337432370901763804591961611485 = (24455455644998277991247234592701994265944196095157527607227030392559322383147877877840664507867263 : Int) * 73118035190240132898034509172329882776521905343715434256311711603407337432370901763804591961611485 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G013082P00LogY ^ 2) * q11EdgeS000G013082P00LogH2)) = q11EdgeS000G013082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G013082P00LogY ^ 2) 1 4 q11EdgeS000G013082P00LogH2 q11EdgeS000G013082P00LogH1 q11EdgeS000G013082P00LogH2_exact hBridge32
theorem q11EdgeS000G013082P00LogH0_exact : hsum (q11EdgeS000G013082P00LogY ^ 2) 0 6 = q11EdgeS000G013082P00LogH0 := by
  have hBridge1 : q11EdgeS000G013082P00LogY = N3.frac (89258503901) (1188770131677) := rfl
  have hInt2 : (1188770131677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1188770131677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1413174425967351918832329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (89258503901 : Int) * (89258503901 : Int) * (1413174425967351918832329 : Int) = (7967080518644832217801 : Int) * 1188770131677 * 1188770131677 := rfl
  have hBridge6 : (q11EdgeS000G013082P00LogY * q11EdgeS000G013082P00LogY) = N3.frac (7967080518644832217801) (1413174425967351918832329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P00LogY ^ 2) = (q11EdgeS000G013082P00LogY * q11EdgeS000G013082P00LogY) := pow_two q11EdgeS000G013082P00LogY
  have hBridge8 : (q11EdgeS000G013082P00LogY ^ 2) = N3.frac (7967080518644832217801) (1413174425967351918832329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082P00LogH0 = N3.frac (103523375992072085633060561922885282061003288570965761266859811295193334981674147343280023452932245723533883475807169447228) (103328537407828237062632049681110468455958816701489275673545881192786353621312339294425652924063727693709089608394355698565) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G013082P00LogH1 = N3.frac (24455455644998277991247234592701994265944196095157527607227030392559322383147877877840664507867263) (73118035190240132898034509172329882776521905343715434256311711603407337432370901763804591961611485) := rfl
  have hInt19 : (1413174425967351918832329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (73118035190240132898034509172329882776521905343715434256311711603407337432370901763804591961611485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (103328537407828237062632049681110468455958816701489275673545881192786353621312339294425652924063727693709089608394355698565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7967080518644832217801 : Int) * (24455455644998277991247234592701994265944196095157527607227030392559322383147877877840664507867263 : Int) * (103328537407828237062632049681110468455958816701489275673545881192786353621312339294425652924063727693709089608394355698565 : Int) = (194838584243848570428512241774813605044471869476485593313930102406981360361808048854370528868518029824793867412813748663 : Int) * 1413174425967351918832329 * 73118035190240132898034509172329882776521905343715434256311711603407337432370901763804591961611485 := rfl
  have hBridge23 : ((q11EdgeS000G013082P00LogY ^ 2) * q11EdgeS000G013082P00LogH1) = N3.frac (194838584243848570428512241774813605044471869476485593313930102406981360361808048854370528868518029824793867412813748663) (103328537407828237062632049681110468455958816701489275673545881192786353621312339294425652924063727693709089608394355698565) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (103328537407828237062632049681110468455958816701489275673545881192786353621312339294425652924063727693709089608394355698565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (103328537407828237062632049681110468455958816701489275673545881192786353621312339294425652924063727693709089608394355698565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 103328537407828237062632049681110468455958816701489275673545881192786353621312339294425652924063727693709089608394355698565 + (194838584243848570428512241774813605044471869476485593313930102406981360361808048854370528868518029824793867412813748663 : Int) * 1) * (103328537407828237062632049681110468455958816701489275673545881192786353621312339294425652924063727693709089608394355698565 : Int) = (103523375992072085633060561922885282061003288570965761266859811295193334981674147343280023452932245723533883475807169447228 : Int) * 1 * 103328537407828237062632049681110468455958816701489275673545881192786353621312339294425652924063727693709089608394355698565 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G013082P00LogY ^ 2) * q11EdgeS000G013082P00LogH1)) = N3.frac (103523375992072085633060561922885282061003288570965761266859811295193334981674147343280023452932245723533883475807169447228) (103328537407828237062632049681110468455958816701489275673545881192786353621312339294425652924063727693709089608394355698565) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (103328537407828237062632049681110468455958816701489275673545881192786353621312339294425652924063727693709089608394355698565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (103328537407828237062632049681110468455958816701489275673545881192786353621312339294425652924063727693709089608394355698565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (103523375992072085633060561922885282061003288570965761266859811295193334981674147343280023452932245723533883475807169447228 : Int) * 103328537407828237062632049681110468455958816701489275673545881192786353621312339294425652924063727693709089608394355698565 = (103523375992072085633060561922885282061003288570965761266859811295193334981674147343280023452932245723533883475807169447228 : Int) * 103328537407828237062632049681110468455958816701489275673545881192786353621312339294425652924063727693709089608394355698565 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G013082P00LogY ^ 2) * q11EdgeS000G013082P00LogH1)) = q11EdgeS000G013082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G013082P00LogY ^ 2) 0 5 q11EdgeS000G013082P00LogH1 q11EdgeS000G013082P00LogH0 q11EdgeS000G013082P00LogH1_exact hBridge32
theorem q11EdgeS000G013082P00LogP0_exact : (q11EdgeS000G013082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G013082P00LogP0 := by
  have hBridge1 : q11EdgeS000G013082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G013082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G013082P00LogP1_exact : (q11EdgeS000G013082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G013082P00LogP1 := by
  have hBridge1 : q11EdgeS000G013082P00LogP1 = N3.frac (7967080518644832217801) (1413174425967351918832329) := rfl
  have hBridge2 : q11EdgeS000G013082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G013082P00LogY = N3.frac (89258503901) (1188770131677) := rfl
  have hInt4 : (1188770131677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1188770131677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1413174425967351918832329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (89258503901 : Int) * (89258503901 : Int) * (1413174425967351918832329 : Int) = (7967080518644832217801 : Int) * 1188770131677 * 1188770131677 := rfl
  have hBridge8 : (q11EdgeS000G013082P00LogY * q11EdgeS000G013082P00LogY) = N3.frac (7967080518644832217801) (1413174425967351918832329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082P00LogY ^ 2) = (q11EdgeS000G013082P00LogY * q11EdgeS000G013082P00LogY) := pow_two q11EdgeS000G013082P00LogY
  have hBridge10 : (q11EdgeS000G013082P00LogY ^ 2) = N3.frac (7967080518644832217801) (1413174425967351918832329) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1413174425967351918832329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1413174425967351918832329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (7967080518644832217801 : Int) * (1413174425967351918832329 : Int) = (7967080518644832217801 : Int) * 1 * 1413174425967351918832329 := rfl
  have hBridge15 : (q11EdgeS000G013082P00LogP0 * (q11EdgeS000G013082P00LogY ^ 2)) = N3.frac (7967080518644832217801) (1413174425967351918832329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1413174425967351918832329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1413174425967351918832329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7967080518644832217801 : Int) * 1413174425967351918832329 = (7967080518644832217801 : Int) * 1413174425967351918832329 := rfl
  have hBridge19 : (q11EdgeS000G013082P00LogP0 * (q11EdgeS000G013082P00LogY ^ 2)) = q11EdgeS000G013082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082P00LogY ^ 2) 0 q11EdgeS000G013082P00LogP0 q11EdgeS000G013082P00LogP1 q11EdgeS000G013082P00LogP0_exact hBridge19
theorem q11EdgeS000G013082P00LogP2_exact : (q11EdgeS000G013082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G013082P00LogP2 := by
  have hBridge1 : q11EdgeS000G013082P00LogP2 = N3.frac (63474371990570008724057968390950156301275601) (1997061958208154609272816146840238833806815564241) := rfl
  have hBridge2 : q11EdgeS000G013082P00LogP1 = N3.frac (7967080518644832217801) (1413174425967351918832329) := rfl
  have hBridge3 : q11EdgeS000G013082P00LogY = N3.frac (89258503901) (1188770131677) := rfl
  have hInt4 : (1188770131677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1188770131677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1413174425967351918832329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (89258503901 : Int) * (89258503901 : Int) * (1413174425967351918832329 : Int) = (7967080518644832217801 : Int) * 1188770131677 * 1188770131677 := rfl
  have hBridge8 : (q11EdgeS000G013082P00LogY * q11EdgeS000G013082P00LogY) = N3.frac (7967080518644832217801) (1413174425967351918832329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082P00LogY ^ 2) = (q11EdgeS000G013082P00LogY * q11EdgeS000G013082P00LogY) := pow_two q11EdgeS000G013082P00LogY
  have hBridge10 : (q11EdgeS000G013082P00LogY ^ 2) = N3.frac (7967080518644832217801) (1413174425967351918832329) := hBridge9.trans hBridge8
  have hInt11 : (1413174425967351918832329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1413174425967351918832329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1997061958208154609272816146840238833806815564241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7967080518644832217801 : Int) * (7967080518644832217801 : Int) * (1997061958208154609272816146840238833806815564241 : Int) = (63474371990570008724057968390950156301275601 : Int) * 1413174425967351918832329 * 1413174425967351918832329 := rfl
  have hBridge15 : (q11EdgeS000G013082P00LogP1 * (q11EdgeS000G013082P00LogY ^ 2)) = N3.frac (63474371990570008724057968390950156301275601) (1997061958208154609272816146840238833806815564241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1997061958208154609272816146840238833806815564241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1997061958208154609272816146840238833806815564241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63474371990570008724057968390950156301275601 : Int) * 1997061958208154609272816146840238833806815564241 = (63474371990570008724057968390950156301275601 : Int) * 1997061958208154609272816146840238833806815564241 := rfl
  have hBridge19 : (q11EdgeS000G013082P00LogP1 * (q11EdgeS000G013082P00LogY ^ 2)) = q11EdgeS000G013082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082P00LogY ^ 2) 1 q11EdgeS000G013082P00LogP1 q11EdgeS000G013082P00LogP2 q11EdgeS000G013082P00LogP1_exact hBridge19
theorem q11EdgeS000G013082P00LogP3_exact : (q11EdgeS000G013082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G013082P00LogP3 := by
  have hBridge1 : q11EdgeS000G013082P00LogP3 = N3.frac (505705432519285516284737211653889015758970523981240458918159173401) (2822196886412044637569918413575704483516325612221821162269376556007147289) := rfl
  have hBridge2 : q11EdgeS000G013082P00LogP2 = N3.frac (63474371990570008724057968390950156301275601) (1997061958208154609272816146840238833806815564241) := rfl
  have hBridge3 : q11EdgeS000G013082P00LogY = N3.frac (89258503901) (1188770131677) := rfl
  have hInt4 : (1188770131677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1188770131677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1413174425967351918832329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (89258503901 : Int) * (89258503901 : Int) * (1413174425967351918832329 : Int) = (7967080518644832217801 : Int) * 1188770131677 * 1188770131677 := rfl
  have hBridge8 : (q11EdgeS000G013082P00LogY * q11EdgeS000G013082P00LogY) = N3.frac (7967080518644832217801) (1413174425967351918832329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082P00LogY ^ 2) = (q11EdgeS000G013082P00LogY * q11EdgeS000G013082P00LogY) := pow_two q11EdgeS000G013082P00LogY
  have hBridge10 : (q11EdgeS000G013082P00LogY ^ 2) = N3.frac (7967080518644832217801) (1413174425967351918832329) := hBridge9.trans hBridge8
  have hInt11 : (1997061958208154609272816146840238833806815564241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1413174425967351918832329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2822196886412044637569918413575704483516325612221821162269376556007147289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (63474371990570008724057968390950156301275601 : Int) * (7967080518644832217801 : Int) * (2822196886412044637569918413575704483516325612221821162269376556007147289 : Int) = (505705432519285516284737211653889015758970523981240458918159173401 : Int) * 1997061958208154609272816146840238833806815564241 * 1413174425967351918832329 := rfl
  have hBridge15 : (q11EdgeS000G013082P00LogP2 * (q11EdgeS000G013082P00LogY ^ 2)) = N3.frac (505705432519285516284737211653889015758970523981240458918159173401) (2822196886412044637569918413575704483516325612221821162269376556007147289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2822196886412044637569918413575704483516325612221821162269376556007147289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2822196886412044637569918413575704483516325612221821162269376556007147289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (505705432519285516284737211653889015758970523981240458918159173401 : Int) * 2822196886412044637569918413575704483516325612221821162269376556007147289 = (505705432519285516284737211653889015758970523981240458918159173401 : Int) * 2822196886412044637569918413575704483516325612221821162269376556007147289 := rfl
  have hBridge19 : (q11EdgeS000G013082P00LogP2 * (q11EdgeS000G013082P00LogY ^ 2)) = q11EdgeS000G013082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082P00LogY ^ 2) 2 q11EdgeS000G013082P00LogP2 q11EdgeS000G013082P00LogP3 q11EdgeS000G013082P00LogP2_exact hBridge19
theorem q11EdgeS000G013082P00LogP4_exact : (q11EdgeS000G013082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G013082P00LogP4 := by
  have hBridge1 : q11EdgeS000G013082P00LogP4 = N3.frac (4028995899597258451677126405887166134384739042585762659959655648069358510654499757911201) (3988256464922189067165518682127084515083013018748114595798820632913127496311140096207523197906081) := rfl
  have hBridge2 : q11EdgeS000G013082P00LogP3 = N3.frac (505705432519285516284737211653889015758970523981240458918159173401) (2822196886412044637569918413575704483516325612221821162269376556007147289) := rfl
  have hBridge3 : q11EdgeS000G013082P00LogY = N3.frac (89258503901) (1188770131677) := rfl
  have hInt4 : (1188770131677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1188770131677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1413174425967351918832329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (89258503901 : Int) * (89258503901 : Int) * (1413174425967351918832329 : Int) = (7967080518644832217801 : Int) * 1188770131677 * 1188770131677 := rfl
  have hBridge8 : (q11EdgeS000G013082P00LogY * q11EdgeS000G013082P00LogY) = N3.frac (7967080518644832217801) (1413174425967351918832329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082P00LogY ^ 2) = (q11EdgeS000G013082P00LogY * q11EdgeS000G013082P00LogY) := pow_two q11EdgeS000G013082P00LogY
  have hBridge10 : (q11EdgeS000G013082P00LogY ^ 2) = N3.frac (7967080518644832217801) (1413174425967351918832329) := hBridge9.trans hBridge8
  have hInt11 : (2822196886412044637569918413575704483516325612221821162269376556007147289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1413174425967351918832329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3988256464922189067165518682127084515083013018748114595798820632913127496311140096207523197906081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (505705432519285516284737211653889015758970523981240458918159173401 : Int) * (7967080518644832217801 : Int) * (3988256464922189067165518682127084515083013018748114595798820632913127496311140096207523197906081 : Int) = (4028995899597258451677126405887166134384739042585762659959655648069358510654499757911201 : Int) * 2822196886412044637569918413575704483516325612221821162269376556007147289 * 1413174425967351918832329 := rfl
  have hBridge15 : (q11EdgeS000G013082P00LogP3 * (q11EdgeS000G013082P00LogY ^ 2)) = N3.frac (4028995899597258451677126405887166134384739042585762659959655648069358510654499757911201) (3988256464922189067165518682127084515083013018748114595798820632913127496311140096207523197906081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3988256464922189067165518682127084515083013018748114595798820632913127496311140096207523197906081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3988256464922189067165518682127084515083013018748114595798820632913127496311140096207523197906081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4028995899597258451677126405887166134384739042585762659959655648069358510654499757911201 : Int) * 3988256464922189067165518682127084515083013018748114595798820632913127496311140096207523197906081 = (4028995899597258451677126405887166134384739042585762659959655648069358510654499757911201 : Int) * 3988256464922189067165518682127084515083013018748114595798820632913127496311140096207523197906081 := rfl
  have hBridge19 : (q11EdgeS000G013082P00LogP3 * (q11EdgeS000G013082P00LogY ^ 2)) = q11EdgeS000G013082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082P00LogY ^ 2) 3 q11EdgeS000G013082P00LogP3 q11EdgeS000G013082P00LogP4 q11EdgeS000G013082P00LogP3_exact hBridge19
theorem q11EdgeS000G013082P00LogP5_exact : (q11EdgeS000G013082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G013082P00LogP5 := by
  have hBridge1 : q11EdgeS000G013082P00LogP5 = N3.frac (32099334741381228218016113504661354623776865784097253313775641901490848275721780842586761228036215336049489001) (5636102040426994748870839073515116461234117274626687764011593519606528379344309416059581068585294237838677615003328492649) := rfl
  have hBridge2 : q11EdgeS000G013082P00LogP4 = N3.frac (4028995899597258451677126405887166134384739042585762659959655648069358510654499757911201) (3988256464922189067165518682127084515083013018748114595798820632913127496311140096207523197906081) := rfl
  have hBridge3 : q11EdgeS000G013082P00LogY = N3.frac (89258503901) (1188770131677) := rfl
  have hInt4 : (1188770131677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1188770131677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1413174425967351918832329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (89258503901 : Int) * (89258503901 : Int) * (1413174425967351918832329 : Int) = (7967080518644832217801 : Int) * 1188770131677 * 1188770131677 := rfl
  have hBridge8 : (q11EdgeS000G013082P00LogY * q11EdgeS000G013082P00LogY) = N3.frac (7967080518644832217801) (1413174425967351918832329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082P00LogY ^ 2) = (q11EdgeS000G013082P00LogY * q11EdgeS000G013082P00LogY) := pow_two q11EdgeS000G013082P00LogY
  have hBridge10 : (q11EdgeS000G013082P00LogY ^ 2) = N3.frac (7967080518644832217801) (1413174425967351918832329) := hBridge9.trans hBridge8
  have hInt11 : (3988256464922189067165518682127084515083013018748114595798820632913127496311140096207523197906081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1413174425967351918832329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5636102040426994748870839073515116461234117274626687764011593519606528379344309416059581068585294237838677615003328492649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4028995899597258451677126405887166134384739042585762659959655648069358510654499757911201 : Int) * (7967080518644832217801 : Int) * (5636102040426994748870839073515116461234117274626687764011593519606528379344309416059581068585294237838677615003328492649 : Int) = (32099334741381228218016113504661354623776865784097253313775641901490848275721780842586761228036215336049489001 : Int) * 3988256464922189067165518682127084515083013018748114595798820632913127496311140096207523197906081 * 1413174425967351918832329 := rfl
  have hBridge15 : (q11EdgeS000G013082P00LogP4 * (q11EdgeS000G013082P00LogY ^ 2)) = N3.frac (32099334741381228218016113504661354623776865784097253313775641901490848275721780842586761228036215336049489001) (5636102040426994748870839073515116461234117274626687764011593519606528379344309416059581068585294237838677615003328492649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5636102040426994748870839073515116461234117274626687764011593519606528379344309416059581068585294237838677615003328492649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5636102040426994748870839073515116461234117274626687764011593519606528379344309416059581068585294237838677615003328492649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (32099334741381228218016113504661354623776865784097253313775641901490848275721780842586761228036215336049489001 : Int) * 5636102040426994748870839073515116461234117274626687764011593519606528379344309416059581068585294237838677615003328492649 = (32099334741381228218016113504661354623776865784097253313775641901490848275721780842586761228036215336049489001 : Int) * 5636102040426994748870839073515116461234117274626687764011593519606528379344309416059581068585294237838677615003328492649 := rfl
  have hBridge19 : (q11EdgeS000G013082P00LogP4 * (q11EdgeS000G013082P00LogY ^ 2)) = q11EdgeS000G013082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082P00LogY ^ 2) 4 q11EdgeS000G013082P00LogP4 q11EdgeS000G013082P00LogP5 q11EdgeS000G013082P00LogP4_exact hBridge19
theorem q11EdgeS000G013082P00LogP6_exact : (q11EdgeS000G013082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G013082P00LogP6 := by
  have hBridge1 : q11EdgeS000G013082P00LogP6 = N3.frac (255737984479517636957889580674916834226147215021089003424009002307306656165067621001177082789371582314728937938813583016407585906801) (7964795265673839182255425491484952058279665995941095932271210104980184734085827791722815697800874208945415460144822448828531396191164451740049521) := rfl
  have hBridge2 : q11EdgeS000G013082P00LogP5 = N3.frac (32099334741381228218016113504661354623776865784097253313775641901490848275721780842586761228036215336049489001) (5636102040426994748870839073515116461234117274626687764011593519606528379344309416059581068585294237838677615003328492649) := rfl
  have hBridge3 : q11EdgeS000G013082P00LogY = N3.frac (89258503901) (1188770131677) := rfl
  have hInt4 : (1188770131677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1188770131677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1413174425967351918832329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (89258503901 : Int) * (89258503901 : Int) * (1413174425967351918832329 : Int) = (7967080518644832217801 : Int) * 1188770131677 * 1188770131677 := rfl
  have hBridge8 : (q11EdgeS000G013082P00LogY * q11EdgeS000G013082P00LogY) = N3.frac (7967080518644832217801) (1413174425967351918832329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082P00LogY ^ 2) = (q11EdgeS000G013082P00LogY * q11EdgeS000G013082P00LogY) := pow_two q11EdgeS000G013082P00LogY
  have hBridge10 : (q11EdgeS000G013082P00LogY ^ 2) = N3.frac (7967080518644832217801) (1413174425967351918832329) := hBridge9.trans hBridge8
  have hInt11 : (5636102040426994748870839073515116461234117274626687764011593519606528379344309416059581068585294237838677615003328492649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1413174425967351918832329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7964795265673839182255425491484952058279665995941095932271210104980184734085827791722815697800874208945415460144822448828531396191164451740049521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32099334741381228218016113504661354623776865784097253313775641901490848275721780842586761228036215336049489001 : Int) * (7967080518644832217801 : Int) * (7964795265673839182255425491484952058279665995941095932271210104980184734085827791722815697800874208945415460144822448828531396191164451740049521 : Int) = (255737984479517636957889580674916834226147215021089003424009002307306656165067621001177082789371582314728937938813583016407585906801 : Int) * 5636102040426994748870839073515116461234117274626687764011593519606528379344309416059581068585294237838677615003328492649 * 1413174425967351918832329 := rfl
  have hBridge15 : (q11EdgeS000G013082P00LogP5 * (q11EdgeS000G013082P00LogY ^ 2)) = N3.frac (255737984479517636957889580674916834226147215021089003424009002307306656165067621001177082789371582314728937938813583016407585906801) (7964795265673839182255425491484952058279665995941095932271210104980184734085827791722815697800874208945415460144822448828531396191164451740049521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7964795265673839182255425491484952058279665995941095932271210104980184734085827791722815697800874208945415460144822448828531396191164451740049521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7964795265673839182255425491484952058279665995941095932271210104980184734085827791722815697800874208945415460144822448828531396191164451740049521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (255737984479517636957889580674916834226147215021089003424009002307306656165067621001177082789371582314728937938813583016407585906801 : Int) * 7964795265673839182255425491484952058279665995941095932271210104980184734085827791722815697800874208945415460144822448828531396191164451740049521 = (255737984479517636957889580674916834226147215021089003424009002307306656165067621001177082789371582314728937938813583016407585906801 : Int) * 7964795265673839182255425491484952058279665995941095932271210104980184734085827791722815697800874208945415460144822448828531396191164451740049521 := rfl
  have hBridge19 : (q11EdgeS000G013082P00LogP5 * (q11EdgeS000G013082P00LogY ^ 2)) = q11EdgeS000G013082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082P00LogY ^ 2) 5 q11EdgeS000G013082P00LogP5 q11EdgeS000G013082P00LogP6 q11EdgeS000G013082P00LogP5_exact hBridge19
def q11EdgeS000G013082P00LogPositive : QI := ⟨((1689671214043 : Rat) / 1099511627776), ((1689671214045 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G013082P00LogPositive_exact : logPos q11EdgeS000G013082P00LogArgument q11EdgeS000G013082P00LogK = q11EdgeS000G013082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G013082P00LogArgument q11EdgeS000G013082P00LogK q11EdgeS000G013082P00LogDown q11EdgeS000G013082P00LogUp q11EdgeS000G013082P00LogY q11EdgeS000G013082P00LogH0 q11EdgeS000G013082P00LogP6 q11EdgeS000G013082P00LogPositive
    q11EdgeS000G013082P00LogDown_exact q11EdgeS000G013082P00LogUp_exact q11EdgeS000G013082P00LogY_exact q11EdgeS000G013082P00LogH0_exact q11EdgeS000G013082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G013082P00LogDown = N3.frac (639014317789) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G013082P00LogUp = N3.frac (1278028635579) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G013082P00LogY = N3.frac (89258503901) (1188770131677) := rfl
  have hBridge7 : q11EdgeS000G013082P00LogH0 = N3.frac (103523375992072085633060561922885282061003288570965761266859811295193334981674147343280023452932245723533883475807169447228) (103328537407828237062632049681110468455958816701489275673545881192786353621312339294425652924063727693709089608394355698565) := rfl
  have hBridge8 : q11EdgeS000G013082P00LogP6 = N3.frac (255737984479517636957889580674916834226147215021089003424009002307306656165067621001177082789371582314728937938813583016407585906801) (7964795265673839182255425491484952058279665995941095932271210104980184734085827791722815697800874208945415460144822448828531396191164451740049521) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (639014317789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 639014317788 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G013082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1188770131677 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1188770131676 rfl
  have hInt15 : (0 : Int) * 1188770131677 ≤ (89258503901 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 89258503901 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G013082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1188770131677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (103328537407828237062632049681110468455958816701489275673545881192786353621312339294425652924063727693709089608394355698565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (122833879020295793623543873395614097445973317405518513044444490051049631416936155376579284698625937652390025978302750588326690369943505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (89258503901 : Int) * (103523375992072085633060561922885282061003288570965761266859811295193334981674147343280023452932245723533883475807169447228 : Int) * (122833879020295793623543873395614097445973317405518513044444490051049631416936155376579284698625937652390025978302750588326690369943505 : Int) = (9240341659833056000551742220963108010017547352885376117375441168512138153010961644151008759508924344802739705731013673229168451636428 : Int) * 1188770131677 * 103328537407828237062632049681110468455958816701489275673545881192786353621312339294425652924063727693709089608394355698565 := rfl
  have hBridge21 : (q11EdgeS000G013082P00LogY * q11EdgeS000G013082P00LogH0) = N3.frac (9240341659833056000551742220963108010017547352885376117375441168512138153010961644151008759508924344802739705731013673229168451636428) (122833879020295793623543873395614097445973317405518513044444490051049631416936155376579284698625937652390025978302750588326690369943505) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (122833879020295793623543873395614097445973317405518513044444490051049631416936155376579284698625937652390025978302750588326690369943505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (122833879020295793623543873395614097445973317405518513044444490051049631416936155376579284698625937652390025978302750588326690369943505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (9240341659833056000551742220963108010017547352885376117375441168512138153010961644151008759508924344802739705731013673229168451636428 : Int) * (122833879020295793623543873395614097445973317405518513044444490051049631416936155376579284698625937652390025978302750588326690369943505 : Int) = (18480683319666112001103484441926216020035094705770752234750882337024276306021923288302017519017848689605479411462027346458336903272856 : Int) * 1 * 122833879020295793623543873395614097445973317405518513044444490051049631416936155376579284698625937652390025978302750588326690369943505 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G013082P00LogY * q11EdgeS000G013082P00LogH0)) = N3.frac (18480683319666112001103484441926216020035094705770752234750882337024276306021923288302017519017848689605479411462027346458336903272856) (122833879020295793623543873395614097445973317405518513044444490051049631416936155376579284698625937652390025978302750588326690369943505) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1188770131677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (7964795265673839182255425491484952058279665995941095932271210104980184734085827791722815697800874208945415460144822448828531396191164451740049521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9468310716755436002823904163360228900585150724086475958941735510173427199814994734185877747759947872693754747861832127983678862244699221558980180853670776717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (89258503901 : Int) * (255737984479517636957889580674916834226147215021089003424009002307306656165067621001177082789371582314728937938813583016407585906801 : Int) * (9468310716755436002823904163360228900585150724086475958941735510173427199814994734185877747759947872693754747861832127983678862244699221558980180853670776717 : Int) = (22826789885298902453004088909399318460625131508160158609390109889505849170112953949062354169746923341377775516769179098981803853668189680930701 : Int) * 1188770131677 * 7964795265673839182255425491484952058279665995941095932271210104980184734085827791722815697800874208945415460144822448828531396191164451740049521 := rfl
  have hBridge31 : (q11EdgeS000G013082P00LogY * q11EdgeS000G013082P00LogP6) = N3.frac (22826789885298902453004088909399318460625131508160158609390109889505849170112953949062354169746923341377775516769179098981803853668189680930701) (9468310716755436002823904163360228900585150724086475958941735510173427199814994734185877747759947872693754747861832127983678862244699221558980180853670776717) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1188770131677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1188770131677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1413174425967351918832329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (89258503901 : Int) * (89258503901 : Int) * (1413174425967351918832329 : Int) = (7967080518644832217801 : Int) * 1188770131677 * 1188770131677 := rfl
  have hBridge36 : (q11EdgeS000G013082P00LogY * q11EdgeS000G013082P00LogY) = N3.frac (7967080518644832217801) (1413174425967351918832329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G013082P00LogY ^ 2) = (q11EdgeS000G013082P00LogY * q11EdgeS000G013082P00LogY) := pow_two q11EdgeS000G013082P00LogY
  have hBridge38 : (q11EdgeS000G013082P00LogY ^ 2) = N3.frac (7967080518644832217801) (1413174425967351918832329) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1413174425967351918832329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1413174425967351918832329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1413174425967351918832329 - (7967080518644832217801 : Int) * 1) * (1413174425967351918832329 : Int) = (1405207345448707086614528 : Int) * 1 * 1413174425967351918832329 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G013082P00LogY ^ 2)) = N3.frac (1405207345448707086614528) (1413174425967351918832329) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (9468310716755436002823904163360228900585150724086475958941735510173427199814994734185877747759947872693754747861832127983678862244699221558980180853670776717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1413174425967351918832329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9414931040142408287190890958912496713000847776426197881396041380199192187110561701879419257589655136708756472622762479977610957857418255991403354154749394944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1405207345448707086614528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (22826789885298902453004088909399318460625131508160158609390109889505849170112953949062354169746923341377775516769179098981803853668189680930701 : Int) * 1413174425967351918832329 * (9414931040142408287190890958912496713000847776426197881396041380199192187110561701879419257589655136708756472622762479977610957857418255991403354154749394944 : Int) = (22826789885298902453004088909399318460625131508160158609390109889505849170112953949062354169746923341377775516769179098981803853668189680930701 : Int) * 9468310716755436002823904163360228900585150724086475958941735510173427199814994734185877747759947872693754747861832127983678862244699221558980180853670776717 * (1405207345448707086614528 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G013082P00LogY * q11EdgeS000G013082P00LogP6) / ((1 : Rat) - (q11EdgeS000G013082P00LogY ^ 2))) = N3.frac (22826789885298902453004088909399318460625131508160158609390109889505849170112953949062354169746923341377775516769179098981803853668189680930701) (9414931040142408287190890958912496713000847776426197881396041380199192187110561701879419257589655136708756472622762479977610957857418255991403354154749394944) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (9414931040142408287190890958912496713000847776426197881396041380199192187110561701879419257589655136708756472622762479977610957857418255991403354154749394944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4707465520071204143595445479456248356500423888213098940698020690099596093555280850939709628794827568354378236311381239988805478928709127995701677077374697472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (22826789885298902453004088909399318460625131508160158609390109889505849170112953949062354169746923341377775516769179098981803853668189680930701 : Int) * (4707465520071204143595445479456248356500423888213098940698020690099596093555280850939709628794827568354378236311381239988805478928709127995701677077374697472 : Int) = (22826789885298902453004088909399318460625131508160158609390109889505849170112953949062354169746923341377775516769179098981803853668189680930701 : Int) * 1 * 9414931040142408287190890958912496713000847776426197881396041380199192187110561701879419257589655136708756472622762479977610957857418255991403354154749394944 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G013082P00LogY * q11EdgeS000G013082P00LogP6) / ((1 : Rat) - (q11EdgeS000G013082P00LogY ^ 2)))) = N3.frac (22826789885298902453004088909399318460625131508160158609390109889505849170112953949062354169746923341377775516769179098981803853668189680930701) (4707465520071204143595445479456248356500423888213098940698020690099596093555280850939709628794827568354378236311381239988805478928709127995701677077374697472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS000G013082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G013082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G013082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G013082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1278028635579 : Int) * 549755813888 - (639014317789 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS000G013082P00LogUp - q11EdgeS000G013082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1278028635578 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (639014317789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1278028635578 : Int) = (1 : Int) * 1099511627776 * (639014317789 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G013082P00LogUp - q11EdgeS000G013082P00LogDown) / q11EdgeS000G013082P00LogDown) = N3.frac (1) (1278028635578) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (122833879020295793623543873395614097445973317405518513044444490051049631416936155376579284698625937652390025978302750588326690369943505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (4707465520071204143595445479456248356500423888213098940698020690099596093555280850939709628794827568354378236311381239988805478928709127995701677077374697472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (258910603603916227897749501370093659607523313851720441738391137955477785145540446801684029583715516259490802997125968199384301341079002039763592239255608360960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((18480683319666112001103484441926216020035094705770752234750882337024276306021923288302017519017848689605479411462027346458336903272856 : Int) * 4707465520071204143595445479456248356500423888213098940698020690099596093555280850939709628794827568354378236311381239988805478928709127995701677077374697472 - (22826789885298902453004088909399318460625131508160158609390109889505849170112953949062354169746923341377775516769179098981803853668189680930701 : Int) * 122833879020295793623543873395614097445973317405518513044444490051049631416936155376579284698625937652390025978302750588326690369943505) * (258910603603916227897749501370093659607523313851720441738391137955477785145540446801684029583715516259490802997125968199384301341079002039763592239255608360960 : Int) = (38953787924558070180390832676745826470520712451690925969718529797048819074791323411929659062491503782708697185208491759911745837667767956436292158295665289397 : Int) * 122833879020295793623543873395614097445973317405518513044444490051049631416936155376579284698625937652390025978302750588326690369943505 * 4707465520071204143595445479456248356500423888213098940698020690099596093555280850939709628794827568354378236311381239988805478928709127995701677077374697472 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G013082P00LogY * q11EdgeS000G013082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G013082P00LogY * q11EdgeS000G013082P00LogP6) / ((1 : Rat) - (q11EdgeS000G013082P00LogY ^ 2))))) = N3.frac (38953787924558070180390832676745826470520712451690925969718529797048819074791323411929659062491503782708697185208491759911745837667767956436292158295665289397) (258910603603916227897749501370093659607523313851720441738391137955477785145540446801684029583715516259490802997125968199384301341079002039763592239255608360960) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G013082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (258910603603916227897749501370093659607523313851720441738391137955477785145540446801684029583715516259490802997125968199384301341079002039763592239255608360960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (24691639290229437627577734124192586861374217400714916395033944888637331499628109626930621107455779672574119853699299640596799978359127239204749320912896000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((38953787924558070180390832676745826470520712451690925969718529797048819074791323411929659062491503782708697185208491759911745837667767956436292158295665289397 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 258910603603916227897749501370093659607523313851720441738391137955477785145540446801684029583715516259490802997125968199384301341079002039763592239255608360960) * (24691639290229437627577734124192586861374217400714916395033944888637331499628109626930621107455779672574119853699299640596799978359127239204749320912896000000000000000000000 : Int) = (37944803021890103046435340710184536306520387204289425292953907912510328097138147956062626981790948465497114826664377401203207083664504501841998625994633040089368364378036389 : Int) * 258910603603916227897749501370093659607523313851720441738391137955477785145540446801684029583715516259490802997125968199384301341079002039763592239255608360960 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G013082P00LogY * q11EdgeS000G013082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G013082P00LogY * q11EdgeS000G013082P00LogP6) / ((1 : Rat) - (q11EdgeS000G013082P00LogY ^ 2))))) + ((q11EdgeS000G013082P00LogK : Rat) * L2.lo)) = N3.frac (37944803021890103046435340710184536306520387204289425292953907912510328097138147956062626981790948465497114826664377401203207083664504501841998625994633040089368364378036389) (24691639290229437627577734124192586861374217400714916395033944888637331499628109626930621107455779672574119853699299640596799978359127239204749320912896000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (122833879020295793623543873395614097445973317405518513044444490051049631416936155376579284698625937652390025978302750588326690369943505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (4707465520071204143595445479456248356500423888213098940698020690099596093555280850939709628794827568354378236311381239988805478928709127995701677077374697472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (258910603603916227897749501370093659607523313851720441738391137955477785145540446801684029583715516259490802997125968199384301341079002039763592239255608360960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((18480683319666112001103484441926216020035094705770752234750882337024276306021923288302017519017848689605479411462027346458336903272856 : Int) * 4707465520071204143595445479456248356500423888213098940698020690099596093555280850939709628794827568354378236311381239988805478928709127995701677077374697472 + (22826789885298902453004088909399318460625131508160158609390109889505849170112953949062354169746923341377775516769179098981803853668189680930701 : Int) * 122833879020295793623543873395614097445973317405518513044444490051049631416936155376579284698625937652390025978302750588326690369943505) * (258910603603916227897749501370093659607523313851720441738391137955477785145540446801684029583715516259490802997125968199384301341079002039763592239255608360960 : Int) = (38953787924560581127278215556015656920300746376721594734184427414495851986879169055338371487425900641667369346776043315218590447368655954860195659160567666507 : Int) * 122833879020295793623543873395614097445973317405518513044444490051049631416936155376579284698625937652390025978302750588326690369943505 * 4707465520071204143595445479456248356500423888213098940698020690099596093555280850939709628794827568354378236311381239988805478928709127995701677077374697472 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G013082P00LogY * q11EdgeS000G013082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G013082P00LogY * q11EdgeS000G013082P00LogP6) / ((1 : Rat) - (q11EdgeS000G013082P00LogY ^ 2))))) = N3.frac (38953787924560581127278215556015656920300746376721594734184427414495851986879169055338371487425900641667369346776043315218590447368655954860195659160567666507) (258910603603916227897749501370093659607523313851720441738391137955477785145540446801684029583715516259490802997125968199384301341079002039763592239255608360960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (258910603603916227897749501370093659607523313851720441738391137955477785145540446801684029583715516259490802997125968199384301341079002039763592239255608360960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1278028635578 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (258910603603916227897749501370093659607523313851720441738391137955477785145540446801684029583715516259490802997125968199384301341079002039763592239255608360960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((38953787924560581127278215556015656920300746376721594734184427414495851986879169055338371487425900641667369346776043315218590447368655954860195659160567666507 : Int) * 1278028635578 + (1 : Int) * 258910603603916227897749501370093659607523313851720441738391137955477785145540446801684029583715516259490802997125968199384301341079002039763592239255608360960) * (258910603603916227897749501370093659607523313851720441738391137955477785145540446801684029583715516259490802997125968199384301341079002039763592239255608360960 : Int) = (38953787924763167044679684082297699648693191951774527543840233974540052362913724781703271939725055557045931248224113783498936323604319786349280649372130858827 : Int) * 258910603603916227897749501370093659607523313851720441738391137955477785145540446801684029583715516259490802997125968199384301341079002039763592239255608360960 * 1278028635578 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G013082P00LogY * q11EdgeS000G013082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G013082P00LogY * q11EdgeS000G013082P00LogP6) / ((1 : Rat) - (q11EdgeS000G013082P00LogY ^ 2))))) + ((q11EdgeS000G013082P00LogUp - q11EdgeS000G013082P00LogDown) / q11EdgeS000G013082P00LogDown)) = N3.frac (38953787924763167044679684082297699648693191951774527543840233974540052362913724781703271939725055557045931248224113783498936323604319786349280649372130858827) (258910603603916227897749501370093659607523313851720441738391137955477785145540446801684029583715516259490802997125968199384301341079002039763592239255608360960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G013082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (258910603603916227897749501370093659607523313851720441738391137955477785145540446801684029583715516259490802997125968199384301341079002039763592239255608360960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (24691639290229437627577734124192586861374217400714916395033944888637331499628109626930621107455779672574119853699299640596799978359127239204749320912896000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((38953787924763167044679684082297699648693191951774527543840233974540052362913724781703271939725055557045931248224113783498936323604319786349280649372130858827 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 258910603603916227897749501370093659607523313851720441738391137955477785145540446801684029583715516259490802997125968199384301341079002039763592239255608360960) * (24691639290229437627577734124192586861374217400714916395033944888637331499628109626930621107455779672574119853699299640596799978359127239204749320912896000000000000000000000 : Int) = (37944803021909662607669497567938261895697326072127692513769256614482781612343453403229505533991707653952753914549571517424269943383857583193446407915888492580129852765955931 : Int) * 258910603603916227897749501370093659607523313851720441738391137955477785145540446801684029583715516259490802997125968199384301341079002039763592239255608360960 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G013082P00LogY * q11EdgeS000G013082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G013082P00LogY * q11EdgeS000G013082P00LogP6) / ((1 : Rat) - (q11EdgeS000G013082P00LogY ^ 2))))) + ((q11EdgeS000G013082P00LogUp - q11EdgeS000G013082P00LogDown) / q11EdgeS000G013082P00LogDown)) + ((q11EdgeS000G013082P00LogK : Rat) * L2.hi)) = N3.frac (37944803021909662607669497567938261895697326072127692513769256614482781612343453403229505533991707653952753914549571517424269943383857583193446407915888492580129852765955931) (24691639290229437627577734124192586861374217400714916395033944888637331499628109626930621107455779672574119853699299640596799978359127239204749320912896000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (24691639290229437627577734124192586861374217400714916395033944888637331499628109626930621107455779672574119853699299640596799978359127239204749320912896000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1689671214043 : Int) * 24691639290229437627577734124192586861374217400714916395033944888637331499628109626930621107455779672574119853699299640596799978359127239204749320912896000000000000000000000 ≤ (37944803021890103046435340710184536306520387204289425292953907912510328097138147956062626981790948465497114826664377401203207083664504501841998625994633040089368364378036389 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4258256564082263608601796527096958713079251943046316045242689587719909971387946180815260746227971995048516444498253016670514575776248710141607573454346828973483891951140864 rfl
  have hInt114 : (37944803021890103046435340710184536306520387204289425292953907912510328097138147956062626981790948465497114826664377401203207083664504501841998625994633040089368364378036389 : Int) * 1099511627776 < ((1689671214043 : Int)+1) * 24691639290229437627577734124192586861374217400714916395033944888637331499628109626930621107455779672574119853699299640596799978359127239204749320912896000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20433382726147174018975937597095628148294965457668600349791255300917421528240163446115360361227807677525603409201046623926285402582878529063141747458549171026516108048859135 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G013082P00LogY * q11EdgeS000G013082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G013082P00LogY * q11EdgeS000G013082P00LogP6) / ((1 : Rat) - (q11EdgeS000G013082P00LogY ^ 2))))) + ((q11EdgeS000G013082P00LogK : Rat) * L2.lo))) = N3.frac (1689671214043) 1099511627776 := root129_rdn_cert (1689671214043 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (24691639290229437627577734124192586861374217400714916395033944888637331499628109626930621107455779672574119853699299640596799978359127239204749320912896000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1689671214045 : Int)-1) * 24691639290229437627577734124192586861374217400714916395033944888637331499628109626930621107455779672574119853699299640596799978359127239204749320912896000000000000000000000 < (37944803021909662607669497567938261895697326072127692513769256614482781612343453403229505533991707653952753914549571517424269943383857583193446407915888492580129852765955931 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1072582285004980140736171887265074509400760804279080880989811114961137517494040997043562080620673409496100726757504122917163603828822105441105474174048528147421650491539455 rfl
  have hInt118 : (37944803021909662607669497567938261895697326072127692513769256614482781612343453403229505533991707653952753914549571517424269943383857583193446407915888492580129852765955931 : Int) * 1099511627776 ≤ (1689671214045 : Int) * 24691639290229437627577734124192586861374217400714916395033944888637331499628109626930621107455779672574119853699299640596799978359127239204749320912896000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23619057005224457486841562236927512351973456596435835514044133773676193982134068629887059026835106263078019126941795517679636374530305133763643846738847471852578349508460544 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G013082P00LogY * q11EdgeS000G013082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G013082P00LogY * q11EdgeS000G013082P00LogP6) / ((1 : Rat) - (q11EdgeS000G013082P00LogY ^ 2))))) + ((q11EdgeS000G013082P00LogUp - q11EdgeS000G013082P00LogDown) / q11EdgeS000G013082P00LogDown)) + ((q11EdgeS000G013082P00LogK : Rat) * L2.hi))) = N3.frac (1689671214045) 1099511627776 := root129_rup_cert (1689671214045 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G013082P00LogPositive.lo = N3.frac (1689671214043) (1099511627776) := rfl
  have hBridge121 : q11EdgeS000G013082P00LogPositive.hi = N3.frac (1689671214045) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1689671214043 : Int) * 1099511627776 = (1689671214043 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G013082P00LogY * q11EdgeS000G013082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G013082P00LogY * q11EdgeS000G013082P00LogP6) / ((1 : Rat) - (q11EdgeS000G013082P00LogY ^ 2))))) + ((q11EdgeS000G013082P00LogK : Rat) * L2.lo))) = q11EdgeS000G013082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1689671214045 : Int) * 1099511627776 = (1689671214045 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G013082P00LogY * q11EdgeS000G013082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G013082P00LogY * q11EdgeS000G013082P00LogP6) / ((1 : Rat) - (q11EdgeS000G013082P00LogY ^ 2))))) + ((q11EdgeS000G013082P00LogUp - q11EdgeS000G013082P00LogDown) / q11EdgeS000G013082P00LogDown)) + ((q11EdgeS000G013082P00LogK : Rat) * L2.hi))) = q11EdgeS000G013082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G013082P00LogValue : QI := ⟨((1689671214043 : Rat) / 1099511627776), ((1689671214045 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G013082P00LogValue_exact : logI q11EdgeS000G013082P00LogArgument = q11EdgeS000G013082P00LogValue := by
  refine q11LogI082_exact q11EdgeS000G013082P00LogArgument q11EdgeS000G013082P00LogK q11EdgeS000G013082P00LogPositive q11EdgeS000G013082P00LogValue q11EdgeS000G013082P00LogK_exact q11EdgeS000G013082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G013082P00LogArgument = N3.frac (726630965100999908507736516499552410561) (156283508246437647231616054164025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (156283508246437647231616054164025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 156283508246437647231616054164024999999 rfl
  have hInt7 : (0 : Int) * 156283508246437647231616054164025000000 < (726630965100999908507736516499552410561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 726630965100999908507736516499552410560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G013082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G013082P00LogPositive.lo = N3.frac (1689671214043) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G013082P00LogPositive.hi = N3.frac (1689671214045) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G013082P00LogValue.lo = N3.frac (1689671214043) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G013082P00LogValue.hi = N3.frac (1689671214045) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1689671214043 : Int) * 1099511627776 = (1689671214043 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G013082P00LogPositive.lo = q11EdgeS000G013082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1689671214045 : Int) * 1099511627776 = (1689671214045 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G013082P00LogPositive.hi = q11EdgeS000G013082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G013082P00AtanMagnitude : Rat := ((8984821209582020277 : Rat) / 98801477500000000)
def q11EdgeS000G013082P00AtanReduced : Rat := ((98801477500000000 : Rat) / 8984821209582020277)
def q11EdgeS000G013082P00AtanRatio : Rat := ((98801477500000000 : Rat) / 8984821209582020277)
def q11EdgeS000G013082P00AtanDown : Rat := ((3022691571 : Rat) / 274877906944)
def q11EdgeS000G013082P00AtanUp : Rat := ((12090766285 : Rat) / 1099511627776)
def q11EdgeS000G013082P00AtanIndex : Nat := 0
theorem q11EdgeS000G013082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G013082P00AtanArgument = q11EdgeS000G013082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS000G013082P00AtanArgument = N3.frac (8984821209582020277) (98801477500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (98801477500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98801477499999999 rfl
  have hInt5 : (0 : Int) * 98801477500000000 ≤ (8984821209582020277 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8984821209582020277 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G013082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G013082P00AtanMagnitude = N3.frac (8984821209582020277) (98801477500000000) := rfl
  have hInt8 : (98801477500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (98801477500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8984821209582020277 : Int) * 98801477500000000 = (8984821209582020277 : Int) * 98801477500000000 := rfl
  have hBridge11 : q11EdgeS000G013082P00AtanArgument = q11EdgeS000G013082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G013082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS000G013082P00AtanMagnitude = q11EdgeS000G013082P00AtanReduced := by
  have hBridge1 : q11EdgeS000G013082P00AtanMagnitude = N3.frac (8984821209582020277) (98801477500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (98801477500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98801477499999999 rfl
  have hInt5 : (1 : Int) * 98801477500000000 < (8984821209582020277 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8886019732082020276 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G013082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (98801477500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8984821209582020277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8984821209582020277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 98801477500000000 * (8984821209582020277 : Int) = (98801477500000000 : Int) * 1 * (8984821209582020277 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G013082P00AtanMagnitude) = N3.frac (98801477500000000) (8984821209582020277) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G013082P00AtanReduced = N3.frac (98801477500000000) (8984821209582020277) := rfl
  have hInt14 : (8984821209582020277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (8984821209582020277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (98801477500000000 : Int) * 8984821209582020277 = (98801477500000000 : Int) * 8984821209582020277 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G013082P00AtanMagnitude) = q11EdgeS000G013082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G013082P00AtanIndex_exact : atIdx q11EdgeS000G013082P00AtanReduced = q11EdgeS000G013082P00AtanIndex := by
  have hBridge1 : q11EdgeS000G013082P00AtanReduced = N3.frac (98801477500000000) (8984821209582020277) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8984821209582020277 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8984821209582020276 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (98801477500000000 : Int) * 8 < (1 : Int) * 8984821209582020277 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8194409389582020276 rfl
  have hBridge13 : q11EdgeS000G013082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G013082P00AtanIndex]
theorem q11EdgeS000G013082P00AtanRatio_exact : (q11EdgeS000G013082P00AtanReduced - (q11EdgeS000G013082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS000G013082P00AtanReduced * ((q11EdgeS000G013082P00AtanIndex : Rat) / 4)) = q11EdgeS000G013082P00AtanRatio := by
  have hBridge1 : q11EdgeS000G013082P00AtanReduced = N3.frac (98801477500000000) (8984821209582020277) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G013082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G013082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G013082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G013082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8984821209582020277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8984821209582020277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((98801477500000000 : Int) * 1 - (0 : Int) * 8984821209582020277) * (8984821209582020277 : Int) = (98801477500000000 : Int) * 8984821209582020277 * 1 := rfl
  have hBridge16 : (q11EdgeS000G013082P00AtanReduced - ((q11EdgeS000G013082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (98801477500000000) (8984821209582020277) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8984821209582020277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (98801477500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 8984821209582020277 * 1 := rfl
  have hBridge22 : (q11EdgeS000G013082P00AtanReduced * ((q11EdgeS000G013082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G013082P00AtanReduced * ((q11EdgeS000G013082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8984821209582020277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8984821209582020277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (98801477500000000 : Int) * 1 * (8984821209582020277 : Int) = (98801477500000000 : Int) * 8984821209582020277 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G013082P00AtanReduced - ((q11EdgeS000G013082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G013082P00AtanReduced * ((q11EdgeS000G013082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (98801477500000000) (8984821209582020277) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G013082P00AtanRatio = N3.frac (98801477500000000) (8984821209582020277) := rfl
  have hInt35 : (8984821209582020277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (8984821209582020277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (98801477500000000 : Int) * 8984821209582020277 = (98801477500000000 : Int) * 8984821209582020277 := rfl
  have hBridge38 : ((q11EdgeS000G013082P00AtanReduced - ((q11EdgeS000G013082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G013082P00AtanReduced * ((q11EdgeS000G013082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G013082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G013082P00AtanDown_exact : rdn q11EdgeS000G013082P00AtanRatio = q11EdgeS000G013082P00AtanDown := by
  have hBridge1 : q11EdgeS000G013082P00AtanRatio = N3.frac (98801477500000000) (8984821209582020277) := rfl
  have hInt2 : 0 < (8984821209582020277 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (12090766284 : Int) * 8984821209582020277 ≤ (98801477500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4116450542244059332 rfl
  have hInt4 : (98801477500000000 : Int) * 1099511627776 < ((12090766284 : Int)+1) * 8984821209582020277 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4868370667337960944 rfl
  have hBridge5 : (rdn q11EdgeS000G013082P00AtanRatio) = N3.frac (12090766284) 1099511627776 := root129_rdn_cert (12090766284 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G013082P00AtanDown = N3.frac (3022691571) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12090766284 : Int) * 274877906944 = (3022691571 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G013082P00AtanRatio) = q11EdgeS000G013082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G013082P00AtanUp_exact : rup q11EdgeS000G013082P00AtanRatio = q11EdgeS000G013082P00AtanUp := by
  have hBridge1 : q11EdgeS000G013082P00AtanRatio = N3.frac (98801477500000000) (8984821209582020277) := rfl
  have hInt2 : 0 < (8984821209582020277 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((12090766285 : Int)-1) * 8984821209582020277 < (98801477500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4116450542244059331 rfl
  have hInt4 : (98801477500000000 : Int) * 1099511627776 ≤ (12090766285 : Int) * 8984821209582020277 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4868370667337960945 rfl
  have hBridge5 : (rup q11EdgeS000G013082P00AtanRatio) = N3.frac (12090766285) 1099511627776 := root129_rup_cert (12090766285 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G013082P00AtanUp = N3.frac (12090766285) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12090766285 : Int) * 1099511627776 = (12090766285 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G013082P00AtanRatio) = q11EdgeS000G013082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G013082P00AtanH0 : Rat := ((948072560820571020175523135399822629169901808111722975751481956609166505895981536555139633490118842843664764938716037 : Rat) / (385 * 2 ^ 380))
def q11EdgeS000G013082P00AtanH1 : Rat := ((12547231279406834155572461291005884422750922738257672486008816673378922780738966336161235260809 : Rat) / (1155 * 2 ^ 304))
def q11EdgeS000G013082P00AtanH2 : Rat := ((33211785701442778750124256864291237072069172641425129132839142290003637 : Rat) / (385 * 2 ^ 228))
def q11EdgeS000G013082P00AtanH3 : Rat := ((62792992762682333305040041806699638818902274295 : Rat) / (77 * 2 ^ 152))
def q11EdgeS000G013082P00AtanH4 : Rat := ((831054271006057007578127 : Rat) / (99 * 2 ^ 76))
def q11EdgeS000G013082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G013082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G013082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G013082P00AtanP1 : Rat := ((9136664333394448041 : Rat) / (1 * 2 ^ 76))
def q11EdgeS000G013082P00AtanP2 : Rat := ((83478635141122213584008432563048737681 : Rat) / (1 * 2 ^ 152))
def q11EdgeS000G013082P00AtanP3 : Rat := ((762716268294339734543787360659838890462641015338793332921 : Rat) / (1 * 2 ^ 228))
def q11EdgeS000G013082P00AtanP4 : Rat := ((6968682525024604536258442724556214289149139951547461288344133388167549257761 : Rat) / (1 * 2 ^ 304))
def q11EdgeS000G013082P00AtanP5 : Rat := ((63670513077141467384209407647702962551585797233660123520634803181175571080210934522907830496201 : Rat) / (1 * 2 ^ 380))
def q11EdgeS000G013082P00AtanP6 : Rat := ((581736105920843231797332235947391882503915477902521896777598850726454198490704799661695803330389632061719542392241 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS000G013082P00AtanH6_exact : hsum (-q11EdgeS000G013082P00AtanDown ^ 2) 6 0 = q11EdgeS000G013082P00AtanH6 := by
  have hBridge1 : q11EdgeS000G013082P00AtanDown = N3.frac (3022691571) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3022691571 : Int) * (3022691571 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (9136664333394448041 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G013082P00AtanDown * q11EdgeS000G013082P00AtanDown) = N3.frac (9136664333394448041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P00AtanDown ^ 2) = (q11EdgeS000G013082P00AtanDown * q11EdgeS000G013082P00AtanDown) := pow_two q11EdgeS000G013082P00AtanDown
  have hBridge8 : (q11EdgeS000G013082P00AtanDown ^ 2) = N3.frac (9136664333394448041) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G013082P00AtanDown ^ 2)) = N3.frac (-9136664333394448041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9136664333394448041) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G013082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G013082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G013082P00AtanH5_exact : hsum (-q11EdgeS000G013082P00AtanDown ^ 2) 5 1 = q11EdgeS000G013082P00AtanH5 := by
  have hBridge1 : q11EdgeS000G013082P00AtanDown = N3.frac (3022691571) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3022691571 : Int) * (3022691571 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (9136664333394448041 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G013082P00AtanDown * q11EdgeS000G013082P00AtanDown) = N3.frac (9136664333394448041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P00AtanDown ^ 2) = (q11EdgeS000G013082P00AtanDown * q11EdgeS000G013082P00AtanDown) := pow_two q11EdgeS000G013082P00AtanDown
  have hBridge8 : (q11EdgeS000G013082P00AtanDown ^ 2) = N3.frac (9136664333394448041) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G013082P00AtanDown ^ 2)) = N3.frac (-9136664333394448041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9136664333394448041) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G013082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G013082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-9136664333394448041 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G013082P00AtanDown ^ 2)) * q11EdgeS000G013082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G013082P00AtanDown ^ 2)) * q11EdgeS000G013082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G013082P00AtanDown ^ 2)) * q11EdgeS000G013082P00AtanH6)) = q11EdgeS000G013082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G013082P00AtanDown ^ 2) 5 0 q11EdgeS000G013082P00AtanH6 q11EdgeS000G013082P00AtanH5 q11EdgeS000G013082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b9934c43e978cbc7 : q11EdgeS000G013082P00AtanH4 = N3.frac (831054271006057007578127) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G013082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082P00AtanH4_exact : hsum (-q11EdgeS000G013082P00AtanDown ^ 2) 4 2 = q11EdgeS000G013082P00AtanH4 := by
  have hBridge1 : q11EdgeS000G013082P00AtanDown = N3.frac (3022691571) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3022691571 : Int) * (3022691571 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (9136664333394448041 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G013082P00AtanDown * q11EdgeS000G013082P00AtanDown) = N3.frac (9136664333394448041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P00AtanDown ^ 2) = (q11EdgeS000G013082P00AtanDown * q11EdgeS000G013082P00AtanDown) := pow_two q11EdgeS000G013082P00AtanDown
  have hBridge8 : (q11EdgeS000G013082P00AtanDown ^ 2) = N3.frac (9136664333394448041) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G013082P00AtanDown ^ 2)) = N3.frac (-9136664333394448041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9136664333394448041) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G013082P00AtanH4 = N3.frac (831054271006057007578127) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_b9934c43e978cbc7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G013082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-9136664333394448041 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-9136664333394448041 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G013082P00AtanDown ^ 2)) * q11EdgeS000G013082P00AtanH5) = N3.frac (-9136664333394448041) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-9136664333394448041 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (831054271006057007578127 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G013082P00AtanDown ^ 2)) * q11EdgeS000G013082P00AtanH5)) = N3.frac (831054271006057007578127) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (831054271006057007578127 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (831054271006057007578127 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G013082P00AtanDown ^ 2)) * q11EdgeS000G013082P00AtanH5)) = q11EdgeS000G013082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G013082P00AtanDown ^ 2) 4 1 q11EdgeS000G013082P00AtanH5 q11EdgeS000G013082P00AtanH4 q11EdgeS000G013082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_7e4a95b0308675a6 : q11EdgeS000G013082P00AtanH3 = N3.frac (62792992762682333305040041806699638818902274295) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G013082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082P00AtanH3_exact : hsum (-q11EdgeS000G013082P00AtanDown ^ 2) 3 3 = q11EdgeS000G013082P00AtanH3 := by
  have hBridge1 : q11EdgeS000G013082P00AtanDown = N3.frac (3022691571) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3022691571 : Int) * (3022691571 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (9136664333394448041 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G013082P00AtanDown * q11EdgeS000G013082P00AtanDown) = N3.frac (9136664333394448041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P00AtanDown ^ 2) = (q11EdgeS000G013082P00AtanDown * q11EdgeS000G013082P00AtanDown) := pow_two q11EdgeS000G013082P00AtanDown
  have hBridge8 : (q11EdgeS000G013082P00AtanDown ^ 2) = N3.frac (9136664333394448041) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G013082P00AtanDown ^ 2)) = N3.frac (-9136664333394448041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9136664333394448041) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G013082P00AtanH3 = N3.frac (62792992762682333305040041806699638818902274295) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_7e4a95b0308675a6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G013082P00AtanH4 = N3.frac (831054271006057007578127) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_b9934c43e978cbc7
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-9136664333394448041 : Int) * (831054271006057007578127 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-843673768557351646362978439735311705511023 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G013082P00AtanDown ^ 2)) * q11EdgeS000G013082P00AtanH4) = N3.frac (-843673768557351646362978439735311705511023) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-843673768557351646362978439735311705511023 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62792992762682333305040041806699638818902274295 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G013082P00AtanDown ^ 2)) * q11EdgeS000G013082P00AtanH4)) = N3.frac (62792992762682333305040041806699638818902274295) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62792992762682333305040041806699638818902274295 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62792992762682333305040041806699638818902274295 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G013082P00AtanDown ^ 2)) * q11EdgeS000G013082P00AtanH4)) = q11EdgeS000G013082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G013082P00AtanDown ^ 2) 3 2 q11EdgeS000G013082P00AtanH4 q11EdgeS000G013082P00AtanH3 q11EdgeS000G013082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_8d30d511d6380c30 : q11EdgeS000G013082P00AtanH2 = N3.frac (33211785701442778750124256864291237072069172641425129132839142290003637) (((385 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G013082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082P00AtanH2_exact : hsum (-q11EdgeS000G013082P00AtanDown ^ 2) 2 4 = q11EdgeS000G013082P00AtanH2 := by
  have hBridge1 : q11EdgeS000G013082P00AtanDown = N3.frac (3022691571) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3022691571 : Int) * (3022691571 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (9136664333394448041 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G013082P00AtanDown * q11EdgeS000G013082P00AtanDown) = N3.frac (9136664333394448041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P00AtanDown ^ 2) = (q11EdgeS000G013082P00AtanDown * q11EdgeS000G013082P00AtanDown) := pow_two q11EdgeS000G013082P00AtanDown
  have hBridge8 : (q11EdgeS000G013082P00AtanDown ^ 2) = N3.frac (9136664333394448041) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G013082P00AtanDown ^ 2)) = N3.frac (-9136664333394448041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9136664333394448041) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G013082P00AtanH2 = N3.frac (33211785701442778750124256864291237072069172641425129132839142290003637) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_8d30d511d6380c30
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G013082P00AtanH3 = N3.frac (62792992762682333305040041806699638818902274295) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_7e4a95b0308675a6
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-9136664333394448041 : Int) * (62792992762682333305040041806699638818902274295 : Int) * (((77 * 2 ^ 228 : Nat) : Int) : Int) = (-573718497361895381101144583389583570357857428971232776101107406095 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G013082P00AtanDown ^ 2)) * q11EdgeS000G013082P00AtanH3) = N3.frac (-573718497361895381101144583389583570357857428971232776101107406095) (((77 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 228 : Nat) : Int) + (-573718497361895381101144583389583570357857428971232776101107406095 : Int) * 5) * (((385 * 2 ^ 228 : Nat) : Int) : Int) = (33211785701442778750124256864291237072069172641425129132839142290003637 : Int) * 5 * ((77 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G013082P00AtanDown ^ 2)) * q11EdgeS000G013082P00AtanH3)) = N3.frac (33211785701442778750124256864291237072069172641425129132839142290003637) (((385 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (33211785701442778750124256864291237072069172641425129132839142290003637 : Int) * ((385 * 2 ^ 228 : Nat) : Int) = (33211785701442778750124256864291237072069172641425129132839142290003637 : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G013082P00AtanDown ^ 2)) * q11EdgeS000G013082P00AtanH3)) = q11EdgeS000G013082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G013082P00AtanDown ^ 2) 2 3 q11EdgeS000G013082P00AtanH3 q11EdgeS000G013082P00AtanH2 q11EdgeS000G013082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_99cec2c0106bf2d4 : q11EdgeS000G013082P00AtanH1 = N3.frac (12547231279406834155572461291005884422750922738257672486008816673378922780738966336161235260809) (((1155 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G013082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082P00AtanH1_exact : hsum (-q11EdgeS000G013082P00AtanDown ^ 2) 1 5 = q11EdgeS000G013082P00AtanH1 := by
  have hBridge1 : q11EdgeS000G013082P00AtanDown = N3.frac (3022691571) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3022691571 : Int) * (3022691571 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (9136664333394448041 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G013082P00AtanDown * q11EdgeS000G013082P00AtanDown) = N3.frac (9136664333394448041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P00AtanDown ^ 2) = (q11EdgeS000G013082P00AtanDown * q11EdgeS000G013082P00AtanDown) := pow_two q11EdgeS000G013082P00AtanDown
  have hBridge8 : (q11EdgeS000G013082P00AtanDown ^ 2) = N3.frac (9136664333394448041) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G013082P00AtanDown ^ 2)) = N3.frac (-9136664333394448041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9136664333394448041) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G013082P00AtanH1 = N3.frac (12547231279406834155572461291005884422750922738257672486008816673378922780738966336161235260809) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_99cec2c0106bf2d4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G013082P00AtanH2 = N3.frac (33211785701442778750124256864291237072069172641425129132839142290003637) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_8d30d511d6380c30
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-9136664333394448041 : Int) * (33211785701442778750124256864291237072069172641425129132839142290003637 : Int) * (((385 * 2 ^ 304 : Nat) : Int) : Int) = (-303444937866711947054716531961683108707522241498272636602831548022008601062591309497525117 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G013082P00AtanDown ^ 2)) * q11EdgeS000G013082P00AtanH2) = N3.frac (-303444937866711947054716531961683108707522241498272636602831548022008601062591309497525117) (((385 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 304 : Nat) : Int) + (-303444937866711947054716531961683108707522241498272636602831548022008601062591309497525117 : Int) * 3) * (((1155 * 2 ^ 304 : Nat) : Int) : Int) = (12547231279406834155572461291005884422750922738257672486008816673378922780738966336161235260809 : Int) * 3 * ((385 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G013082P00AtanDown ^ 2)) * q11EdgeS000G013082P00AtanH2)) = N3.frac (12547231279406834155572461291005884422750922738257672486008816673378922780738966336161235260809) (((1155 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (12547231279406834155572461291005884422750922738257672486008816673378922780738966336161235260809 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) = (12547231279406834155572461291005884422750922738257672486008816673378922780738966336161235260809 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G013082P00AtanDown ^ 2)) * q11EdgeS000G013082P00AtanH2)) = q11EdgeS000G013082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G013082P00AtanDown ^ 2) 1 4 q11EdgeS000G013082P00AtanH2 q11EdgeS000G013082P00AtanH1 q11EdgeS000G013082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_cdf1e0dbfd8e8cb2 : q11EdgeS000G013082P00AtanH0 = N3.frac (948072560820571020175523135399822629169901808111722975751481956609166505895981536555139633490118842843664764938716037) (((385 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G013082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082P00AtanH0_exact : hsum (-q11EdgeS000G013082P00AtanDown ^ 2) 0 6 = q11EdgeS000G013082P00AtanH0 := by
  have hBridge1 : q11EdgeS000G013082P00AtanDown = N3.frac (3022691571) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3022691571 : Int) * (3022691571 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (9136664333394448041 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G013082P00AtanDown * q11EdgeS000G013082P00AtanDown) = N3.frac (9136664333394448041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P00AtanDown ^ 2) = (q11EdgeS000G013082P00AtanDown * q11EdgeS000G013082P00AtanDown) := pow_two q11EdgeS000G013082P00AtanDown
  have hBridge8 : (q11EdgeS000G013082P00AtanDown ^ 2) = N3.frac (9136664333394448041) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G013082P00AtanDown ^ 2)) = N3.frac (-9136664333394448041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9136664333394448041) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G013082P00AtanH0 = N3.frac (948072560820571020175523135399822629169901808111722975751481956609166505895981536555139633490118842843664764938716037) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_cdf1e0dbfd8e8cb2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G013082P00AtanH1 = N3.frac (12547231279406834155572461291005884422750922738257672486008816673378922780738966336161235260809) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_99cec2c0106bf2d4
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-9136664333394448041 : Int) * (12547231279406834155572461291005884422750922738257672486008816673378922780738966336161235260809 : Int) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (-38213280171135869941267009883078014829418083851834696023853430496174230670093782016148268049439763244721078041723 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G013082P00AtanDown ^ 2)) * q11EdgeS000G013082P00AtanH1) = N3.frac (-38213280171135869941267009883078014829418083851834696023853430496174230670093782016148268049439763244721078041723) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 380 : Nat) : Int) + (-38213280171135869941267009883078014829418083851834696023853430496174230670093782016148268049439763244721078041723 : Int) * 1) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (948072560820571020175523135399822629169901808111722975751481956609166505895981536555139633490118842843664764938716037 : Int) * 1 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G013082P00AtanDown ^ 2)) * q11EdgeS000G013082P00AtanH1)) = N3.frac (948072560820571020175523135399822629169901808111722975751481956609166505895981536555139633490118842843664764938716037) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (948072560820571020175523135399822629169901808111722975751481956609166505895981536555139633490118842843664764938716037 : Int) * ((385 * 2 ^ 380 : Nat) : Int) = (948072560820571020175523135399822629169901808111722975751481956609166505895981536555139633490118842843664764938716037 : Int) * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G013082P00AtanDown ^ 2)) * q11EdgeS000G013082P00AtanH1)) = q11EdgeS000G013082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G013082P00AtanDown ^ 2) 0 5 q11EdgeS000G013082P00AtanH1 q11EdgeS000G013082P00AtanH0 q11EdgeS000G013082P00AtanH1_exact hBridge33
theorem q11EdgeS000G013082P00AtanP0_exact : (q11EdgeS000G013082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G013082P00AtanP0 := by
  have hBridge1 : q11EdgeS000G013082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G013082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a15e534baec1614d : q11EdgeS000G013082P00AtanP1 = N3.frac (9136664333394448041) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G013082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082P00AtanP1_exact : (q11EdgeS000G013082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G013082P00AtanP1 := by
  have hBridge1 : q11EdgeS000G013082P00AtanP1 = N3.frac (9136664333394448041) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_a15e534baec1614d
  have hBridge2 : q11EdgeS000G013082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G013082P00AtanDown = N3.frac (3022691571) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3022691571 : Int) * (3022691571 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (9136664333394448041 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G013082P00AtanDown * q11EdgeS000G013082P00AtanDown) = N3.frac (9136664333394448041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082P00AtanDown ^ 2) = (q11EdgeS000G013082P00AtanDown * q11EdgeS000G013082P00AtanDown) := pow_two q11EdgeS000G013082P00AtanDown
  have hBridge10 : (q11EdgeS000G013082P00AtanDown ^ 2) = N3.frac (9136664333394448041) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (9136664333394448041 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (9136664333394448041 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G013082P00AtanP0 * (q11EdgeS000G013082P00AtanDown ^ 2)) = N3.frac (9136664333394448041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9136664333394448041 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (9136664333394448041 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G013082P00AtanP0 * (q11EdgeS000G013082P00AtanDown ^ 2)) = q11EdgeS000G013082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082P00AtanDown ^ 2) 0 q11EdgeS000G013082P00AtanP0 q11EdgeS000G013082P00AtanP1 q11EdgeS000G013082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_cdde61a3aa21a5cc : q11EdgeS000G013082P00AtanP2 = N3.frac (83478635141122213584008432563048737681) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G013082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082P00AtanP2_exact : (q11EdgeS000G013082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G013082P00AtanP2 := by
  have hBridge1 : q11EdgeS000G013082P00AtanP2 = N3.frac (83478635141122213584008432563048737681) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_cdde61a3aa21a5cc
  have hBridge2 : q11EdgeS000G013082P00AtanP1 = N3.frac (9136664333394448041) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_a15e534baec1614d
  have hBridge3 : q11EdgeS000G013082P00AtanDown = N3.frac (3022691571) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3022691571 : Int) * (3022691571 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (9136664333394448041 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G013082P00AtanDown * q11EdgeS000G013082P00AtanDown) = N3.frac (9136664333394448041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082P00AtanDown ^ 2) = (q11EdgeS000G013082P00AtanDown * q11EdgeS000G013082P00AtanDown) := pow_two q11EdgeS000G013082P00AtanDown
  have hBridge10 : (q11EdgeS000G013082P00AtanDown ^ 2) = N3.frac (9136664333394448041) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9136664333394448041 : Int) * (9136664333394448041 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (83478635141122213584008432563048737681 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G013082P00AtanP1 * (q11EdgeS000G013082P00AtanDown ^ 2)) = N3.frac (83478635141122213584008432563048737681) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (83478635141122213584008432563048737681 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (83478635141122213584008432563048737681 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G013082P00AtanP1 * (q11EdgeS000G013082P00AtanDown ^ 2)) = q11EdgeS000G013082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082P00AtanDown ^ 2) 1 q11EdgeS000G013082P00AtanP1 q11EdgeS000G013082P00AtanP2 q11EdgeS000G013082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_c912c9f34a9faffc : q11EdgeS000G013082P00AtanP3 = N3.frac (762716268294339734543787360659838890462641015338793332921) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G013082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082P00AtanP3_exact : (q11EdgeS000G013082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G013082P00AtanP3 := by
  have hBridge1 : q11EdgeS000G013082P00AtanP3 = N3.frac (762716268294339734543787360659838890462641015338793332921) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_c912c9f34a9faffc
  have hBridge2 : q11EdgeS000G013082P00AtanP2 = N3.frac (83478635141122213584008432563048737681) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_cdde61a3aa21a5cc
  have hBridge3 : q11EdgeS000G013082P00AtanDown = N3.frac (3022691571) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3022691571 : Int) * (3022691571 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (9136664333394448041 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G013082P00AtanDown * q11EdgeS000G013082P00AtanDown) = N3.frac (9136664333394448041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082P00AtanDown ^ 2) = (q11EdgeS000G013082P00AtanDown * q11EdgeS000G013082P00AtanDown) := pow_two q11EdgeS000G013082P00AtanDown
  have hBridge10 : (q11EdgeS000G013082P00AtanDown ^ 2) = N3.frac (9136664333394448041) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (83478635141122213584008432563048737681 : Int) * (9136664333394448041 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (762716268294339734543787360659838890462641015338793332921 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G013082P00AtanP2 * (q11EdgeS000G013082P00AtanDown ^ 2)) = N3.frac (762716268294339734543787360659838890462641015338793332921) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (762716268294339734543787360659838890462641015338793332921 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (762716268294339734543787360659838890462641015338793332921 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G013082P00AtanP2 * (q11EdgeS000G013082P00AtanDown ^ 2)) = q11EdgeS000G013082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082P00AtanDown ^ 2) 2 q11EdgeS000G013082P00AtanP2 q11EdgeS000G013082P00AtanP3 q11EdgeS000G013082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_466f60b2e0ea2891 : q11EdgeS000G013082P00AtanP4 = N3.frac (6968682525024604536258442724556214289149139951547461288344133388167549257761) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G013082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082P00AtanP4_exact : (q11EdgeS000G013082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G013082P00AtanP4 := by
  have hBridge1 : q11EdgeS000G013082P00AtanP4 = N3.frac (6968682525024604536258442724556214289149139951547461288344133388167549257761) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_466f60b2e0ea2891
  have hBridge2 : q11EdgeS000G013082P00AtanP3 = N3.frac (762716268294339734543787360659838890462641015338793332921) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_c912c9f34a9faffc
  have hBridge3 : q11EdgeS000G013082P00AtanDown = N3.frac (3022691571) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3022691571 : Int) * (3022691571 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (9136664333394448041 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G013082P00AtanDown * q11EdgeS000G013082P00AtanDown) = N3.frac (9136664333394448041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082P00AtanDown ^ 2) = (q11EdgeS000G013082P00AtanDown * q11EdgeS000G013082P00AtanDown) := pow_two q11EdgeS000G013082P00AtanDown
  have hBridge10 : (q11EdgeS000G013082P00AtanDown ^ 2) = N3.frac (9136664333394448041) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (762716268294339734543787360659838890462641015338793332921 : Int) * (9136664333394448041 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (6968682525024604536258442724556214289149139951547461288344133388167549257761 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G013082P00AtanP3 * (q11EdgeS000G013082P00AtanDown ^ 2)) = N3.frac (6968682525024604536258442724556214289149139951547461288344133388167549257761) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6968682525024604536258442724556214289149139951547461288344133388167549257761 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (6968682525024604536258442724556214289149139951547461288344133388167549257761 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G013082P00AtanP3 * (q11EdgeS000G013082P00AtanDown ^ 2)) = q11EdgeS000G013082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082P00AtanDown ^ 2) 3 q11EdgeS000G013082P00AtanP3 q11EdgeS000G013082P00AtanP4 q11EdgeS000G013082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_865525d00eac0357 : q11EdgeS000G013082P00AtanP5 = N3.frac (63670513077141467384209407647702962551585797233660123520634803181175571080210934522907830496201) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G013082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082P00AtanP5_exact : (q11EdgeS000G013082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G013082P00AtanP5 := by
  have hBridge1 : q11EdgeS000G013082P00AtanP5 = N3.frac (63670513077141467384209407647702962551585797233660123520634803181175571080210934522907830496201) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_865525d00eac0357
  have hBridge2 : q11EdgeS000G013082P00AtanP4 = N3.frac (6968682525024604536258442724556214289149139951547461288344133388167549257761) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_466f60b2e0ea2891
  have hBridge3 : q11EdgeS000G013082P00AtanDown = N3.frac (3022691571) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3022691571 : Int) * (3022691571 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (9136664333394448041 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G013082P00AtanDown * q11EdgeS000G013082P00AtanDown) = N3.frac (9136664333394448041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082P00AtanDown ^ 2) = (q11EdgeS000G013082P00AtanDown * q11EdgeS000G013082P00AtanDown) := pow_two q11EdgeS000G013082P00AtanDown
  have hBridge10 : (q11EdgeS000G013082P00AtanDown ^ 2) = N3.frac (9136664333394448041) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6968682525024604536258442724556214289149139951547461288344133388167549257761 : Int) * (9136664333394448041 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (63670513077141467384209407647702962551585797233660123520634803181175571080210934522907830496201 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G013082P00AtanP4 * (q11EdgeS000G013082P00AtanDown ^ 2)) = N3.frac (63670513077141467384209407647702962551585797233660123520634803181175571080210934522907830496201) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (63670513077141467384209407647702962551585797233660123520634803181175571080210934522907830496201 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (63670513077141467384209407647702962551585797233660123520634803181175571080210934522907830496201 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G013082P00AtanP4 * (q11EdgeS000G013082P00AtanDown ^ 2)) = q11EdgeS000G013082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082P00AtanDown ^ 2) 4 q11EdgeS000G013082P00AtanP4 q11EdgeS000G013082P00AtanP5 q11EdgeS000G013082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_bcdbab2b3d949d1f : q11EdgeS000G013082P00AtanP6 = N3.frac (581736105920843231797332235947391882503915477902521896777598850726454198490704799661695803330389632061719542392241) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS000G013082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082P00AtanP6_exact : (q11EdgeS000G013082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G013082P00AtanP6 := by
  have hBridge1 : q11EdgeS000G013082P00AtanP6 = N3.frac (581736105920843231797332235947391882503915477902521896777598850726454198490704799661695803330389632061719542392241) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_bcdbab2b3d949d1f
  have hBridge2 : q11EdgeS000G013082P00AtanP5 = N3.frac (63670513077141467384209407647702962551585797233660123520634803181175571080210934522907830496201) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_865525d00eac0357
  have hBridge3 : q11EdgeS000G013082P00AtanDown = N3.frac (3022691571) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3022691571 : Int) * (3022691571 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (9136664333394448041 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G013082P00AtanDown * q11EdgeS000G013082P00AtanDown) = N3.frac (9136664333394448041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082P00AtanDown ^ 2) = (q11EdgeS000G013082P00AtanDown * q11EdgeS000G013082P00AtanDown) := pow_two q11EdgeS000G013082P00AtanDown
  have hBridge10 : (q11EdgeS000G013082P00AtanDown ^ 2) = N3.frac (9136664333394448041) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (63670513077141467384209407647702962551585797233660123520634803181175571080210934522907830496201 : Int) * (9136664333394448041 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (581736105920843231797332235947391882503915477902521896777598850726454198490704799661695803330389632061719542392241 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G013082P00AtanP5 * (q11EdgeS000G013082P00AtanDown ^ 2)) = N3.frac (581736105920843231797332235947391882503915477902521896777598850726454198490704799661695803330389632061719542392241) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (581736105920843231797332235947391882503915477902521896777598850726454198490704799661695803330389632061719542392241 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (581736105920843231797332235947391882503915477902521896777598850726454198490704799661695803330389632061719542392241 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G013082P00AtanP5 * (q11EdgeS000G013082P00AtanDown ^ 2)) = q11EdgeS000G013082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082P00AtanDown ^ 2) 5 q11EdgeS000G013082P00AtanP5 q11EdgeS000G013082P00AtanP6 q11EdgeS000G013082P00AtanP5_exact hBridge19
def q11EdgeS000G013082P00AtanSeries : QI := ⟨((2814870600234628819597670512242942575053424569129203562469254069157645093863489580390581480905626060701002939150857988129108295856103977376162675890301 : Rat) / (5005 * 2 ^ 494)), ((2814870600467449799764040665398496390434053255543765974393390652600932989805098672245748040513527599534661920192979784538728591610053448322956327970691 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS000G013082P00AtanShifted : QI := ⟨((2814870600234628819597670512242942575053424569129203562469254069157645093863489580390581480905626060701002939150857988129108295856103977376162675890301 : Rat) / (5005 * 2 ^ 494)), ((2814870600467449799764040665398496390434053255543765974393390652600932989805098672245748040513527599534661920192979784538728591610053448322956327970691 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS000G013082P00AtanPositive : QI := ⟨((7615896209039148960347493451680887098060856708689731239531676976244583200736816713905086404934958670455045269394827372107505284608401529253754843436182585869724525257 : Rat) / (95462799072265625 * 2 ^ 494)), ((7615896209043589668154010423794900649081908207369143444496841103756143557859560543502719411528523621642807294049916615311776076078972378707442647055747876666826841399 : Rat) / (95462799072265625 * 2 ^ 494))⟩
def q11EdgeS000G013082P00AtanValue : QI := ⟨((214377318401 : Rat) / 137438953472), ((857509273605 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_4636a92b830d7ae0 : q11EdgeS000G013082P00AtanSeries.lo = N3.frac (2814870600234628819597670512242942575053424569129203562469254069157645093863489580390581480905626060701002939150857988129108295856103977376162675890301) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G013082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_49ecd78b53376385 : q11EdgeS000G013082P00AtanSeries.hi = N3.frac (2814870600467449799764040665398496390434053255543765974393390652600932989805098672245748040513527599534661920192979784538728591610053448322956327970691) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G013082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082P00AtanSeries_exact : atser q11EdgeS000G013082P00AtanRatio = q11EdgeS000G013082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G013082P00AtanRatio q11EdgeS000G013082P00AtanDown q11EdgeS000G013082P00AtanUp q11EdgeS000G013082P00AtanH0 q11EdgeS000G013082P00AtanP6 q11EdgeS000G013082P00AtanSeries
    q11EdgeS000G013082P00AtanDown_exact q11EdgeS000G013082P00AtanUp_exact q11EdgeS000G013082P00AtanH0_exact q11EdgeS000G013082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G013082P00AtanDown = N3.frac (3022691571) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G013082P00AtanUp = N3.frac (12090766285) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G013082P00AtanH0 = N3.frac (948072560820571020175523135399822629169901808111722975751481956609166505895981536555139633490118842843664764938716037) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_cdf1e0dbfd8e8cb2
  have hBridge7 : q11EdgeS000G013082P00AtanP6 = N3.frac (581736105920843231797332235947391882503915477902521896777598850726454198490704799661695803330389632061719542392241) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_bcdbab2b3d949d1f
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (3022691571 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3022691571 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G013082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (3022691571 : Int) * (948072560820571020175523135399822629169901808111722975751481956609166505895981536555139633490118842843664764938716037 : Int) * (((385 * 2 ^ 418 : Nat) : Int) : Int) = (2865730938288724866091424721888535576086920922276964465091041901001115338707305193316848946878611538051819155729953296602424127 : Int) * 274877906944 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G013082P00AtanDown * q11EdgeS000G013082P00AtanH0) = N3.frac (2865730938288724866091424721888535576086920922276964465091041901001115338707305193316848946878611538051819155729953296602424127) (((385 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (3022691571 : Int) * (581736105920843231797332235947391882503915477902521896777598850726454198490704799661695803330389632061719542392241 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (1758408823913296029966195329884764642678407689552389697032580107710140332495414319786651556292842468978751012555004046500611 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G013082P00AtanDown * q11EdgeS000G013082P00AtanP6) = N3.frac (1758408823913296029966195329884764642678407689552389697032580107710140332495414319786651556292842468978751012555004046500611) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1758408823913296029966195329884764642678407689552389697032580107710140332495414319786651556292842468978751012555004046500611 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (1758408823913296029966195329884764642678407689552389697032580107710140332495414319786651556292842468978751012555004046500611 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G013082P00AtanDown * q11EdgeS000G013082P00AtanP6) / (13 : Rat)) = N3.frac (1758408823913296029966195329884764642678407689552389697032580107710140332495414319786651556292842468978751012555004046500611) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((2865730938288724866091424721888535576086920922276964465091041901001115338707305193316848946878611538051819155729953296602424127 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (1758408823913296029966195329884764642678407689552389697032580107710140332495414319786651556292842468978751012555004046500611 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (2814870600234628819597670512242942575053424569129203562469254069157645093863489580390581480905626060701002939150857988129108295856103977376162675890301 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G013082P00AtanDown * q11EdgeS000G013082P00AtanH0) - ((q11EdgeS000G013082P00AtanDown * q11EdgeS000G013082P00AtanP6) / (13 : Rat))) = N3.frac (2814870600234628819597670512242942575053424569129203562469254069157645093863489580390581480905626060701002939150857988129108295856103977376162675890301) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((2865730938288724866091424721888535576086920922276964465091041901001115338707305193316848946878611538051819155729953296602424127 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (1758408823913296029966195329884764642678407689552389697032580107710140332495414319786651556292842468978751012555004046500611 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (2814870600234628819597671866217736988291367643099607573738028931531566049203556295477264417713682082170029174872556333617809409494383644729278481360771 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G013082P00AtanDown * q11EdgeS000G013082P00AtanH0) + ((q11EdgeS000G013082P00AtanDown * q11EdgeS000G013082P00AtanP6) / (13 : Rat))) = N3.frac (2814870600234628819597671866217736988291367643099607573738028931531566049203556295477264417713682082170029174872556333617809409494383644729278481360771) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((12090766285 : Int) * 274877906944 - (3022691571 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS000G013082P00AtanUp - q11EdgeS000G013082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((2814870600234628819597671866217736988291367643099607573738028931531566049203556295477264417713682082170029174872556333617809409494383644729278481360771 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 494 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (2814870600467449799764040665398496390434053255543765974393390652600932989805098672245748040513527599534661920192979784538728591610053448322956327970691 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G013082P00AtanDown * q11EdgeS000G013082P00AtanH0) + ((q11EdgeS000G013082P00AtanDown * q11EdgeS000G013082P00AtanP6) / (13 : Rat))) + (q11EdgeS000G013082P00AtanUp - q11EdgeS000G013082P00AtanDown)) = N3.frac (2814870600467449799764040665398496390434053255543765974393390652600932989805098672245748040513527599534661920192979784538728591610053448322956327970691) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G013082P00AtanSeries.lo = N3.frac (2814870600234628819597670512242942575053424569129203562469254069157645093863489580390581480905626060701002939150857988129108295856103977376162675890301) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4636a92b830d7ae0
  have hBridge52 : q11EdgeS000G013082P00AtanSeries.hi = N3.frac (2814870600467449799764040665398496390434053255543765974393390652600932989805098672245748040513527599534661920192979784538728591610053448322956327970691) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_49ecd78b53376385
  have hInt53 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (2814870600234628819597670512242942575053424569129203562469254069157645093863489580390581480905626060701002939150857988129108295856103977376162675890301 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (2814870600234628819597670512242942575053424569129203562469254069157645093863489580390581480905626060701002939150857988129108295856103977376162675890301 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G013082P00AtanDown * q11EdgeS000G013082P00AtanH0) - ((q11EdgeS000G013082P00AtanDown * q11EdgeS000G013082P00AtanP6) / (13 : Rat))) = q11EdgeS000G013082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (2814870600467449799764040665398496390434053255543765974393390652600932989805098672245748040513527599534661920192979784538728591610053448322956327970691 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (2814870600467449799764040665398496390434053255543765974393390652600932989805098672245748040513527599534661920192979784538728591610053448322956327970691 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G013082P00AtanDown * q11EdgeS000G013082P00AtanH0) + ((q11EdgeS000G013082P00AtanDown * q11EdgeS000G013082P00AtanP6) / (13 : Rat))) + (q11EdgeS000G013082P00AtanUp - q11EdgeS000G013082P00AtanDown)) = q11EdgeS000G013082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_83cd69a67b0caf03 : q11EdgeS000G013082P00AtanShifted.lo = N3.frac (2814870600234628819597670512242942575053424569129203562469254069157645093863489580390581480905626060701002939150857988129108295856103977376162675890301) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G013082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_98c4da8a08c3e5de : q11EdgeS000G013082P00AtanShifted.hi = N3.frac (2814870600467449799764040665398496390434053255543765974393390652600932989805098672245748040513527599534661920192979784538728591610053448322956327970691) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G013082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082P00AtanShifted_exact : atanS q11EdgeS000G013082P00AtanReduced = q11EdgeS000G013082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G013082P00AtanReduced q11EdgeS000G013082P00AtanRatio q11EdgeS000G013082P00AtanIndex q11EdgeS000G013082P00AtanSeries q11EdgeS000G013082P00AtanShifted
    q11EdgeS000G013082P00AtanIndex_exact q11EdgeS000G013082P00AtanRatio_exact q11EdgeS000G013082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G013082P00AtanSeries.lo = N3.frac (2814870600234628819597670512242942575053424569129203562469254069157645093863489580390581480905626060701002939150857988129108295856103977376162675890301) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4636a92b830d7ae0
  have hBridge5 : q11EdgeS000G013082P00AtanSeries.hi = N3.frac (2814870600467449799764040665398496390434053255543765974393390652600932989805098672245748040513527599534661920192979784538728591610053448322956327970691) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_49ecd78b53376385
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (2814870600234628819597670512242942575053424569129203562469254069157645093863489580390581480905626060701002939150857988129108295856103977376162675890301 : Int) * 1) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (2814870600234628819597670512242942575053424569129203562469254069157645093863489580390581480905626060701002939150857988129108295856103977376162675890301 : Int) * 1 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G013082P00AtanSeries.lo) = N3.frac (2814870600234628819597670512242942575053424569129203562469254069157645093863489580390581480905626060701002939150857988129108295856103977376162675890301) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (2814870600467449799764040665398496390434053255543765974393390652600932989805098672245748040513527599534661920192979784538728591610053448322956327970691 : Int) * 1) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (2814870600467449799764040665398496390434053255543765974393390652600932989805098672245748040513527599534661920192979784538728591610053448322956327970691 : Int) * 1 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G013082P00AtanSeries.hi) = N3.frac (2814870600467449799764040665398496390434053255543765974393390652600932989805098672245748040513527599534661920192979784538728591610053448322956327970691) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G013082P00AtanShifted.lo = N3.frac (2814870600234628819597670512242942575053424569129203562469254069157645093863489580390581480905626060701002939150857988129108295856103977376162675890301) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_83cd69a67b0caf03
  have hBridge17 : q11EdgeS000G013082P00AtanShifted.hi = N3.frac (2814870600467449799764040665398496390434053255543765974393390652600932989805098672245748040513527599534661920192979784538728591610053448322956327970691) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_98c4da8a08c3e5de
  have hInt18 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (2814870600234628819597670512242942575053424569129203562469254069157645093863489580390581480905626060701002939150857988129108295856103977376162675890301 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (2814870600234628819597670512242942575053424569129203562469254069157645093863489580390581480905626060701002939150857988129108295856103977376162675890301 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G013082P00AtanSeries.lo) = q11EdgeS000G013082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (2814870600467449799764040665398496390434053255543765974393390652600932989805098672245748040513527599534661920192979784538728591610053448322956327970691 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (2814870600467449799764040665398496390434053255543765974393390652600932989805098672245748040513527599534661920192979784538728591610053448322956327970691 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G013082P00AtanSeries.hi) = q11EdgeS000G013082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G013082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_ffbdf57fd10ebcd5 : q11EdgeS000G013082P00AtanPositive.lo = N3.frac (7615896209039148960347493451680887098060856708689731239531676976244583200736816713905086404934958670455045269394827372107505284608401529253754843436182585869724525257) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G013082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c03404e5a8be7123 : q11EdgeS000G013082P00AtanPositive.hi = N3.frac (7615896209043589668154010423794900649081908207369143444496841103756143557859560543502719411528523621642807294049916615311776076078972378707442647055747876666826841399) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G013082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082P00AtanPositive_exact : atanP q11EdgeS000G013082P00AtanMagnitude = q11EdgeS000G013082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G013082P00AtanMagnitude q11EdgeS000G013082P00AtanReduced q11EdgeS000G013082P00AtanShifted q11EdgeS000G013082P00AtanPositive
    q11EdgeS000G013082P00AtanReduced_exact q11EdgeS000G013082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G013082P00AtanMagnitude = N3.frac (8984821209582020277) (98801477500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (98801477500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98801477499999999 rfl
  have hInt7 : (1 : Int) * 98801477500000000 < (8984821209582020277 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8886019732082020276 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G013082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G013082P00AtanShifted.lo = N3.frac (2814870600234628819597670512242942575053424569129203562469254069157645093863489580390581480905626060701002939150857988129108295856103977376162675890301) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_83cd69a67b0caf03
  have hBridge24 : q11EdgeS000G013082P00AtanShifted.hi = N3.frac (2814870600467449799764040665398496390434053255543765974393390652600932989805098672245748040513527599534661920192979784538728591610053448322956327970691) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_98c4da8a08c3e5de
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) - (2814870600467449799764040665398496390434053255543765974393390652600932989805098672245748040513527599534661920192979784538728591610053448322956327970691 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7615896209039148960347493451680887098060856708689731239531676976244583200736816713905086404934958670455045269394827372107505284608401529253754843436182585869724525257 : Int) * 100000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G013082P00AtanShifted.hi) = N3.frac (7615896209039148960347493451680887098060856708689731239531676976244583200736816713905086404934958670455045269394827372107505284608401529253754843436182585869724525257) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) - (2814870600234628819597670512242942575053424569129203562469254069157645093863489580390581480905626060701002939150857988129108295856103977376162675890301 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7615896209043589668154010423794900649081908207369143444496841103756143557859560543502719411528523621642807294049916615311776076078972378707442647055747876666826841399 : Int) * 200000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G013082P00AtanShifted.lo) = N3.frac (7615896209043589668154010423794900649081908207369143444496841103756143557859560543502719411528523621642807294049916615311776076078972378707442647055747876666826841399) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G013082P00AtanPositive.lo = N3.frac (7615896209039148960347493451680887098060856708689731239531676976244583200736816713905086404934958670455045269394827372107505284608401529253754843436182585869724525257) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ffbdf57fd10ebcd5
  have hBridge46 : q11EdgeS000G013082P00AtanPositive.hi = N3.frac (7615896209043589668154010423794900649081908207369143444496841103756143557859560543502719411528523621642807294049916615311776076078972378707442647055747876666826841399) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c03404e5a8be7123
  have hInt47 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (7615896209039148960347493451680887098060856708689731239531676976244583200736816713905086404934958670455045269394827372107505284608401529253754843436182585869724525257 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7615896209039148960347493451680887098060856708689731239531676976244583200736816713905086404934958670455045269394827372107505284608401529253754843436182585869724525257 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G013082P00AtanShifted.hi) = q11EdgeS000G013082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (7615896209043589668154010423794900649081908207369143444496841103756143557859560543502719411528523621642807294049916615311776076078972378707442647055747876666826841399 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7615896209043589668154010423794900649081908207369143444496841103756143557859560543502719411528523621642807294049916615311776076078972378707442647055747876666826841399 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G013082P00AtanShifted.lo) = q11EdgeS000G013082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G013082P00AtanValue_exact : atanI q11EdgeS000G013082P00AtanArgument = q11EdgeS000G013082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G013082P00AtanArgument q11EdgeS000G013082P00AtanMagnitude q11EdgeS000G013082P00AtanPositive q11EdgeS000G013082P00AtanValue
    q11EdgeS000G013082P00AtanMagnitude_exact q11EdgeS000G013082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G013082P00AtanArgument = N3.frac (8984821209582020277) (98801477500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (98801477500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98801477499999999 rfl
  have hInt7 : (0 : Int) * 98801477500000000 ≤ (8984821209582020277 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8984821209582020277 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G013082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G013082P00AtanPositive.lo = N3.frac (7615896209039148960347493451680887098060856708689731239531676976244583200736816713905086404934958670455045269394827372107505284608401529253754843436182585869724525257) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ffbdf57fd10ebcd5
  have hBridge10 : q11EdgeS000G013082P00AtanPositive.hi = N3.frac (7615896209043589668154010423794900649081908207369143444496841103756143557859560543502719411528523621642807294049916615311776076078972378707442647055747876666826841399) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c03404e5a8be7123
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1715018547208 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) ≤ (7615896209039148960347493451680887098060856708689731239531676976244583200736816713905086404934958670455045269394827372107505284608401529253754843436182585869724525257 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 69895990357246199496905522650082503345879059805947862160079171265780140584878463367217658592025279805677502555660109487990540502735875076407857965709442032894738432 rfl
  have hInt13 : (7615896209039148960347493451680887098060856708689731239531676976244583200736816713905086404934958670455045269394827372107505284608401529253754843436182585869724525257 : Int) * 1099511627776 < ((1715018547208 : Int)+1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4812713851621360399898373894573291671739037722705983578480571010898277844662911201852198605730717631336489306901414936634421058958150958660461620434290557967105261567 rfl
  have hBridge14 : (rdn q11EdgeS000G013082P00AtanPositive.lo) = N3.frac (1715018547208) 1099511627776 := root129_rdn_cert (1715018547208 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1715018547210 : Int)-1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) < (7615896209043589668154010423794900649081908207369143444496841103756143557859560543502719411528523621642807294049916615311776076078972378707442647055747876666826841399 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 69896017199706070151465449105068484385790137422975636757981506801666067690522994503341721507490707698129451174309068264790423801166325205995905398469607343075098623 rfl
  have hInt17 : (7615896209043589668154010423794900649081908207369143444496841103756143557859560543502719411528523621642807294049916615311776076078972378707442647055747876666826841399 : Int) * 1099511627776 ≤ (1715018547210 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4812713824778900529243813968118305690699126645088955803882668675362391917557266670716074542815252203444037358282765977857621175659720508530873573001530392656924901376 rfl
  have hBridge18 : (rup q11EdgeS000G013082P00AtanPositive.hi) = N3.frac (1715018547210) 1099511627776 := root129_rup_cert (1715018547210 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G013082P00AtanValue.lo = N3.frac (214377318401) (137438953472) := rfl
  have hBridge20 : q11EdgeS000G013082P00AtanValue.hi = N3.frac (857509273605) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1715018547208 : Int) * 137438953472 = (214377318401 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G013082P00AtanPositive.lo) = q11EdgeS000G013082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1715018547210 : Int) * 549755813888 = (857509273605 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G013082P00AtanPositive.hi) = q11EdgeS000G013082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G013082P00 : EV := ⟨⟨((-508450798727 : Rat) / 1099511627776), ((-508450798723 : Rat) / 1099511627776)⟩, ⟨((1689671214043 : Rat) / 2199023255552), ((1689671214045 : Rat) / 2199023255552)⟩, ⟨((214377318401 : Rat) / 137438953472), ((857509273605 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G013082P00AtU_exact : edge q11EdgeS000G013082P00U q11EdgeS000G013082Y = q11EdgeS000G013082P00 := by
  refine q11Edge082_exact q11EdgeS000G013082P00U q11EdgeS000G013082Y q11EdgeS000G013082P00LogArgument q11EdgeS000G013082P00AtanArgument q11EdgeS000G013082P00LogValue q11EdgeS000G013082P00AtanValue q11EdgeS000G013082P00
    q11EdgeS000G013082P00LogArgument_exact q11EdgeS000G013082P00AtanArgument_exact q11EdgeS000G013082P00LogValue_exact q11EdgeS000G013082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G013082P00U = N3.frac (26954463628746060831) (12501340258005845000) := rfl
  have hBridge5 : q11EdgeS000G013082Y = N3.frac (59280886500000) (2500268051601169) := rfl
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
  have hInt17 : 0 < (12501340258005845000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12501340258005844999 rfl
  have hInt18 : (0 : Int) * 12501340258005845000 ≤ (26954463628746060831 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26954463628746060831 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G013082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (2500268051601169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2500268051601168 rfl
  have hInt22 : (0 : Int) * 2500268051601169 ≤ (59280886500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59280886500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G013082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G013082P00LogValue.lo = N3.frac (1689671214043) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G013082P00LogValue.hi = N3.frac (1689671214045) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1689671214043 : Int) * (2199023255552 : Int) = (1689671214043 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082P00LogValue.lo) = N3.frac (1689671214043) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1689671214045 : Int) * (2199023255552 : Int) = (1689671214045 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082P00LogValue.hi) = N3.frac (1689671214045) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G013082P00AtanValue.lo = N3.frac (214377318401) (137438953472) := rfl
  have hBridge37 : q11EdgeS000G013082P00AtanValue.hi = N3.frac (857509273605) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1689671214043 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-509352041509 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082P00LogValue.lo) - (1 : Rat)) = N3.frac (-509352041509) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (12501340258005845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (27490737952923292903344701440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (26954463628746060831 : Int) * (-509352041509 : Int) * (27490737952923292903344701440000 : Int) = (-13729311077081894342011751033979 : Int) * 12501340258005845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G013082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082P00LogValue.lo) - (1 : Rat))) = N3.frac (-13729311077081894342011751033979) (27490737952923292903344701440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (2500268051601169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (10738569512860661290369024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (59280886500000 : Int) * (214377318401 : Int) * (10738569512860661290369024 : Int) = (397139921259501327703125 : Int) * 2500268051601169 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS000G013082Y * q11EdgeS000G013082P00AtanValue.lo) = N3.frac (397139921259501327703125) (10738569512860661290369024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (27490737952923292903344701440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (10738569512860661290369024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1617102232524899582549688320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-13729311077081894342011751033979 : Int) * 10738569512860661290369024 + (397139921259501327703125 : Int) * 27490737952923292903344701440000) * (1617102232524899582549688320000 : Int) = (-747801934038680643711279472587 : Int) * 27490737952923292903344701440000 * 10738569512860661290369024 := rfl
  have hBridge57 : ((q11EdgeS000G013082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G013082Y * q11EdgeS000G013082P00AtanValue.lo)) = N3.frac (-747801934038680643711279472587) (1617102232524899582549688320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1689671214045 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-509352041507 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082P00LogValue.hi) - (1 : Rat)) = N3.frac (-509352041507) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (12501340258005845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (27490737952923292903344701440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (26954463628746060831 : Int) * (-509352041507 : Int) * (27490737952923292903344701440000 : Int) = (-13729311077027985414754258912317 : Int) * 12501340258005845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G013082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082P00LogValue.hi) - (1 : Rat))) = N3.frac (-13729311077027985414754258912317) (27490737952923292903344701440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (2500268051601169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (42954278051442645161476096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (59280886500000 : Int) * (857509273605 : Int) * (42954278051442645161476096 : Int) = (1588559685039857838515625 : Int) * 2500268051601169 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G013082Y * q11EdgeS000G013082P00AtanValue.hi) = N3.frac (1588559685039857838515625) (42954278051442645161476096) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (27490737952923292903344701440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (42954278051442645161476096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (27490737952923292903344701440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-13729311077027985414754258912317 : Int) * 42954278051442645161476096 + (1588559685039857838515625 : Int) * 27490737952923292903344701440000) * (27490737952923292903344701440000 : Int) = (-12712632878602476398104258912317 : Int) * 27490737952923292903344701440000 * 42954278051442645161476096 := rfl
  have hBridge77 : ((q11EdgeS000G013082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G013082Y * q11EdgeS000G013082P00AtanValue.hi)) = N3.frac (-12712632878602476398104258912317) (27490737952923292903344701440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1617102232524899582549688320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-508450798727 : Int) * 1617102232524899582549688320000 ≤ (-747801934038680643711279472587 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1589334348445506793115628863488 rfl
  have hInt80 : (-747801934038680643711279472587 : Int) * 1099511627776 < ((-508450798727 : Int)+1) * 1617102232524899582549688320000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27767884079392789434059456511 rfl
  have hBridge81 : (rdn ((q11EdgeS000G013082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G013082Y * q11EdgeS000G013082P00AtanValue.lo))) = N3.frac (-508450798727) 1099511627776 := root129_rdn_cert (-508450798727 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (27490737952923292903344701440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-508450798723 : Int)-1) * 27490737952923292903344701440000 < (-12712632878602476398104258912317 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5123562905579261021493036843007 rfl
  have hInt84 : (-12712632878602476398104258912317 : Int) * 1099511627776 ≤ (-508450798723 : Int) * 27490737952923292903344701440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22367175047344031881851664596992 rfl
  have hBridge85 : (rup ((q11EdgeS000G013082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G013082Y * q11EdgeS000G013082P00AtanValue.hi))) = N3.frac (-508450798723) 1099511627776 := root129_rup_cert (-508450798723 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G013082P00.g.lo = N3.frac (-508450798727) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-508450798727 : Int) * 1099511627776 = (-508450798727 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G013082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G013082Y * q11EdgeS000G013082P00AtanValue.lo))) = q11EdgeS000G013082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G013082P00.g.hi = N3.frac (-508450798723) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-508450798723 : Int) * 1099511627776 = (-508450798723 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G013082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G013082Y * q11EdgeS000G013082P00AtanValue.hi))) = q11EdgeS000G013082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G013082P00.l.lo = N3.frac (1689671214043) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1689671214043 : Int) * 2199023255552 = (1689671214043 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082P00LogValue.lo) = q11EdgeS000G013082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G013082P00.l.hi = N3.frac (1689671214045) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1689671214045 : Int) * 2199023255552 = (1689671214045 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082P00LogValue.hi) = q11EdgeS000G013082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G013082P00.a.lo = N3.frac (214377318401) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (214377318401 : Int) * 137438953472 = (214377318401 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS000G013082P00AtanValue.lo = q11EdgeS000G013082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G013082P00.a.hi = N3.frac (857509273605) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (857509273605 : Int) * 549755813888 = (857509273605 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G013082P00AtanValue.hi = q11EdgeS000G013082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G013082P00_exact : edge (q11EdgeS000G013082X - pinnedEdge 0) q11EdgeS000G013082Y = q11EdgeS000G013082P00 := by
  rw [q11EdgeS000G013082P00U_exact]
  exact q11EdgeS000G013082P00AtU_exact

end Li2Lean.P0.Q11Data
end
