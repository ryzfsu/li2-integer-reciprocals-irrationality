/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G002.Coordinates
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
def q11EdgeS001G002082F02U : Rat := ((6136123247047551460709 : Rat) / 1251329154416355205000)
def q11EdgeS001G002082F02LogArgument : Rat := ((37660721276300896669148490145661559570782681 : Rat) / 1565824652692350529045644796730592025000000)
def q11EdgeS001G002082F02AtanArgument : Rat := ((6136123247047551460709 : Rat) / 93342237725000000000)
theorem q11EdgeS001G002082F02U_exact : q11EdgeS001G002082X + frequencyEdge 2 = q11EdgeS001G002082F02U := by
  have hBridge1 : q11EdgeS001G002082X = N3.frac (3007800361006663448209) (1251329154416355205000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1251329154416355205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1251329154416355205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007800361006663448209 : Int) * 2 + (5 : Int) * 1251329154416355205000) * (1251329154416355205000 : Int) = (6136123247047551460709 : Int) * 1251329154416355205000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G002082X + frequencyEdge 2) = N3.frac (6136123247047551460709) (1251329154416355205000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G002082F02U = N3.frac (6136123247047551460709) (1251329154416355205000) := rfl
  have hInt9 : (1251329154416355205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1251329154416355205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (6136123247047551460709 : Int) * 1251329154416355205000 = (6136123247047551460709 : Int) * 1251329154416355205000 := rfl
  have hBridge12 : (q11EdgeS001G002082X + frequencyEdge 2) = q11EdgeS001G002082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G002082F02LogArgument_exact : q11EdgeS001G002082F02U ^ 2 + q11EdgeS001G002082Y ^ 2 = q11EdgeS001G002082F02LogArgument := by
  have hBridge1 : q11EdgeS001G002082F02U = N3.frac (6136123247047551460709) (1251329154416355205000) := rfl
  have hInt2 : (1251329154416355205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1251329154416355205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1565824652692350529045644796730592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6136123247047551460709 : Int) * (6136123247047551460709 : Int) * (1565824652692350529045644796730592025000000 : Int) = (37652008502957386255972865145661559570782681 : Int) * 1251329154416355205000 * 1251329154416355205000 := rfl
  have hBridge6 : (q11EdgeS001G002082F02U * q11EdgeS001G002082F02U) = N3.frac (37652008502957386255972865145661559570782681) (1565824652692350529045644796730592025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082F02U ^ 2) = (q11EdgeS001G002082F02U * q11EdgeS001G002082F02U) := pow_two q11EdgeS001G002082F02U
  have hBridge8 : (q11EdgeS001G002082F02U ^ 2) = N3.frac (37652008502957386255972865145661559570782681) (1565824652692350529045644796730592025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082Y = N3.frac (18668447545000000) (250265830883271041) := rfl
  have hInt10 : (250265830883271041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250265830883271041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62632986107694021161825791869223681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (18668447545000000 : Int) * (18668447545000000 : Int) * (62632986107694021161825791869223681 : Int) = (348510933740416527025000000000000 : Int) * 250265830883271041 * 250265830883271041 := rfl
  have hBridge14 : (q11EdgeS001G002082Y * q11EdgeS001G002082Y) = N3.frac (348510933740416527025000000000000) (62632986107694021161825791869223681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G002082Y ^ 2) = (q11EdgeS001G002082Y * q11EdgeS001G002082Y) := pow_two q11EdgeS001G002082Y
  have hBridge16 : (q11EdgeS001G002082Y ^ 2) = N3.frac (348510933740416527025000000000000) (62632986107694021161825791869223681) := hBridge15.trans hBridge14
  have hInt17 : (1565824652692350529045644796730592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62632986107694021161825791869223681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1565824652692350529045644796730592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((37652008502957386255972865145661559570782681 : Int) * 62632986107694021161825791869223681 + (348510933740416527025000000000000 : Int) * 1565824652692350529045644796730592025000000) * (1565824652692350529045644796730592025000000 : Int) = (37660721276300896669148490145661559570782681 : Int) * 1565824652692350529045644796730592025000000 * 62632986107694021161825791869223681 := rfl
  have hBridge21 : ((q11EdgeS001G002082F02U ^ 2) + (q11EdgeS001G002082Y ^ 2)) = N3.frac (37660721276300896669148490145661559570782681) (1565824652692350529045644796730592025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G002082F02LogArgument = N3.frac (37660721276300896669148490145661559570782681) (1565824652692350529045644796730592025000000) := rfl
  have hInt23 : (1565824652692350529045644796730592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1565824652692350529045644796730592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37660721276300896669148490145661559570782681 : Int) * 1565824652692350529045644796730592025000000 = (37660721276300896669148490145661559570782681 : Int) * 1565824652692350529045644796730592025000000 := rfl
  have hBridge26 : ((q11EdgeS001G002082F02U ^ 2) + (q11EdgeS001G002082Y ^ 2)) = q11EdgeS001G002082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G002082F02AtanArgument_exact : q11EdgeS001G002082F02U / q11EdgeS001G002082Y = q11EdgeS001G002082F02AtanArgument := by
  have hBridge1 : q11EdgeS001G002082F02U = N3.frac (6136123247047551460709) (1251329154416355205000) := rfl
  have hBridge2 : q11EdgeS001G002082Y = N3.frac (18668447545000000) (250265830883271041) := rfl
  have hInt3 : (1251329154416355205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250265830883271041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (93342237725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (18668447545000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6136123247047551460709 : Int) * 250265830883271041 * (93342237725000000000 : Int) = (6136123247047551460709 : Int) * 1251329154416355205000 * (18668447545000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G002082F02U / q11EdgeS001G002082Y) = N3.frac (6136123247047551460709) (93342237725000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G002082F02AtanArgument = N3.frac (6136123247047551460709) (93342237725000000000) := rfl
  have hInt10 : (93342237725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (93342237725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6136123247047551460709 : Int) * 93342237725000000000 = (6136123247047551460709 : Int) * 93342237725000000000 := rfl
  have hBridge13 : (q11EdgeS001G002082F02U / q11EdgeS001G002082Y) = q11EdgeS001G002082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G002082F02LogK : Int := 5
def q11EdgeS001G002082F02LogDown : Rat := ((413204801565 : Rat) / 549755813888)
def q11EdgeS001G002082F02LogUp : Rat := ((826409603131 : Rat) / 1099511627776)
def q11EdgeS001G002082F02LogY : Rat := ((-136551012323 : Rat) / 962960615453)
theorem q11EdgeS001G002082F02LogK_exact : logRed q11EdgeS001G002082F02LogArgument = q11EdgeS001G002082F02LogK := by
  have hBridge1 : q11EdgeS001G002082F02LogArgument = N3.frac (37660721276300896669148490145661559570782681) (1565824652692350529045644796730592025000000) := rfl
  have hInt2 : (1565824652692350529045644796730592025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (591121897971846239203327868624968734327721 : Int) * 37660721276300896669148490145661559570782681 + (-14217477673223016373339879514391887555408653 : Int) * 1565824652692350529045644796730592025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G002082F02LogArgument.num = (37660721276300896669148490145661559570782681 : Int) ∧ q11EdgeS001G002082F02LogArgument.den = (1565824652692350529045644796730592025000000 : Nat) := N3.canonical hInt2 (591121897971846239203327868624968734327721) (-14217477673223016373339879514391887555408653) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 37660721276300896669148490145661559570782681 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (37660721276300896669148490145661559570782681 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 37660721276300896669148490145661559570782681 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1565824652692350529045644796730592025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1565824652692350529045644796730592025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1565824652692350529045644796730592025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (1565824652692350529045644796730592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25053194443077608464730316747689472400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37660721276300896669148490145661559570782681 : Int) * 1 * (25053194443077608464730316747689472400000000 : Int) = (37660721276300896669148490145661559570782681 : Int) * 1565824652692350529045644796730592025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS001G002082F02LogArgument / pow2z (4 : Int)) = N3.frac (37660721276300896669148490145661559570782681) (25053194443077608464730316747689472400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (25053194443077608464730316747689472400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25053194443077608464730316747689472399999999 rfl
  have hInt41 : (4 : Int) * 25053194443077608464730316747689472400000000 < (37660721276300896669148490145661559570782681 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12769386056592256148524203446226789112348042 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G002082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (144 : Int) - 140 = 4 := rfl
  have he : (Nat.log2 q11EdgeS001G002082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G002082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 37660721276300896669148490145661559570782681 : Int) - (Nat.log2 1565824652692350529045644796730592025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G002082F02LogArgument (4) he hBridge42
theorem q11EdgeS001G002082F02LogDown_exact : rdn (q11EdgeS001G002082F02LogArgument / pow2z q11EdgeS001G002082F02LogK) = q11EdgeS001G002082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G002082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G002082F02LogK]
  have hBridge8 : pow2z q11EdgeS001G002082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082F02LogArgument = N3.frac (37660721276300896669148490145661559570782681) (1565824652692350529045644796730592025000000) := rfl
  have hInt10 : (1565824652692350529045644796730592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50106388886155216929460633495378944800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37660721276300896669148490145661559570782681 : Int) * 1 * (50106388886155216929460633495378944800000000 : Int) = (37660721276300896669148490145661559570782681 : Int) * 1565824652692350529045644796730592025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G002082F02LogArgument / pow2z q11EdgeS001G002082F02LogK) = N3.frac (37660721276300896669148490145661559570782681) (50106388886155216929460633495378944800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50106388886155216929460633495378944800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (826409603130 : Int) * 50106388886155216929460633495378944800000000 ≤ (37660721276300896669148490145661559570782681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38859574409213588034538246935880252659347456 rfl
  have hInt18 : (37660721276300896669148490145661559570782681 : Int) * 1099511627776 < ((826409603130 : Int)+1) * 50106388886155216929460633495378944800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11246814476941628894922386559498692140652543 rfl
  have hBridge19 : (rdn (q11EdgeS001G002082F02LogArgument / pow2z q11EdgeS001G002082F02LogK)) = N3.frac (826409603130) 1099511627776 := root129_rdn_cert (826409603130 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G002082F02LogDown = N3.frac (413204801565) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (826409603130 : Int) * 549755813888 = (413204801565 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G002082F02LogArgument / pow2z q11EdgeS001G002082F02LogK)) = q11EdgeS001G002082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G002082F02LogUp_exact : rup (q11EdgeS001G002082F02LogArgument / pow2z q11EdgeS001G002082F02LogK) = q11EdgeS001G002082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G002082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G002082F02LogK]
  have hBridge8 : pow2z q11EdgeS001G002082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082F02LogArgument = N3.frac (37660721276300896669148490145661559570782681) (1565824652692350529045644796730592025000000) := rfl
  have hInt10 : (1565824652692350529045644796730592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50106388886155216929460633495378944800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37660721276300896669148490145661559570782681 : Int) * 1 * (50106388886155216929460633495378944800000000 : Int) = (37660721276300896669148490145661559570782681 : Int) * 1565824652692350529045644796730592025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G002082F02LogArgument / pow2z q11EdgeS001G002082F02LogK) = N3.frac (37660721276300896669148490145661559570782681) (50106388886155216929460633495378944800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50106388886155216929460633495378944800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((826409603131 : Int)-1) * 50106388886155216929460633495378944800000000 < (37660721276300896669148490145661559570782681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38859574409213588034538246935880252659347455 rfl
  have hInt18 : (37660721276300896669148490145661559570782681 : Int) * 1099511627776 ≤ (826409603131 : Int) * 50106388886155216929460633495378944800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11246814476941628894922386559498692140652544 rfl
  have hBridge19 : (rup (q11EdgeS001G002082F02LogArgument / pow2z q11EdgeS001G002082F02LogK)) = N3.frac (826409603131) 1099511627776 := root129_rup_cert (826409603131 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G002082F02LogUp = N3.frac (826409603131) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (826409603131 : Int) * 1099511627776 = (826409603131 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G002082F02LogArgument / pow2z q11EdgeS001G002082F02LogK)) = q11EdgeS001G002082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G002082F02LogY_exact : logCoordinate q11EdgeS001G002082F02LogDown = q11EdgeS001G002082F02LogY := by
  have hBridge1 : q11EdgeS001G002082F02LogDown = N3.frac (413204801565) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((413204801565 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-136551012323 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G002082F02LogDown - (1 : Rat)) = N3.frac (-136551012323) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((413204801565 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (962960615453 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G002082F02LogDown + (1 : Rat)) = N3.frac (962960615453) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (962960615453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (962960615453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-136551012323 : Int) * 549755813888 * (962960615453 : Int) = (-136551012323 : Int) * 549755813888 * (962960615453 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G002082F02LogDown - (1 : Rat)) / (q11EdgeS001G002082F02LogDown + (1 : Rat))) = N3.frac (-136551012323) (962960615453) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G002082F02LogDown = ((q11EdgeS001G002082F02LogDown - (1 : Rat)) / (q11EdgeS001G002082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G002082F02LogDown = N3.frac (-136551012323) (962960615453) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G002082F02LogY = N3.frac (-136551012323) (962960615453) := rfl
  have hInt23 : (962960615453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (962960615453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-136551012323 : Int) * 962960615453 = (-136551012323 : Int) * 962960615453 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G002082F02LogDown = q11EdgeS001G002082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G002082F02LogH0 : Rat := ((217436497618378994046536849583717513592219364072720452775868934286564164719440778399502539108577110440395722731514335425892 : Rat) / 215971181754369130806000832884185202505471041916244053559312056238533992815089028695325330159886380154929074285116601440435)
def q11EdgeS001G002082F02LogH1 : Rat := ((78585315878791740260632350771250124813748502085553231861564955541214852305898205497154638792955433 : Rat) / 232904969127834324125252868467363529424864964933050096026371768165255452335634578969664096002674715)
def q11EdgeS001G002082F02LogH2 : Rat := ((50966268811656215351351882422957107567753067052829398643458183834771232032 : Rat) / 251166494547090564978290784029315115839206065312382097743111159421916013635)
def q11EdgeS001G002082F02LogH3 : Rat := ((7861877798743419133821938081502224427605845554109 : Rat) / 54171972559716823403579103061777264800533007681903)
def q11EdgeS001G002082F02LogH4 : Rat := ((942549111522522804277660 : Rat) / 8345638322222584881556881)
def q11EdgeS001G002082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G002082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G002082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G002082F02LogP1 : Rat := ((18646178966436097856329 : Rat) / 927293146913620542395209)
def q11EdgeS001G002082F02LogP2 : Rat := ((347679990048363946507789160891922749125356241 : Rat) / 859872580312965450850461953361543885722746153681)
def q11EdgeS001G002082F02LogP3 : Rat := ((6482903317490515640434866977091417042804181630735663122398561499289 : Rat) / 797353950943144650724732647712111478854622429563117770613051299752114329)
def q11EdgeS001G002082F02LogP4 : Rat := ((120881375480030452878716412083832476364727092503698740863010923043628287169767205157650081 : Rat) / 739380854374077219445247201483693744205920523596984431829751644969064928049633584030679669849761)
def q11EdgeS001G002082F02LogP5 : Rat := ((2253975760909608092223518335924592623798535991354212782870530867078322007535358816104223146997612998819193212649 : Rat) / 685622799220219462876193120267254611128479498146806519235911289646139659730441360937540730666305968745806585032116195049)
def q11EdgeS001G002082F02LogP6 : Rat := ((42028035423929533434071762489990648825405952977014027342446942827302717733759782924937781471690100588240144600050744309231495547505521 : Rat) / 635773323084642726242993710885099040275412113571955485417826317609434027797940850552676272504079128270067677471226525590809394345602705887120241)
theorem q11EdgeS001G002082F02LogH6_exact : hsum (q11EdgeS001G002082F02LogY ^ 2) 6 0 = q11EdgeS001G002082F02LogH6 := by
  have hBridge1 : q11EdgeS001G002082F02LogY = N3.frac (-136551012323) (962960615453) := rfl
  have hInt2 : (962960615453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (962960615453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (927293146913620542395209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-136551012323 : Int) * (-136551012323 : Int) * (927293146913620542395209 : Int) = (18646178966436097856329 : Int) * 962960615453 * 962960615453 := rfl
  have hBridge6 : (q11EdgeS001G002082F02LogY * q11EdgeS001G002082F02LogY) = N3.frac (18646178966436097856329) (927293146913620542395209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082F02LogY ^ 2) = (q11EdgeS001G002082F02LogY * q11EdgeS001G002082F02LogY) := pow_two q11EdgeS001G002082F02LogY
  have hBridge8 : (q11EdgeS001G002082F02LogY ^ 2) = N3.frac (18646178966436097856329) (927293146913620542395209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G002082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G002082F02LogH5_exact : hsum (q11EdgeS001G002082F02LogY ^ 2) 5 1 = q11EdgeS001G002082F02LogH5 := by
  have hBridge1 : q11EdgeS001G002082F02LogY = N3.frac (-136551012323) (962960615453) := rfl
  have hInt2 : (962960615453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (962960615453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (927293146913620542395209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-136551012323 : Int) * (-136551012323 : Int) * (927293146913620542395209 : Int) = (18646178966436097856329 : Int) * 962960615453 * 962960615453 := rfl
  have hBridge6 : (q11EdgeS001G002082F02LogY * q11EdgeS001G002082F02LogY) = N3.frac (18646178966436097856329) (927293146913620542395209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082F02LogY ^ 2) = (q11EdgeS001G002082F02LogY * q11EdgeS001G002082F02LogY) := pow_two q11EdgeS001G002082F02LogY
  have hBridge8 : (q11EdgeS001G002082F02LogY ^ 2) = N3.frac (18646178966436097856329) (927293146913620542395209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G002082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (927293146913620542395209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18646178966436097856329 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 927293146913620542395209 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G002082F02LogY ^ 2) * q11EdgeS001G002082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G002082F02LogY ^ 2) * q11EdgeS001G002082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G002082F02LogY ^ 2) * q11EdgeS001G002082F02LogH6)) = q11EdgeS001G002082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G002082F02LogY ^ 2) 5 0 q11EdgeS001G002082F02LogH6 q11EdgeS001G002082F02LogH5 q11EdgeS001G002082F02LogH6_exact hBridge32
theorem q11EdgeS001G002082F02LogH4_exact : hsum (q11EdgeS001G002082F02LogY ^ 2) 4 2 = q11EdgeS001G002082F02LogH4 := by
  have hBridge1 : q11EdgeS001G002082F02LogY = N3.frac (-136551012323) (962960615453) := rfl
  have hInt2 : (962960615453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (962960615453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (927293146913620542395209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-136551012323 : Int) * (-136551012323 : Int) * (927293146913620542395209 : Int) = (18646178966436097856329 : Int) * 962960615453 * 962960615453 := rfl
  have hBridge6 : (q11EdgeS001G002082F02LogY * q11EdgeS001G002082F02LogY) = N3.frac (18646178966436097856329) (927293146913620542395209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082F02LogY ^ 2) = (q11EdgeS001G002082F02LogY * q11EdgeS001G002082F02LogY) := pow_two q11EdgeS001G002082F02LogY
  have hBridge8 : (q11EdgeS001G002082F02LogY ^ 2) = N3.frac (18646178966436097856329) (927293146913620542395209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082F02LogH4 = N3.frac (942549111522522804277660) (8345638322222584881556881) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G002082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (927293146913620542395209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (927293146913620542395209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18646178966436097856329 : Int) * (1 : Int) * (927293146913620542395209 : Int) = (1695107178766917986939 : Int) * 927293146913620542395209 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G002082F02LogY ^ 2) * q11EdgeS001G002082F02LogH5) = N3.frac (1695107178766917986939) (927293146913620542395209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (927293146913620542395209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8345638322222584881556881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 927293146913620542395209 + (1695107178766917986939 : Int) * 9) * (8345638322222584881556881 : Int) = (942549111522522804277660 : Int) * 9 * 927293146913620542395209 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G002082F02LogY ^ 2) * q11EdgeS001G002082F02LogH5)) = N3.frac (942549111522522804277660) (8345638322222584881556881) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8345638322222584881556881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8345638322222584881556881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (942549111522522804277660 : Int) * 8345638322222584881556881 = (942549111522522804277660 : Int) * 8345638322222584881556881 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G002082F02LogY ^ 2) * q11EdgeS001G002082F02LogH5)) = q11EdgeS001G002082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G002082F02LogY ^ 2) 4 1 q11EdgeS001G002082F02LogH5 q11EdgeS001G002082F02LogH4 q11EdgeS001G002082F02LogH5_exact hBridge32
theorem q11EdgeS001G002082F02LogH3_exact : hsum (q11EdgeS001G002082F02LogY ^ 2) 3 3 = q11EdgeS001G002082F02LogH3 := by
  have hBridge1 : q11EdgeS001G002082F02LogY = N3.frac (-136551012323) (962960615453) := rfl
  have hInt2 : (962960615453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (962960615453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (927293146913620542395209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-136551012323 : Int) * (-136551012323 : Int) * (927293146913620542395209 : Int) = (18646178966436097856329 : Int) * 962960615453 * 962960615453 := rfl
  have hBridge6 : (q11EdgeS001G002082F02LogY * q11EdgeS001G002082F02LogY) = N3.frac (18646178966436097856329) (927293146913620542395209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082F02LogY ^ 2) = (q11EdgeS001G002082F02LogY * q11EdgeS001G002082F02LogY) := pow_two q11EdgeS001G002082F02LogY
  have hBridge8 : (q11EdgeS001G002082F02LogY ^ 2) = N3.frac (18646178966436097856329) (927293146913620542395209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082F02LogH3 = N3.frac (7861877798743419133821938081502224427605845554109) (54171972559716823403579103061777264800533007681903) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G002082F02LogH4 = N3.frac (942549111522522804277660) (8345638322222584881556881) := rfl
  have hInt19 : (927293146913620542395209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8345638322222584881556881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7738853222816689057654157580253894971504715383129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18646178966436097856329 : Int) * (942549111522522804277660 : Int) * (7738853222816689057654157580253894971504715383129 : Int) = (17574939418104296595397214464047065157304310140 : Int) * 927293146913620542395209 * 8345638322222584881556881 := rfl
  have hBridge23 : ((q11EdgeS001G002082F02LogY ^ 2) * q11EdgeS001G002082F02LogH4) = N3.frac (17574939418104296595397214464047065157304310140) (7738853222816689057654157580253894971504715383129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7738853222816689057654157580253894971504715383129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (54171972559716823403579103061777264800533007681903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7738853222816689057654157580253894971504715383129 + (17574939418104296595397214464047065157304310140 : Int) * 7) * (54171972559716823403579103061777264800533007681903 : Int) = (7861877798743419133821938081502224427605845554109 : Int) * 7 * 7738853222816689057654157580253894971504715383129 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G002082F02LogY ^ 2) * q11EdgeS001G002082F02LogH4)) = N3.frac (7861877798743419133821938081502224427605845554109) (54171972559716823403579103061777264800533007681903) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (54171972559716823403579103061777264800533007681903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (54171972559716823403579103061777264800533007681903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7861877798743419133821938081502224427605845554109 : Int) * 54171972559716823403579103061777264800533007681903 = (7861877798743419133821938081502224427605845554109 : Int) * 54171972559716823403579103061777264800533007681903 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G002082F02LogY ^ 2) * q11EdgeS001G002082F02LogH4)) = q11EdgeS001G002082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G002082F02LogY ^ 2) 3 2 q11EdgeS001G002082F02LogH4 q11EdgeS001G002082F02LogH3 q11EdgeS001G002082F02LogH4_exact hBridge32
theorem q11EdgeS001G002082F02LogH2_exact : hsum (q11EdgeS001G002082F02LogY ^ 2) 2 4 = q11EdgeS001G002082F02LogH2 := by
  have hBridge1 : q11EdgeS001G002082F02LogY = N3.frac (-136551012323) (962960615453) := rfl
  have hInt2 : (962960615453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (962960615453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (927293146913620542395209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-136551012323 : Int) * (-136551012323 : Int) * (927293146913620542395209 : Int) = (18646178966436097856329 : Int) * 962960615453 * 962960615453 := rfl
  have hBridge6 : (q11EdgeS001G002082F02LogY * q11EdgeS001G002082F02LogY) = N3.frac (18646178966436097856329) (927293146913620542395209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082F02LogY ^ 2) = (q11EdgeS001G002082F02LogY * q11EdgeS001G002082F02LogY) := pow_two q11EdgeS001G002082F02LogY
  have hBridge8 : (q11EdgeS001G002082F02LogY ^ 2) = N3.frac (18646178966436097856329) (927293146913620542395209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082F02LogH2 = N3.frac (50966268811656215351351882422957107567753067052829398643458183834771232032) (251166494547090564978290784029315115839206065312382097743111159421916013635) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G002082F02LogH3 = N3.frac (7861877798743419133821938081502224427605845554109) (54171972559716823403579103061777264800533007681903) := rfl
  have hInt19 : (927293146913620542395209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (54171972559716823403579103061777264800533007681903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (50233298909418112995658156805863023167841213062476419548622231884383202727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18646178966436097856329 : Int) * (7861877798743419133821938081502224427605845554109 : Int) * (50233298909418112995658156805863023167841213062476419548622231884383202727 : Int) = (146593980447620471138745123418816879982370798070595818967190390077605861 : Int) * 927293146913620542395209 * 54171972559716823403579103061777264800533007681903 := rfl
  have hBridge23 : ((q11EdgeS001G002082F02LogY ^ 2) * q11EdgeS001G002082F02LogH3) = N3.frac (146593980447620471138745123418816879982370798070595818967190390077605861) (50233298909418112995658156805863023167841213062476419548622231884383202727) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (50233298909418112995658156805863023167841213062476419548622231884383202727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (251166494547090564978290784029315115839206065312382097743111159421916013635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 50233298909418112995658156805863023167841213062476419548622231884383202727 + (146593980447620471138745123418816879982370798070595818967190390077605861 : Int) * 5) * (251166494547090564978290784029315115839206065312382097743111159421916013635 : Int) = (50966268811656215351351882422957107567753067052829398643458183834771232032 : Int) * 5 * 50233298909418112995658156805863023167841213062476419548622231884383202727 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G002082F02LogY ^ 2) * q11EdgeS001G002082F02LogH3)) = N3.frac (50966268811656215351351882422957107567753067052829398643458183834771232032) (251166494547090564978290784029315115839206065312382097743111159421916013635) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (251166494547090564978290784029315115839206065312382097743111159421916013635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (251166494547090564978290784029315115839206065312382097743111159421916013635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (50966268811656215351351882422957107567753067052829398643458183834771232032 : Int) * 251166494547090564978290784029315115839206065312382097743111159421916013635 = (50966268811656215351351882422957107567753067052829398643458183834771232032 : Int) * 251166494547090564978290784029315115839206065312382097743111159421916013635 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G002082F02LogY ^ 2) * q11EdgeS001G002082F02LogH3)) = q11EdgeS001G002082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G002082F02LogY ^ 2) 2 3 q11EdgeS001G002082F02LogH3 q11EdgeS001G002082F02LogH2 q11EdgeS001G002082F02LogH3_exact hBridge32
theorem q11EdgeS001G002082F02LogH1_exact : hsum (q11EdgeS001G002082F02LogY ^ 2) 1 5 = q11EdgeS001G002082F02LogH1 := by
  have hBridge1 : q11EdgeS001G002082F02LogY = N3.frac (-136551012323) (962960615453) := rfl
  have hInt2 : (962960615453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (962960615453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (927293146913620542395209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-136551012323 : Int) * (-136551012323 : Int) * (927293146913620542395209 : Int) = (18646178966436097856329 : Int) * 962960615453 * 962960615453 := rfl
  have hBridge6 : (q11EdgeS001G002082F02LogY * q11EdgeS001G002082F02LogY) = N3.frac (18646178966436097856329) (927293146913620542395209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082F02LogY ^ 2) = (q11EdgeS001G002082F02LogY * q11EdgeS001G002082F02LogY) := pow_two q11EdgeS001G002082F02LogY
  have hBridge8 : (q11EdgeS001G002082F02LogY ^ 2) = N3.frac (18646178966436097856329) (927293146913620542395209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082F02LogH1 = N3.frac (78585315878791740260632350771250124813748502085553231861564955541214852305898205497154638792955433) (232904969127834324125252868467363529424864964933050096026371768165255452335634578969664096002674715) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G002082F02LogH2 = N3.frac (50966268811656215351351882422957107567753067052829398643458183834771232032) (251166494547090564978290784029315115839206065312382097743111159421916013635) := rfl
  have hInt19 : (927293146913620542395209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (251166494547090564978290784029315115839206065312382097743111159421916013635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (232904969127834324125252868467363529424864964933050096026371768165255452335634578969664096002674715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18646178966436097856329 : Int) * (50966268811656215351351882422957107567753067052829398643458183834771232032 : Int) * (232904969127834324125252868467363529424864964933050096026371768165255452335634578969664096002674715 : Int) = (950326169513632218881394615462281672126847107869866519441032819463034860686679173933273458730528 : Int) * 927293146913620542395209 * 251166494547090564978290784029315115839206065312382097743111159421916013635 := rfl
  have hBridge23 : ((q11EdgeS001G002082F02LogY ^ 2) * q11EdgeS001G002082F02LogH2) = N3.frac (950326169513632218881394615462281672126847107869866519441032819463034860686679173933273458730528) (232904969127834324125252868467363529424864964933050096026371768165255452335634578969664096002674715) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (232904969127834324125252868467363529424864964933050096026371768165255452335634578969664096002674715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (232904969127834324125252868467363529424864964933050096026371768165255452335634578969664096002674715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 232904969127834324125252868467363529424864964933050096026371768165255452335634578969664096002674715 + (950326169513632218881394615462281672126847107869866519441032819463034860686679173933273458730528 : Int) * 3) * (232904969127834324125252868467363529424864964933050096026371768165255452335634578969664096002674715 : Int) = (78585315878791740260632350771250124813748502085553231861564955541214852305898205497154638792955433 : Int) * 3 * 232904969127834324125252868467363529424864964933050096026371768165255452335634578969664096002674715 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G002082F02LogY ^ 2) * q11EdgeS001G002082F02LogH2)) = N3.frac (78585315878791740260632350771250124813748502085553231861564955541214852305898205497154638792955433) (232904969127834324125252868467363529424864964933050096026371768165255452335634578969664096002674715) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (232904969127834324125252868467363529424864964933050096026371768165255452335634578969664096002674715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (232904969127834324125252868467363529424864964933050096026371768165255452335634578969664096002674715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (78585315878791740260632350771250124813748502085553231861564955541214852305898205497154638792955433 : Int) * 232904969127834324125252868467363529424864964933050096026371768165255452335634578969664096002674715 = (78585315878791740260632350771250124813748502085553231861564955541214852305898205497154638792955433 : Int) * 232904969127834324125252868467363529424864964933050096026371768165255452335634578969664096002674715 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G002082F02LogY ^ 2) * q11EdgeS001G002082F02LogH2)) = q11EdgeS001G002082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G002082F02LogY ^ 2) 1 4 q11EdgeS001G002082F02LogH2 q11EdgeS001G002082F02LogH1 q11EdgeS001G002082F02LogH2_exact hBridge32
theorem q11EdgeS001G002082F02LogH0_exact : hsum (q11EdgeS001G002082F02LogY ^ 2) 0 6 = q11EdgeS001G002082F02LogH0 := by
  have hBridge1 : q11EdgeS001G002082F02LogY = N3.frac (-136551012323) (962960615453) := rfl
  have hInt2 : (962960615453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (962960615453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (927293146913620542395209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-136551012323 : Int) * (-136551012323 : Int) * (927293146913620542395209 : Int) = (18646178966436097856329 : Int) * 962960615453 * 962960615453 := rfl
  have hBridge6 : (q11EdgeS001G002082F02LogY * q11EdgeS001G002082F02LogY) = N3.frac (18646178966436097856329) (927293146913620542395209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082F02LogY ^ 2) = (q11EdgeS001G002082F02LogY * q11EdgeS001G002082F02LogY) := pow_two q11EdgeS001G002082F02LogY
  have hBridge8 : (q11EdgeS001G002082F02LogY ^ 2) = N3.frac (18646178966436097856329) (927293146913620542395209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082F02LogH0 = N3.frac (217436497618378994046536849583717513592219364072720452775868934286564164719440778399502539108577110440395722731514335425892) (215971181754369130806000832884185202505471041916244053559312056238533992815089028695325330159886380154929074285116601440435) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G002082F02LogH1 = N3.frac (78585315878791740260632350771250124813748502085553231861564955541214852305898205497154638792955433) (232904969127834324125252868467363529424864964933050096026371768165255452335634578969664096002674715) := rfl
  have hInt19 : (927293146913620542395209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (232904969127834324125252868467363529424864964933050096026371768165255452335634578969664096002674715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (215971181754369130806000832884185202505471041916244053559312056238533992815089028695325330159886380154929074285116601440435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18646178966436097856329 : Int) * (78585315878791740260632350771250124813748502085553231861564955541214852305898205497154638792955433 : Int) * (215971181754369130806000832884185202505471041916244053559312056238533992815089028695325330159886380154929074285116601440435 : Int) = (1465315864009863240536016699532311086748322156476399216556878048030171904351749704177208948690730285466648446397733985457 : Int) * 927293146913620542395209 * 232904969127834324125252868467363529424864964933050096026371768165255452335634578969664096002674715 := rfl
  have hBridge23 : ((q11EdgeS001G002082F02LogY ^ 2) * q11EdgeS001G002082F02LogH1) = N3.frac (1465315864009863240536016699532311086748322156476399216556878048030171904351749704177208948690730285466648446397733985457) (215971181754369130806000832884185202505471041916244053559312056238533992815089028695325330159886380154929074285116601440435) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (215971181754369130806000832884185202505471041916244053559312056238533992815089028695325330159886380154929074285116601440435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (215971181754369130806000832884185202505471041916244053559312056238533992815089028695325330159886380154929074285116601440435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 215971181754369130806000832884185202505471041916244053559312056238533992815089028695325330159886380154929074285116601440435 + (1465315864009863240536016699532311086748322156476399216556878048030171904351749704177208948690730285466648446397733985457 : Int) * 1) * (215971181754369130806000832884185202505471041916244053559312056238533992815089028695325330159886380154929074285116601440435 : Int) = (217436497618378994046536849583717513592219364072720452775868934286564164719440778399502539108577110440395722731514335425892 : Int) * 1 * 215971181754369130806000832884185202505471041916244053559312056238533992815089028695325330159886380154929074285116601440435 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G002082F02LogY ^ 2) * q11EdgeS001G002082F02LogH1)) = N3.frac (217436497618378994046536849583717513592219364072720452775868934286564164719440778399502539108577110440395722731514335425892) (215971181754369130806000832884185202505471041916244053559312056238533992815089028695325330159886380154929074285116601440435) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (215971181754369130806000832884185202505471041916244053559312056238533992815089028695325330159886380154929074285116601440435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (215971181754369130806000832884185202505471041916244053559312056238533992815089028695325330159886380154929074285116601440435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (217436497618378994046536849583717513592219364072720452775868934286564164719440778399502539108577110440395722731514335425892 : Int) * 215971181754369130806000832884185202505471041916244053559312056238533992815089028695325330159886380154929074285116601440435 = (217436497618378994046536849583717513592219364072720452775868934286564164719440778399502539108577110440395722731514335425892 : Int) * 215971181754369130806000832884185202505471041916244053559312056238533992815089028695325330159886380154929074285116601440435 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G002082F02LogY ^ 2) * q11EdgeS001G002082F02LogH1)) = q11EdgeS001G002082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G002082F02LogY ^ 2) 0 5 q11EdgeS001G002082F02LogH1 q11EdgeS001G002082F02LogH0 q11EdgeS001G002082F02LogH1_exact hBridge32
theorem q11EdgeS001G002082F02LogP0_exact : (q11EdgeS001G002082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G002082F02LogP0 := by
  have hBridge1 : q11EdgeS001G002082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G002082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G002082F02LogP1_exact : (q11EdgeS001G002082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G002082F02LogP1 := by
  have hBridge1 : q11EdgeS001G002082F02LogP1 = N3.frac (18646178966436097856329) (927293146913620542395209) := rfl
  have hBridge2 : q11EdgeS001G002082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G002082F02LogY = N3.frac (-136551012323) (962960615453) := rfl
  have hInt4 : (962960615453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (962960615453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (927293146913620542395209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-136551012323 : Int) * (-136551012323 : Int) * (927293146913620542395209 : Int) = (18646178966436097856329 : Int) * 962960615453 * 962960615453 := rfl
  have hBridge8 : (q11EdgeS001G002082F02LogY * q11EdgeS001G002082F02LogY) = N3.frac (18646178966436097856329) (927293146913620542395209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082F02LogY ^ 2) = (q11EdgeS001G002082F02LogY * q11EdgeS001G002082F02LogY) := pow_two q11EdgeS001G002082F02LogY
  have hBridge10 : (q11EdgeS001G002082F02LogY ^ 2) = N3.frac (18646178966436097856329) (927293146913620542395209) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (927293146913620542395209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (927293146913620542395209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (18646178966436097856329 : Int) * (927293146913620542395209 : Int) = (18646178966436097856329 : Int) * 1 * 927293146913620542395209 := rfl
  have hBridge15 : (q11EdgeS001G002082F02LogP0 * (q11EdgeS001G002082F02LogY ^ 2)) = N3.frac (18646178966436097856329) (927293146913620542395209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (927293146913620542395209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (927293146913620542395209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18646178966436097856329 : Int) * 927293146913620542395209 = (18646178966436097856329 : Int) * 927293146913620542395209 := rfl
  have hBridge19 : (q11EdgeS001G002082F02LogP0 * (q11EdgeS001G002082F02LogY ^ 2)) = q11EdgeS001G002082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082F02LogY ^ 2) 0 q11EdgeS001G002082F02LogP0 q11EdgeS001G002082F02LogP1 q11EdgeS001G002082F02LogP0_exact hBridge19
theorem q11EdgeS001G002082F02LogP2_exact : (q11EdgeS001G002082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G002082F02LogP2 := by
  have hBridge1 : q11EdgeS001G002082F02LogP2 = N3.frac (347679990048363946507789160891922749125356241) (859872580312965450850461953361543885722746153681) := rfl
  have hBridge2 : q11EdgeS001G002082F02LogP1 = N3.frac (18646178966436097856329) (927293146913620542395209) := rfl
  have hBridge3 : q11EdgeS001G002082F02LogY = N3.frac (-136551012323) (962960615453) := rfl
  have hInt4 : (962960615453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (962960615453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (927293146913620542395209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-136551012323 : Int) * (-136551012323 : Int) * (927293146913620542395209 : Int) = (18646178966436097856329 : Int) * 962960615453 * 962960615453 := rfl
  have hBridge8 : (q11EdgeS001G002082F02LogY * q11EdgeS001G002082F02LogY) = N3.frac (18646178966436097856329) (927293146913620542395209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082F02LogY ^ 2) = (q11EdgeS001G002082F02LogY * q11EdgeS001G002082F02LogY) := pow_two q11EdgeS001G002082F02LogY
  have hBridge10 : (q11EdgeS001G002082F02LogY ^ 2) = N3.frac (18646178966436097856329) (927293146913620542395209) := hBridge9.trans hBridge8
  have hInt11 : (927293146913620542395209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (927293146913620542395209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (859872580312965450850461953361543885722746153681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18646178966436097856329 : Int) * (18646178966436097856329 : Int) * (859872580312965450850461953361543885722746153681 : Int) = (347679990048363946507789160891922749125356241 : Int) * 927293146913620542395209 * 927293146913620542395209 := rfl
  have hBridge15 : (q11EdgeS001G002082F02LogP1 * (q11EdgeS001G002082F02LogY ^ 2)) = N3.frac (347679990048363946507789160891922749125356241) (859872580312965450850461953361543885722746153681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (859872580312965450850461953361543885722746153681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (859872580312965450850461953361543885722746153681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (347679990048363946507789160891922749125356241 : Int) * 859872580312965450850461953361543885722746153681 = (347679990048363946507789160891922749125356241 : Int) * 859872580312965450850461953361543885722746153681 := rfl
  have hBridge19 : (q11EdgeS001G002082F02LogP1 * (q11EdgeS001G002082F02LogY ^ 2)) = q11EdgeS001G002082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082F02LogY ^ 2) 1 q11EdgeS001G002082F02LogP1 q11EdgeS001G002082F02LogP2 q11EdgeS001G002082F02LogP1_exact hBridge19
theorem q11EdgeS001G002082F02LogP3_exact : (q11EdgeS001G002082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G002082F02LogP3 := by
  have hBridge1 : q11EdgeS001G002082F02LogP3 = N3.frac (6482903317490515640434866977091417042804181630735663122398561499289) (797353950943144650724732647712111478854622429563117770613051299752114329) := rfl
  have hBridge2 : q11EdgeS001G002082F02LogP2 = N3.frac (347679990048363946507789160891922749125356241) (859872580312965450850461953361543885722746153681) := rfl
  have hBridge3 : q11EdgeS001G002082F02LogY = N3.frac (-136551012323) (962960615453) := rfl
  have hInt4 : (962960615453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (962960615453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (927293146913620542395209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-136551012323 : Int) * (-136551012323 : Int) * (927293146913620542395209 : Int) = (18646178966436097856329 : Int) * 962960615453 * 962960615453 := rfl
  have hBridge8 : (q11EdgeS001G002082F02LogY * q11EdgeS001G002082F02LogY) = N3.frac (18646178966436097856329) (927293146913620542395209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082F02LogY ^ 2) = (q11EdgeS001G002082F02LogY * q11EdgeS001G002082F02LogY) := pow_two q11EdgeS001G002082F02LogY
  have hBridge10 : (q11EdgeS001G002082F02LogY ^ 2) = N3.frac (18646178966436097856329) (927293146913620542395209) := hBridge9.trans hBridge8
  have hInt11 : (859872580312965450850461953361543885722746153681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (927293146913620542395209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (797353950943144650724732647712111478854622429563117770613051299752114329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (347679990048363946507789160891922749125356241 : Int) * (18646178966436097856329 : Int) * (797353950943144650724732647712111478854622429563117770613051299752114329 : Int) = (6482903317490515640434866977091417042804181630735663122398561499289 : Int) * 859872580312965450850461953361543885722746153681 * 927293146913620542395209 := rfl
  have hBridge15 : (q11EdgeS001G002082F02LogP2 * (q11EdgeS001G002082F02LogY ^ 2)) = N3.frac (6482903317490515640434866977091417042804181630735663122398561499289) (797353950943144650724732647712111478854622429563117770613051299752114329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (797353950943144650724732647712111478854622429563117770613051299752114329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (797353950943144650724732647712111478854622429563117770613051299752114329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6482903317490515640434866977091417042804181630735663122398561499289 : Int) * 797353950943144650724732647712111478854622429563117770613051299752114329 = (6482903317490515640434866977091417042804181630735663122398561499289 : Int) * 797353950943144650724732647712111478854622429563117770613051299752114329 := rfl
  have hBridge19 : (q11EdgeS001G002082F02LogP2 * (q11EdgeS001G002082F02LogY ^ 2)) = q11EdgeS001G002082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082F02LogY ^ 2) 2 q11EdgeS001G002082F02LogP2 q11EdgeS001G002082F02LogP3 q11EdgeS001G002082F02LogP2_exact hBridge19
theorem q11EdgeS001G002082F02LogP4_exact : (q11EdgeS001G002082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G002082F02LogP4 := by
  have hBridge1 : q11EdgeS001G002082F02LogP4 = N3.frac (120881375480030452878716412083832476364727092503698740863010923043628287169767205157650081) (739380854374077219445247201483693744205920523596984431829751644969064928049633584030679669849761) := rfl
  have hBridge2 : q11EdgeS001G002082F02LogP3 = N3.frac (6482903317490515640434866977091417042804181630735663122398561499289) (797353950943144650724732647712111478854622429563117770613051299752114329) := rfl
  have hBridge3 : q11EdgeS001G002082F02LogY = N3.frac (-136551012323) (962960615453) := rfl
  have hInt4 : (962960615453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (962960615453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (927293146913620542395209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-136551012323 : Int) * (-136551012323 : Int) * (927293146913620542395209 : Int) = (18646178966436097856329 : Int) * 962960615453 * 962960615453 := rfl
  have hBridge8 : (q11EdgeS001G002082F02LogY * q11EdgeS001G002082F02LogY) = N3.frac (18646178966436097856329) (927293146913620542395209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082F02LogY ^ 2) = (q11EdgeS001G002082F02LogY * q11EdgeS001G002082F02LogY) := pow_two q11EdgeS001G002082F02LogY
  have hBridge10 : (q11EdgeS001G002082F02LogY ^ 2) = N3.frac (18646178966436097856329) (927293146913620542395209) := hBridge9.trans hBridge8
  have hInt11 : (797353950943144650724732647712111478854622429563117770613051299752114329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (927293146913620542395209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (739380854374077219445247201483693744205920523596984431829751644969064928049633584030679669849761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6482903317490515640434866977091417042804181630735663122398561499289 : Int) * (18646178966436097856329 : Int) * (739380854374077219445247201483693744205920523596984431829751644969064928049633584030679669849761 : Int) = (120881375480030452878716412083832476364727092503698740863010923043628287169767205157650081 : Int) * 797353950943144650724732647712111478854622429563117770613051299752114329 * 927293146913620542395209 := rfl
  have hBridge15 : (q11EdgeS001G002082F02LogP3 * (q11EdgeS001G002082F02LogY ^ 2)) = N3.frac (120881375480030452878716412083832476364727092503698740863010923043628287169767205157650081) (739380854374077219445247201483693744205920523596984431829751644969064928049633584030679669849761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (739380854374077219445247201483693744205920523596984431829751644969064928049633584030679669849761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (739380854374077219445247201483693744205920523596984431829751644969064928049633584030679669849761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (120881375480030452878716412083832476364727092503698740863010923043628287169767205157650081 : Int) * 739380854374077219445247201483693744205920523596984431829751644969064928049633584030679669849761 = (120881375480030452878716412083832476364727092503698740863010923043628287169767205157650081 : Int) * 739380854374077219445247201483693744205920523596984431829751644969064928049633584030679669849761 := rfl
  have hBridge19 : (q11EdgeS001G002082F02LogP3 * (q11EdgeS001G002082F02LogY ^ 2)) = q11EdgeS001G002082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082F02LogY ^ 2) 3 q11EdgeS001G002082F02LogP3 q11EdgeS001G002082F02LogP4 q11EdgeS001G002082F02LogP3_exact hBridge19
theorem q11EdgeS001G002082F02LogP5_exact : (q11EdgeS001G002082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G002082F02LogP5 := by
  have hBridge1 : q11EdgeS001G002082F02LogP5 = N3.frac (2253975760909608092223518335924592623798535991354212782870530867078322007535358816104223146997612998819193212649) (685622799220219462876193120267254611128479498146806519235911289646139659730441360937540730666305968745806585032116195049) := rfl
  have hBridge2 : q11EdgeS001G002082F02LogP4 = N3.frac (120881375480030452878716412083832476364727092503698740863010923043628287169767205157650081) (739380854374077219445247201483693744205920523596984431829751644969064928049633584030679669849761) := rfl
  have hBridge3 : q11EdgeS001G002082F02LogY = N3.frac (-136551012323) (962960615453) := rfl
  have hInt4 : (962960615453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (962960615453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (927293146913620542395209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-136551012323 : Int) * (-136551012323 : Int) * (927293146913620542395209 : Int) = (18646178966436097856329 : Int) * 962960615453 * 962960615453 := rfl
  have hBridge8 : (q11EdgeS001G002082F02LogY * q11EdgeS001G002082F02LogY) = N3.frac (18646178966436097856329) (927293146913620542395209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082F02LogY ^ 2) = (q11EdgeS001G002082F02LogY * q11EdgeS001G002082F02LogY) := pow_two q11EdgeS001G002082F02LogY
  have hBridge10 : (q11EdgeS001G002082F02LogY ^ 2) = N3.frac (18646178966436097856329) (927293146913620542395209) := hBridge9.trans hBridge8
  have hInt11 : (739380854374077219445247201483693744205920523596984431829751644969064928049633584030679669849761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (927293146913620542395209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (685622799220219462876193120267254611128479498146806519235911289646139659730441360937540730666305968745806585032116195049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (120881375480030452878716412083832476364727092503698740863010923043628287169767205157650081 : Int) * (18646178966436097856329 : Int) * (685622799220219462876193120267254611128479498146806519235911289646139659730441360937540730666305968745806585032116195049 : Int) = (2253975760909608092223518335924592623798535991354212782870530867078322007535358816104223146997612998819193212649 : Int) * 739380854374077219445247201483693744205920523596984431829751644969064928049633584030679669849761 * 927293146913620542395209 := rfl
  have hBridge15 : (q11EdgeS001G002082F02LogP4 * (q11EdgeS001G002082F02LogY ^ 2)) = N3.frac (2253975760909608092223518335924592623798535991354212782870530867078322007535358816104223146997612998819193212649) (685622799220219462876193120267254611128479498146806519235911289646139659730441360937540730666305968745806585032116195049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (685622799220219462876193120267254611128479498146806519235911289646139659730441360937540730666305968745806585032116195049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (685622799220219462876193120267254611128479498146806519235911289646139659730441360937540730666305968745806585032116195049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2253975760909608092223518335924592623798535991354212782870530867078322007535358816104223146997612998819193212649 : Int) * 685622799220219462876193120267254611128479498146806519235911289646139659730441360937540730666305968745806585032116195049 = (2253975760909608092223518335924592623798535991354212782870530867078322007535358816104223146997612998819193212649 : Int) * 685622799220219462876193120267254611128479498146806519235911289646139659730441360937540730666305968745806585032116195049 := rfl
  have hBridge19 : (q11EdgeS001G002082F02LogP4 * (q11EdgeS001G002082F02LogY ^ 2)) = q11EdgeS001G002082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082F02LogY ^ 2) 4 q11EdgeS001G002082F02LogP4 q11EdgeS001G002082F02LogP5 q11EdgeS001G002082F02LogP4_exact hBridge19
theorem q11EdgeS001G002082F02LogP6_exact : (q11EdgeS001G002082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G002082F02LogP6 := by
  have hBridge1 : q11EdgeS001G002082F02LogP6 = N3.frac (42028035423929533434071762489990648825405952977014027342446942827302717733759782924937781471690100588240144600050744309231495547505521) (635773323084642726242993710885099040275412113571955485417826317609434027797940850552676272504079128270067677471226525590809394345602705887120241) := rfl
  have hBridge2 : q11EdgeS001G002082F02LogP5 = N3.frac (2253975760909608092223518335924592623798535991354212782870530867078322007535358816104223146997612998819193212649) (685622799220219462876193120267254611128479498146806519235911289646139659730441360937540730666305968745806585032116195049) := rfl
  have hBridge3 : q11EdgeS001G002082F02LogY = N3.frac (-136551012323) (962960615453) := rfl
  have hInt4 : (962960615453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (962960615453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (927293146913620542395209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-136551012323 : Int) * (-136551012323 : Int) * (927293146913620542395209 : Int) = (18646178966436097856329 : Int) * 962960615453 * 962960615453 := rfl
  have hBridge8 : (q11EdgeS001G002082F02LogY * q11EdgeS001G002082F02LogY) = N3.frac (18646178966436097856329) (927293146913620542395209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082F02LogY ^ 2) = (q11EdgeS001G002082F02LogY * q11EdgeS001G002082F02LogY) := pow_two q11EdgeS001G002082F02LogY
  have hBridge10 : (q11EdgeS001G002082F02LogY ^ 2) = N3.frac (18646178966436097856329) (927293146913620542395209) := hBridge9.trans hBridge8
  have hInt11 : (685622799220219462876193120267254611128479498146806519235911289646139659730441360937540730666305968745806585032116195049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (927293146913620542395209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (635773323084642726242993710885099040275412113571955485417826317609434027797940850552676272504079128270067677471226525590809394345602705887120241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2253975760909608092223518335924592623798535991354212782870530867078322007535358816104223146997612998819193212649 : Int) * (18646178966436097856329 : Int) * (635773323084642726242993710885099040275412113571955485417826317609434027797940850552676272504079128270067677471226525590809394345602705887120241 : Int) = (42028035423929533434071762489990648825405952977014027342446942827302717733759782924937781471690100588240144600050744309231495547505521 : Int) * 685622799220219462876193120267254611128479498146806519235911289646139659730441360937540730666305968745806585032116195049 * 927293146913620542395209 := rfl
  have hBridge15 : (q11EdgeS001G002082F02LogP5 * (q11EdgeS001G002082F02LogY ^ 2)) = N3.frac (42028035423929533434071762489990648825405952977014027342446942827302717733759782924937781471690100588240144600050744309231495547505521) (635773323084642726242993710885099040275412113571955485417826317609434027797940850552676272504079128270067677471226525590809394345602705887120241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (635773323084642726242993710885099040275412113571955485417826317609434027797940850552676272504079128270067677471226525590809394345602705887120241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (635773323084642726242993710885099040275412113571955485417826317609434027797940850552676272504079128270067677471226525590809394345602705887120241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (42028035423929533434071762489990648825405952977014027342446942827302717733759782924937781471690100588240144600050744309231495547505521 : Int) * 635773323084642726242993710885099040275412113571955485417826317609434027797940850552676272504079128270067677471226525590809394345602705887120241 = (42028035423929533434071762489990648825405952977014027342446942827302717733759782924937781471690100588240144600050744309231495547505521 : Int) * 635773323084642726242993710885099040275412113571955485417826317609434027797940850552676272504079128270067677471226525590809394345602705887120241 := rfl
  have hBridge19 : (q11EdgeS001G002082F02LogP5 * (q11EdgeS001G002082F02LogY ^ 2)) = q11EdgeS001G002082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082F02LogY ^ 2) 5 q11EdgeS001G002082F02LogP5 q11EdgeS001G002082F02LogP6 q11EdgeS001G002082F02LogP5_exact hBridge19
def q11EdgeS001G002082F02LogPositive : QI := ⟨((3496672437241 : Rat) / 1099511627776), ((3496672437285 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G002082F02LogPositive_exact : logPos q11EdgeS001G002082F02LogArgument q11EdgeS001G002082F02LogK = q11EdgeS001G002082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G002082F02LogArgument q11EdgeS001G002082F02LogK q11EdgeS001G002082F02LogDown q11EdgeS001G002082F02LogUp q11EdgeS001G002082F02LogY q11EdgeS001G002082F02LogH0 q11EdgeS001G002082F02LogP6 q11EdgeS001G002082F02LogPositive
    q11EdgeS001G002082F02LogDown_exact q11EdgeS001G002082F02LogUp_exact q11EdgeS001G002082F02LogY_exact q11EdgeS001G002082F02LogH0_exact q11EdgeS001G002082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G002082F02LogDown = N3.frac (413204801565) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G002082F02LogUp = N3.frac (826409603131) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G002082F02LogY = N3.frac (-136551012323) (962960615453) := rfl
  have hBridge7 : q11EdgeS001G002082F02LogH0 = N3.frac (217436497618378994046536849583717513592219364072720452775868934286564164719440778399502539108577110440395722731514335425892) (215971181754369130806000832884185202505471041916244053559312056238533992815089028695325330159886380154929074285116601440435) := rfl
  have hBridge8 : q11EdgeS001G002082F02LogP6 = N3.frac (42028035423929533434071762489990648825405952977014027342446942827302717733759782924937781471690100588240144600050744309231495547505521) (635773323084642726242993710885099040275412113571955485417826317609434027797940850552676272504079128270067677471226525590809394345602705887120241) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (413204801565 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 413204801564 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G002082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (962960615453 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 962960615452 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-136551012323 : Int) * 1 < (0 : Int) * 962960615453 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 136551012322 rfl
  have hBridge16 : q11EdgeS001G002082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G002082F02LogY) = N3.frac (136551012323) (962960615453) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-136551012323) (962960615453))
  have hInt18 : (962960615453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (215971181754369130806000832884185202505471041916244053559312056238533992815089028695325330159886380154929074285116601440435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (207971742102299022472691223979785583675103832123335534293626632914741641895679611097438457554824611526542826865159438520948993920042055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-136551012323 : Int) * (217436497618378994046536849583717513592219364072720452775868934286564164719440778399502539108577110440395722731514335425892 : Int) * (207971742102299022472691223979785583675103832123335534293626632914741641895679611097438457554824611526542826865159438520948993920042055 : Int) = (-29691173865757230167332996982979807618682066380413274015131818402797500469934559568899183434885102442742208291707505237192133945267116 : Int) * 962960615453 * 215971181754369130806000832884185202505471041916244053559312056238533992815089028695325330159886380154929074285116601440435 := rfl
  have hBridge22 : (q11EdgeS001G002082F02LogY * q11EdgeS001G002082F02LogH0) = N3.frac (-29691173865757230167332996982979807618682066380413274015131818402797500469934559568899183434885102442742208291707505237192133945267116) (207971742102299022472691223979785583675103832123335534293626632914741641895679611097438457554824611526542826865159438520948993920042055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (207971742102299022472691223979785583675103832123335534293626632914741641895679611097438457554824611526542826865159438520948993920042055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (207971742102299022472691223979785583675103832123335534293626632914741641895679611097438457554824611526542826865159438520948993920042055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-29691173865757230167332996982979807618682066380413274015131818402797500469934559568899183434885102442742208291707505237192133945267116 : Int) * (207971742102299022472691223979785583675103832123335534293626632914741641895679611097438457554824611526542826865159438520948993920042055 : Int) = (-59382347731514460334665993965959615237364132760826548030263636805595000939869119137798366869770204885484416583415010474384267890534232 : Int) * 1 * 207971742102299022472691223979785583675103832123335534293626632914741641895679611097438457554824611526542826865159438520948993920042055 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G002082F02LogY * q11EdgeS001G002082F02LogH0)) = N3.frac (-59382347731514460334665993965959615237364132760826548030263636805595000939869119137798366869770204885484416583415010474384267890534232) (207971742102299022472691223979785583675103832123335534293626632914741641895679611097438457554824611526542826865159438520948993920042055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (962960615453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (635773323084642726242993710885099040275412113571955485417826317609434027797940850552676272504079128270067677471226525590809394345602705887120241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (612224670486186572075573018263123317190470483508461788438669397662641243087305831774295438566797978811956101895654597781704668819455759845283453619173684173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (136551012323 : Int) * (42028035423929533434071762489990648825405952977014027342446942827302717733759782924937781471690100588240144600050744309231495547505521 : Int) * (612224670486186572075573018263123317190470483508461788438669397662641243087305831774295438566797978811956101895654597781704668819455759845283453619173684173 : Int) = (5738970783084482249039573747837042251912773760441800983382331430984689870114022751304983981749036001061889534164831092595192071167146029981535283 : Int) * 962960615453 * 635773323084642726242993710885099040275412113571955485417826317609434027797940850552676272504079128270067677471226525590809394345602705887120241 := rfl
  have hBridge32 : ((-q11EdgeS001G002082F02LogY) * q11EdgeS001G002082F02LogP6) = N3.frac (5738970783084482249039573747837042251912773760441800983382331430984689870114022751304983981749036001061889534164831092595192071167146029981535283) (612224670486186572075573018263123317190470483508461788438669397662641243087305831774295438566797978811956101895654597781704668819455759845283453619173684173) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (962960615453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (962960615453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (927293146913620542395209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-136551012323 : Int) * (-136551012323 : Int) * (927293146913620542395209 : Int) = (18646178966436097856329 : Int) * 962960615453 * 962960615453 := rfl
  have hBridge37 : (q11EdgeS001G002082F02LogY * q11EdgeS001G002082F02LogY) = N3.frac (18646178966436097856329) (927293146913620542395209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G002082F02LogY ^ 2) = (q11EdgeS001G002082F02LogY * q11EdgeS001G002082F02LogY) := pow_two q11EdgeS001G002082F02LogY
  have hBridge39 : (q11EdgeS001G002082F02LogY ^ 2) = N3.frac (18646178966436097856329) (927293146913620542395209) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (927293146913620542395209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (927293146913620542395209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 927293146913620542395209 - (18646178966436097856329 : Int) * 1) * (927293146913620542395209 : Int) = (908646967947184444538880 : Int) * 1 * 927293146913620542395209 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G002082F02LogY ^ 2)) = N3.frac (908646967947184444538880) (927293146913620542395209) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (612224670486186572075573018263123317190470483508461788438669397662641243087305831774295438566797978811956101895654597781704668819455759845283453619173684173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (927293146913620542395209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (599913945650627966729603251121829458145283595427592248768505358598022508756192350651204350319228328736565602603370117934511027222419133894859025921983119360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (908646967947184444538880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (5738970783084482249039573747837042251912773760441800983382331430984689870114022751304983981749036001061889534164831092595192071167146029981535283 : Int) * 927293146913620542395209 * (599913945650627966729603251121829458145283595427592248768505358598022508756192350651204350319228328736565602603370117934511027222419133894859025921983119360 : Int) = (5738970783084482249039573747837042251912773760441800983382331430984689870114022751304983981749036001061889534164831092595192071167146029981535283 : Int) * 612224670486186572075573018263123317190470483508461788438669397662641243087305831774295438566797978811956101895654597781704668819455759845283453619173684173 * (908646967947184444538880 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G002082F02LogY) * q11EdgeS001G002082F02LogP6) / ((1 : Rat) - (q11EdgeS001G002082F02LogY ^ 2))) = N3.frac (5738970783084482249039573747837042251912773760441800983382331430984689870114022751304983981749036001061889534164831092595192071167146029981535283) (599913945650627966729603251121829458145283595427592248768505358598022508756192350651204350319228328736565602603370117934511027222419133894859025921983119360) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (599913945650627966729603251121829458145283595427592248768505358598022508756192350651204350319228328736565602603370117934511027222419133894859025921983119360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (299956972825313983364801625560914729072641797713796124384252679299011254378096175325602175159614164368282801301685058967255513611209566947429512960991559680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (5738970783084482249039573747837042251912773760441800983382331430984689870114022751304983981749036001061889534164831092595192071167146029981535283 : Int) * (299956972825313983364801625560914729072641797713796124384252679299011254378096175325602175159614164368282801301685058967255513611209566947429512960991559680 : Int) = (5738970783084482249039573747837042251912773760441800983382331430984689870114022751304983981749036001061889534164831092595192071167146029981535283 : Int) * 1 * 599913945650627966729603251121829458145283595427592248768505358598022508756192350651204350319228328736565602603370117934511027222419133894859025921983119360 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G002082F02LogY) * q11EdgeS001G002082F02LogP6) / ((1 : Rat) - (q11EdgeS001G002082F02LogY ^ 2)))) = N3.frac (5738970783084482249039573747837042251912773760441800983382331430984689870114022751304983981749036001061889534164831092595192071167146029981535283) (299956972825313983364801625560914729072641797713796124384252679299011254378096175325602175159614164368282801301685058967255513611209566947429512960991559680) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS001G002082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS001G002082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G002082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G002082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((826409603131 : Int) * 549755813888 - (413204801565 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS001G002082F02LogUp - q11EdgeS001G002082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (826409603130 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (413204801565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (826409603130 : Int) = (1 : Int) * 1099511627776 * (413204801565 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G002082F02LogUp - q11EdgeS001G002082F02LogDown) / q11EdgeS001G002082F02LogDown) = N3.frac (1) (826409603130) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (207971742102299022472691223979785583675103832123335534293626632914741641895679611097438457554824611526542826865159438520948993920042055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (299956972825313983364801625560914729072641797713796124384252679299011254378096175325602175159614164368282801301685058967255513611209566947429512960991559680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1259819285866318730132166827355841862105095550397943722413861253055847268388003936367529135670379490346787765467077247662473157167080181179203954436164550656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-59382347731514460334665993965959615237364132760826548030263636805595000939869119137798366869770204885484416583415010474384267890534232 : Int) * 299956972825313983364801625560914729072641797713796124384252679299011254378096175325602175159614164368282801301685058967255513611209566947429512960991559680 - (5738970783084482249039573747837042251912773760441800983382331430984689870114022751304983981749036001061889534164831092595192071167146029981535283 : Int) * 207971742102299022472691223979785583675103832123335534293626632914741641895679611097438457554824611526542826865159438520948993920042055) * (1259819285866318730132166827355841862105095550397943722413861253055847268388003936367529135670379490346787765467077247662473157167080181179203954436164550656 : Int) = (-359717268129610215630456194184757419310365765598989455490491167679754021597123231706016123979160646621959906639726339848416723503259391933257064530843081123 : Int) * 207971742102299022472691223979785583675103832123335534293626632914741641895679611097438457554824611526542826865159438520948993920042055 * 299956972825313983364801625560914729072641797713796124384252679299011254378096175325602175159614164368282801301685058967255513611209566947429512960991559680 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G002082F02LogY * q11EdgeS001G002082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G002082F02LogY) * q11EdgeS001G002082F02LogP6) / ((1 : Rat) - (q11EdgeS001G002082F02LogY ^ 2))))) = N3.frac (-359717268129610215630456194184757419310365765598989455490491167679754021597123231706016123979160646621959906639726339848416723503259391933257064530843081123) (1259819285866318730132166827355841862105095550397943722413861253055847268388003936367529135670379490346787765467077247662473157167080181179203954436164550656) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G002082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1259819285866318730132166827355841862105095550397943722413861253055847268388003936367529135670379490346787765467077247662473157167080181179203954436164550656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (120145729624397156727997477279266535006055407562059757462869763665756918753433602940323747221982907328299309298236584440467181889255540960235972827545600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-359717268129610215630456194184757419310365765598989455490491167679754021597123231706016123979160646621959906639726339848416723503259391933257064530843081123 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 1259819285866318730132166827355841862105095550397943722413861253055847268388003936367529135670379490346787765467077247662473157167080181179203954436164550656) * (120145729624397156727997477279266535006055407562059757462869763665756918753433602940323747221982907328299309298236584440467181889255540960235972827545600000000000000000000 : Int) = (382088056749038954486904640711257855811334983209630896011209012059478001473659116487247536717538311407105634597827696350199753277020840645303948389504008422413673005962701 : Int) * 1259819285866318730132166827355841862105095550397943722413861253055847268388003936367529135670379490346787765467077247662473157167080181179203954436164550656 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G002082F02LogY * q11EdgeS001G002082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G002082F02LogY) * q11EdgeS001G002082F02LogP6) / ((1 : Rat) - (q11EdgeS001G002082F02LogY ^ 2))))) + ((q11EdgeS001G002082F02LogK : Rat) * L2.lo)) = N3.frac (382088056749038954486904640711257855811334983209630896011209012059478001473659116487247536717538311407105634597827696350199753277020840645303948389504008422413673005962701) (120145729624397156727997477279266535006055407562059757462869763665756918753433602940323747221982907328299309298236584440467181889255540960235972827545600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (207971742102299022472691223979785583675103832123335534293626632914741641895679611097438457554824611526542826865159438520948993920042055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (299956972825313983364801625560914729072641797713796124384252679299011254378096175325602175159614164368282801301685058967255513611209566947429512960991559680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (6299096429331593650660834136779209310525477751989718612069306265279236341940019681837645678351897451733938827335386238312365785835400905896019772180822753280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-59382347731514460334665993965959615237364132760826548030263636805595000939869119137798366869770204885484416583415010474384267890534232 : Int) * 299956972825313983364801625560914729072641797713796124384252679299011254378096175325602175159614164368282801301685058967255513611209566947429512960991559680 + (5738970783084482249039573747837042251912773760441800983382331430984689870114022751304983981749036001061889534164831092595192071167146029981535283 : Int) * 207971742102299022472691223979785583675103832123335534293626632914741641895679611097438457554824611526542826865159438520948993920042055) * (6299096429331593650660834136779209310525477751989718612069306265279236341940019681837645678351897451733938827335386238312365785835400905896019772180822753280 : Int) = (-1798586340407014305262732716464124999142673053414610779513900197096712187884259183985291664340993905876340021154032338807160711627298892677265189394990923729 : Int) * 207971742102299022472691223979785583675103832123335534293626632914741641895679611097438457554824611526542826865159438520948993920042055 * 299956972825313983364801625560914729072641797713796124384252679299011254378096175325602175159614164368282801301685058967255513611209566947429512960991559680 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G002082F02LogY * q11EdgeS001G002082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G002082F02LogY) * q11EdgeS001G002082F02LogP6) / ((1 : Rat) - (q11EdgeS001G002082F02LogY ^ 2))))) = N3.frac (-1798586340407014305262732716464124999142673053414610779513900197096712187884259183985291664340993905876340021154032338807160711627298892677265189394990923729) (6299096429331593650660834136779209310525477751989718612069306265279236341940019681837645678351897451733938827335386238312365785835400905896019772180822753280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (6299096429331593650660834136779209310525477751989718612069306265279236341940019681837645678351897451733938827335386238312365785835400905896019772180822753280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (826409603130 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (6299096429331593650660834136779209310525477751989718612069306265279236341940019681837645678351897451733938827335386238312365785835400905896019772180822753280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1798586340407014305262732716464124999142673053414610779513900197096712187884259183985291664340993905876340021154032338807160711627298892677265189394990923729 : Int) * 826409603130 + (1 : Int) * 6299096429331593650660834136779209310525477751989718612069306265279236341940019681837645678351897451733938827335386238312365785835400905896019772180822753280) * (6299096429331593650660834136779209310525477751989718612069306265279236341940019681837645678351897451733938827335386238312365785835400905896019772180822753280 : Int) = (-1798586340399392060306389074113763588069824925013741723954442060706518584900976730581718012088343266136003758041307806947284445043634265137888690492210053073 : Int) * 6299096429331593650660834136779209310525477751989718612069306265279236341940019681837645678351897451733938827335386238312365785835400905896019772180822753280 * 826409603130 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G002082F02LogY * q11EdgeS001G002082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G002082F02LogY) * q11EdgeS001G002082F02LogP6) / ((1 : Rat) - (q11EdgeS001G002082F02LogY ^ 2))))) + ((q11EdgeS001G002082F02LogUp - q11EdgeS001G002082F02LogDown) / q11EdgeS001G002082F02LogDown)) = N3.frac (-1798586340399392060306389074113763588069824925013741723954442060706518584900976730581718012088343266136003758041307806947284445043634265137888690492210053073) (6299096429331593650660834136779209310525477751989718612069306265279236341940019681837645678351897451733938827335386238312365785835400905896019772180822753280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G002082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (6299096429331593650660834136779209310525477751989718612069306265279236341940019681837645678351897451733938827335386238312365785835400905896019772180822753280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (120145729624397156727997477279266535006055407562059757462869763665756918753433602940323747221982907328299309298236584440467181889255540960235972827545600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1798586340399392060306389074113763588069824925013741723954442060706518584900976730581718012088343266136003758041307806947284445043634265137888690492210053073 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 6299096429331593650660834136779209310525477751989718612069306265279236341940019681837645678351897451733938827335386238312365785835400905896019772180822753280) * (120145729624397156727997477279266535006055407562059757462869763665756918753433602940323747221982907328299309298236584440467181889255540960235972827545600000000000000000000 : Int) = (382088056753781748864753978841382548284466317012142141739713978155444342800277043261744736529801038484265211081536714667488511871711919321908380707069589879007760584944179 : Int) * 6299096429331593650660834136779209310525477751989718612069306265279236341940019681837645678351897451733938827335386238312365785835400905896019772180822753280 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G002082F02LogY * q11EdgeS001G002082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G002082F02LogY) * q11EdgeS001G002082F02LogP6) / ((1 : Rat) - (q11EdgeS001G002082F02LogY ^ 2))))) + ((q11EdgeS001G002082F02LogUp - q11EdgeS001G002082F02LogDown) / q11EdgeS001G002082F02LogDown)) + ((q11EdgeS001G002082F02LogK : Rat) * L2.hi)) = N3.frac (382088056753781748864753978841382548284466317012142141739713978155444342800277043261744736529801038484265211081536714667488511871711919321908380707069589879007760584944179) (120145729624397156727997477279266535006055407562059757462869763665756918753433602940323747221982907328299309298236584440467181889255540960235972827545600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (120145729624397156727997477279266535006055407562059757462869763665756918753433602940323747221982907328299309298236584440467181889255540960235972827545600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3496672437241 : Int) * 120145729624397156727997477279266535006055407562059757462869763665756918753433602940323747221982907328299309298236584440467181889255540960235972827545600000000000000000000 ≤ (382088056749038954486904640711257855811334983209630896011209012059478001473659116487247536717538311407105634597827696350199753277020840645303948389504008422413673005962701 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 65462060092100604731126895115621886919821423647651311969559938539166025225837165865901082381719734037182468704705702992747393301821970646922641739181809625040330451582976 rfl
  have hInt115 : (382088056749038954486904640711257855811334983209630896011209012059478001473659116487247536717538311407105634597827696350199753277020840645303948389504008422413673005962701 : Int) * 1099511627776 < ((3496672437241 : Int)+1) * 120145729624397156727997477279266535006055407562059757462869763665756918753433602940323747221982907328299309298236584440467181889255540960235972827545600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54683669532296551996870582163644648086233983914408445493309825126590893527596437074422664840263173291116840593530881447719788587433570313313331088363790374959669548417023 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G002082F02LogY * q11EdgeS001G002082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G002082F02LogY) * q11EdgeS001G002082F02LogP6) / ((1 : Rat) - (q11EdgeS001G002082F02LogY ^ 2))))) + ((q11EdgeS001G002082F02LogK : Rat) * L2.lo))) = N3.frac (3496672437241) 1099511627776 := root129_rdn_cert (3496672437241 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (120145729624397156727997477279266535006055407562059757462869763665756918753433602940323747221982907328299309298236584440467181889255540960235972827545600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3496672437285 : Int)-1) * 120145729624397156727997477279266535006055407562059757462869763665756918753433602940323747221982907328299309298236584440467181889255540960235972827545600000000000000000000 < (382088056753781748864753978841382548284466317012142141739713978155444342800277043261744736529801038484265211081536714667488511871711919321908380707069589879007760584944179 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 113953252839009830964860095091208854688590405973103976141803880648514463477981688966892606217011409029985244853695977527756719642456975299728435126407332488468170385915903 rfl
  have hInt119 : (382088056753781748864753978841382548284466317012142141739713978155444342800277043261744736529801038484265211081536714667488511871711919321908380707069589879007760584944179 : Int) * 1099511627776 ≤ (3496672437285 : Int) * 120145729624397156727997477279266535006055407562059757462869763665756918753433602940323747221982907328299309298236584440467181889255540960235972827545600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6192476785387325763137382188057680317465001588955781321065883017242455275451913973431141004971498298314064444540606912710462246798565660507537701138267511531829614084096 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G002082F02LogY * q11EdgeS001G002082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G002082F02LogY) * q11EdgeS001G002082F02LogP6) / ((1 : Rat) - (q11EdgeS001G002082F02LogY ^ 2))))) + ((q11EdgeS001G002082F02LogUp - q11EdgeS001G002082F02LogDown) / q11EdgeS001G002082F02LogDown)) + ((q11EdgeS001G002082F02LogK : Rat) * L2.hi))) = N3.frac (3496672437285) 1099511627776 := root129_rup_cert (3496672437285 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G002082F02LogPositive.lo = N3.frac (3496672437241) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G002082F02LogPositive.hi = N3.frac (3496672437285) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3496672437241 : Int) * 1099511627776 = (3496672437241 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G002082F02LogY * q11EdgeS001G002082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G002082F02LogY) * q11EdgeS001G002082F02LogP6) / ((1 : Rat) - (q11EdgeS001G002082F02LogY ^ 2))))) + ((q11EdgeS001G002082F02LogK : Rat) * L2.lo))) = q11EdgeS001G002082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3496672437285 : Int) * 1099511627776 = (3496672437285 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G002082F02LogY * q11EdgeS001G002082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G002082F02LogY) * q11EdgeS001G002082F02LogP6) / ((1 : Rat) - (q11EdgeS001G002082F02LogY ^ 2))))) + ((q11EdgeS001G002082F02LogUp - q11EdgeS001G002082F02LogDown) / q11EdgeS001G002082F02LogDown)) + ((q11EdgeS001G002082F02LogK : Rat) * L2.hi))) = q11EdgeS001G002082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G002082F02LogValue : QI := ⟨((3496672437241 : Rat) / 1099511627776), ((3496672437285 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G002082F02LogValue_exact : logI q11EdgeS001G002082F02LogArgument = q11EdgeS001G002082F02LogValue := by
  refine q11LogI082_exact q11EdgeS001G002082F02LogArgument q11EdgeS001G002082F02LogK q11EdgeS001G002082F02LogPositive q11EdgeS001G002082F02LogValue q11EdgeS001G002082F02LogK_exact q11EdgeS001G002082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G002082F02LogArgument = N3.frac (37660721276300896669148490145661559570782681) (1565824652692350529045644796730592025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1565824652692350529045644796730592025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1565824652692350529045644796730592024999999 rfl
  have hInt7 : (0 : Int) * 1565824652692350529045644796730592025000000 < (37660721276300896669148490145661559570782681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37660721276300896669148490145661559570782680 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G002082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G002082F02LogPositive.lo = N3.frac (3496672437241) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G002082F02LogPositive.hi = N3.frac (3496672437285) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G002082F02LogValue.lo = N3.frac (3496672437241) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G002082F02LogValue.hi = N3.frac (3496672437285) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3496672437241 : Int) * 1099511627776 = (3496672437241 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G002082F02LogPositive.lo = q11EdgeS001G002082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3496672437285 : Int) * 1099511627776 = (3496672437285 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G002082F02LogPositive.hi = q11EdgeS001G002082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G002082F02AtanMagnitude : Rat := ((6136123247047551460709 : Rat) / 93342237725000000000)
def q11EdgeS001G002082F02AtanReduced : Rat := ((93342237725000000000 : Rat) / 6136123247047551460709)
def q11EdgeS001G002082F02AtanRatio : Rat := ((93342237725000000000 : Rat) / 6136123247047551460709)
def q11EdgeS001G002082F02AtanDown : Rat := ((16725686823 : Rat) / 1099511627776)
def q11EdgeS001G002082F02AtanUp : Rat := ((2090710853 : Rat) / 137438953472)
def q11EdgeS001G002082F02AtanIndex : Nat := 0
theorem q11EdgeS001G002082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G002082F02AtanArgument = q11EdgeS001G002082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS001G002082F02AtanArgument = N3.frac (6136123247047551460709) (93342237725000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (93342237725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93342237724999999999 rfl
  have hInt5 : (0 : Int) * 93342237725000000000 ≤ (6136123247047551460709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6136123247047551460709 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G002082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G002082F02AtanMagnitude = N3.frac (6136123247047551460709) (93342237725000000000) := rfl
  have hInt8 : (93342237725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (93342237725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6136123247047551460709 : Int) * 93342237725000000000 = (6136123247047551460709 : Int) * 93342237725000000000 := rfl
  have hBridge11 : q11EdgeS001G002082F02AtanArgument = q11EdgeS001G002082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G002082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS001G002082F02AtanMagnitude = q11EdgeS001G002082F02AtanReduced := by
  have hBridge1 : q11EdgeS001G002082F02AtanMagnitude = N3.frac (6136123247047551460709) (93342237725000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (93342237725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93342237724999999999 rfl
  have hInt5 : (1 : Int) * 93342237725000000000 < (6136123247047551460709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6042781009322551460708 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G002082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (93342237725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6136123247047551460709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6136123247047551460709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 93342237725000000000 * (6136123247047551460709 : Int) = (93342237725000000000 : Int) * 1 * (6136123247047551460709 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G002082F02AtanMagnitude) = N3.frac (93342237725000000000) (6136123247047551460709) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G002082F02AtanReduced = N3.frac (93342237725000000000) (6136123247047551460709) := rfl
  have hInt14 : (6136123247047551460709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (6136123247047551460709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (93342237725000000000 : Int) * 6136123247047551460709 = (93342237725000000000 : Int) * 6136123247047551460709 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G002082F02AtanMagnitude) = q11EdgeS001G002082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G002082F02AtanIndex_exact : atIdx q11EdgeS001G002082F02AtanReduced = q11EdgeS001G002082F02AtanIndex := by
  have hBridge1 : q11EdgeS001G002082F02AtanReduced = N3.frac (93342237725000000000) (6136123247047551460709) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (6136123247047551460709 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6136123247047551460708 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (93342237725000000000 : Int) * 8 < (1 : Int) * 6136123247047551460709 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5389385345247551460708 rfl
  have hBridge13 : q11EdgeS001G002082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G002082F02AtanIndex]
theorem q11EdgeS001G002082F02AtanRatio_exact : (q11EdgeS001G002082F02AtanReduced - (q11EdgeS001G002082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS001G002082F02AtanReduced * ((q11EdgeS001G002082F02AtanIndex : Rat) / 4)) = q11EdgeS001G002082F02AtanRatio := by
  have hBridge1 : q11EdgeS001G002082F02AtanReduced = N3.frac (93342237725000000000) (6136123247047551460709) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G002082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G002082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G002082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G002082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (6136123247047551460709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6136123247047551460709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((93342237725000000000 : Int) * 1 - (0 : Int) * 6136123247047551460709) * (6136123247047551460709 : Int) = (93342237725000000000 : Int) * 6136123247047551460709 * 1 := rfl
  have hBridge16 : (q11EdgeS001G002082F02AtanReduced - ((q11EdgeS001G002082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (93342237725000000000) (6136123247047551460709) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (6136123247047551460709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (93342237725000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6136123247047551460709 * 1 := rfl
  have hBridge22 : (q11EdgeS001G002082F02AtanReduced * ((q11EdgeS001G002082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G002082F02AtanReduced * ((q11EdgeS001G002082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (6136123247047551460709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6136123247047551460709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (93342237725000000000 : Int) * 1 * (6136123247047551460709 : Int) = (93342237725000000000 : Int) * 6136123247047551460709 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G002082F02AtanReduced - ((q11EdgeS001G002082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G002082F02AtanReduced * ((q11EdgeS001G002082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (93342237725000000000) (6136123247047551460709) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G002082F02AtanRatio = N3.frac (93342237725000000000) (6136123247047551460709) := rfl
  have hInt35 : (6136123247047551460709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (6136123247047551460709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (93342237725000000000 : Int) * 6136123247047551460709 = (93342237725000000000 : Int) * 6136123247047551460709 := rfl
  have hBridge38 : ((q11EdgeS001G002082F02AtanReduced - ((q11EdgeS001G002082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G002082F02AtanReduced * ((q11EdgeS001G002082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G002082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G002082F02AtanDown_exact : rdn q11EdgeS001G002082F02AtanRatio = q11EdgeS001G002082F02AtanDown := by
  have hBridge1 : q11EdgeS001G002082F02AtanRatio = N3.frac (93342237725000000000) (6136123247047551460709) := rfl
  have hInt2 : 0 < (6136123247047551460709 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (16725686823 : Int) * 6136123247047551460709 ≤ (93342237725000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3821899928805076462493 rfl
  have hInt4 : (93342237725000000000 : Int) * 1099511627776 < ((16725686823 : Int)+1) * 6136123247047551460709 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2314223318242474998215 rfl
  have hBridge5 : (rdn q11EdgeS001G002082F02AtanRatio) = N3.frac (16725686823) 1099511627776 := root129_rdn_cert (16725686823 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G002082F02AtanDown = N3.frac (16725686823) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (16725686823 : Int) * 1099511627776 = (16725686823 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G002082F02AtanRatio) = q11EdgeS001G002082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G002082F02AtanUp_exact : rup q11EdgeS001G002082F02AtanRatio = q11EdgeS001G002082F02AtanUp := by
  have hBridge1 : q11EdgeS001G002082F02AtanRatio = N3.frac (93342237725000000000) (6136123247047551460709) := rfl
  have hInt2 : 0 < (6136123247047551460709 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((16725686824 : Int)-1) * 6136123247047551460709 < (93342237725000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3821899928805076462492 rfl
  have hInt4 : (93342237725000000000 : Int) * 1099511627776 ≤ (16725686824 : Int) * 6136123247047551460709 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2314223318242474998216 rfl
  have hBridge5 : (rup q11EdgeS001G002082F02AtanRatio) = N3.frac (16725686824) 1099511627776 := root129_rup_cert (16725686824 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G002082F02AtanUp = N3.frac (2090710853) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (16725686824 : Int) * 137438953472 = (2090710853 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G002082F02AtanRatio) = q11EdgeS001G002082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G002082F02AtanH0 : Rat := ((994089529487932233554273438140692033463261359297397854006830524254445631117967582338792473395402666607598161890403869875917 : Rat) / (385 * 2 ^ 400))
def q11EdgeS001G002082F02AtanH1 : Rat := ((822240850636993539363009197120245897345656433691722708184248356436792988508977359803568591345525801 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS001G002082F02AtanH2 : Rat := ((136024741117352754377310317896162100837738451946699237067286504394584034157 : Rat) / (385 * 2 ^ 240))
def q11EdgeS001G002082F02AtanH3 : Rat := ((16073625109732792628906340108949446963229983375911 : Rat) / (77 * 2 ^ 160))
def q11EdgeS001G002082F02AtanH4 : Rat := ((13295666278363611239267975 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G002082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G002082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G002082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G002082F02AtanP1 : Rat := ((279748599701075833329 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G002082F02AtanP2 : Rat := ((78259279034712765824597836219951787222241 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G002082F02AtanP3 : Rat := ((21892923723576657871834315439597328197160979953394503197870289 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G002082F02AtanP4 : Rat := ((6124514755033033052262710366260392061932927749455740796693548043209979238725062081 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G002082F02AtanP5 : Rat := ((1713324426569068480711726948941601627574628940104350400836595902672134717083556158265736444954333897649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G002082F02AtanP6 : Rat := ((479300109166345634334004890327199521882062209546872627760743617186401694668880025859367826358136516419762718395385268943521 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G002082F02AtanH6_exact : hsum (-q11EdgeS001G002082F02AtanDown ^ 2) 6 0 = q11EdgeS001G002082F02AtanH6 := by
  have hBridge1 : q11EdgeS001G002082F02AtanDown = N3.frac (16725686823) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16725686823 : Int) * (16725686823 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (279748599701075833329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G002082F02AtanDown * q11EdgeS001G002082F02AtanDown) = N3.frac (279748599701075833329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082F02AtanDown ^ 2) = (q11EdgeS001G002082F02AtanDown * q11EdgeS001G002082F02AtanDown) := pow_two q11EdgeS001G002082F02AtanDown
  have hBridge8 : (q11EdgeS001G002082F02AtanDown ^ 2) = N3.frac (279748599701075833329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G002082F02AtanDown ^ 2)) = N3.frac (-279748599701075833329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (279748599701075833329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G002082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G002082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G002082F02AtanH5_exact : hsum (-q11EdgeS001G002082F02AtanDown ^ 2) 5 1 = q11EdgeS001G002082F02AtanH5 := by
  have hBridge1 : q11EdgeS001G002082F02AtanDown = N3.frac (16725686823) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16725686823 : Int) * (16725686823 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (279748599701075833329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G002082F02AtanDown * q11EdgeS001G002082F02AtanDown) = N3.frac (279748599701075833329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082F02AtanDown ^ 2) = (q11EdgeS001G002082F02AtanDown * q11EdgeS001G002082F02AtanDown) := pow_two q11EdgeS001G002082F02AtanDown
  have hBridge8 : (q11EdgeS001G002082F02AtanDown ^ 2) = N3.frac (279748599701075833329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G002082F02AtanDown ^ 2)) = N3.frac (-279748599701075833329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (279748599701075833329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G002082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G002082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-279748599701075833329 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G002082F02AtanDown ^ 2)) * q11EdgeS001G002082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G002082F02AtanDown ^ 2)) * q11EdgeS001G002082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G002082F02AtanDown ^ 2)) * q11EdgeS001G002082F02AtanH6)) = q11EdgeS001G002082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G002082F02AtanDown ^ 2) 5 0 q11EdgeS001G002082F02AtanH6 q11EdgeS001G002082F02AtanH5 q11EdgeS001G002082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_993071c40ac956d3 : q11EdgeS001G002082F02AtanH4 = N3.frac (13295666278363611239267975) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G002082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082F02AtanH4_exact : hsum (-q11EdgeS001G002082F02AtanDown ^ 2) 4 2 = q11EdgeS001G002082F02AtanH4 := by
  have hBridge1 : q11EdgeS001G002082F02AtanDown = N3.frac (16725686823) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16725686823 : Int) * (16725686823 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (279748599701075833329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G002082F02AtanDown * q11EdgeS001G002082F02AtanDown) = N3.frac (279748599701075833329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082F02AtanDown ^ 2) = (q11EdgeS001G002082F02AtanDown * q11EdgeS001G002082F02AtanDown) := pow_two q11EdgeS001G002082F02AtanDown
  have hBridge8 : (q11EdgeS001G002082F02AtanDown ^ 2) = N3.frac (279748599701075833329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G002082F02AtanDown ^ 2)) = N3.frac (-279748599701075833329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (279748599701075833329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G002082F02AtanH4 = N3.frac (13295666278363611239267975) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_993071c40ac956d3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G002082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-279748599701075833329 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-279748599701075833329 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G002082F02AtanDown ^ 2)) * q11EdgeS001G002082F02AtanH5) = N3.frac (-279748599701075833329) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-279748599701075833329 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13295666278363611239267975 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G002082F02AtanDown ^ 2)) * q11EdgeS001G002082F02AtanH5)) = N3.frac (13295666278363611239267975) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13295666278363611239267975 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13295666278363611239267975 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G002082F02AtanDown ^ 2)) * q11EdgeS001G002082F02AtanH5)) = q11EdgeS001G002082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G002082F02AtanDown ^ 2) 4 1 q11EdgeS001G002082F02AtanH5 q11EdgeS001G002082F02AtanH4 q11EdgeS001G002082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_55f06819954ad474 : q11EdgeS001G002082F02AtanH3 = N3.frac (16073625109732792628906340108949446963229983375911) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G002082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082F02AtanH3_exact : hsum (-q11EdgeS001G002082F02AtanDown ^ 2) 3 3 = q11EdgeS001G002082F02AtanH3 := by
  have hBridge1 : q11EdgeS001G002082F02AtanDown = N3.frac (16725686823) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16725686823 : Int) * (16725686823 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (279748599701075833329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G002082F02AtanDown * q11EdgeS001G002082F02AtanDown) = N3.frac (279748599701075833329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082F02AtanDown ^ 2) = (q11EdgeS001G002082F02AtanDown * q11EdgeS001G002082F02AtanDown) := pow_two q11EdgeS001G002082F02AtanDown
  have hBridge8 : (q11EdgeS001G002082F02AtanDown ^ 2) = N3.frac (279748599701075833329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G002082F02AtanDown ^ 2)) = N3.frac (-279748599701075833329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (279748599701075833329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G002082F02AtanH3 = N3.frac (16073625109732792628906340108949446963229983375911) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_55f06819954ad474
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G002082F02AtanH4 = N3.frac (13295666278363611239267975) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_993071c40ac956d3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-279748599701075833329 : Int) * (13295666278363611239267975 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-413271558162781619170435847095178997896370975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G002082F02AtanDown ^ 2)) * q11EdgeS001G002082F02AtanH4) = N3.frac (-413271558162781619170435847095178997896370975) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-413271558162781619170435847095178997896370975 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16073625109732792628906340108949446963229983375911 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G002082F02AtanDown ^ 2)) * q11EdgeS001G002082F02AtanH4)) = N3.frac (16073625109732792628906340108949446963229983375911) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16073625109732792628906340108949446963229983375911 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16073625109732792628906340108949446963229983375911 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G002082F02AtanDown ^ 2)) * q11EdgeS001G002082F02AtanH4)) = q11EdgeS001G002082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G002082F02AtanDown ^ 2) 3 2 q11EdgeS001G002082F02AtanH4 q11EdgeS001G002082F02AtanH3 q11EdgeS001G002082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_61cb5c48cfe69ac6 : q11EdgeS001G002082F02AtanH2 = N3.frac (136024741117352754377310317896162100837738451946699237067286504394584034157) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G002082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082F02AtanH2_exact : hsum (-q11EdgeS001G002082F02AtanDown ^ 2) 2 4 = q11EdgeS001G002082F02AtanH2 := by
  have hBridge1 : q11EdgeS001G002082F02AtanDown = N3.frac (16725686823) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16725686823 : Int) * (16725686823 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (279748599701075833329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G002082F02AtanDown * q11EdgeS001G002082F02AtanDown) = N3.frac (279748599701075833329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082F02AtanDown ^ 2) = (q11EdgeS001G002082F02AtanDown * q11EdgeS001G002082F02AtanDown) := pow_two q11EdgeS001G002082F02AtanDown
  have hBridge8 : (q11EdgeS001G002082F02AtanDown ^ 2) = N3.frac (279748599701075833329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G002082F02AtanDown ^ 2)) = N3.frac (-279748599701075833329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (279748599701075833329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G002082F02AtanH2 = N3.frac (136024741117352754377310317896162100837738451946699237067286504394584034157) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_61cb5c48cfe69ac6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G002082F02AtanH3 = N3.frac (16073625109732792628906340108949446963229983375911) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_55f06819954ad474
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-279748599701075833329 : Int) * (16073625109732792628906340108949446963229983375911 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-4496574116567800120717932208524976195561622544684541615434620989537719 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G002082F02AtanDown ^ 2)) * q11EdgeS001G002082F02AtanH3) = N3.frac (-4496574116567800120717932208524976195561622544684541615434620989537719) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-4496574116567800120717932208524976195561622544684541615434620989537719 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (136024741117352754377310317896162100837738451946699237067286504394584034157 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G002082F02AtanDown ^ 2)) * q11EdgeS001G002082F02AtanH3)) = N3.frac (136024741117352754377310317896162100837738451946699237067286504394584034157) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (136024741117352754377310317896162100837738451946699237067286504394584034157 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (136024741117352754377310317896162100837738451946699237067286504394584034157 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G002082F02AtanDown ^ 2)) * q11EdgeS001G002082F02AtanH3)) = q11EdgeS001G002082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G002082F02AtanDown ^ 2) 2 3 q11EdgeS001G002082F02AtanH3 q11EdgeS001G002082F02AtanH2 q11EdgeS001G002082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_2068c4b6cffc0edb : q11EdgeS001G002082F02AtanH1 = N3.frac (822240850636993539363009197120245897345656433691722708184248356436792988508977359803568591345525801) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G002082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082F02AtanH1_exact : hsum (-q11EdgeS001G002082F02AtanDown ^ 2) 1 5 = q11EdgeS001G002082F02AtanH1 := by
  have hBridge1 : q11EdgeS001G002082F02AtanDown = N3.frac (16725686823) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16725686823 : Int) * (16725686823 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (279748599701075833329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G002082F02AtanDown * q11EdgeS001G002082F02AtanDown) = N3.frac (279748599701075833329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082F02AtanDown ^ 2) = (q11EdgeS001G002082F02AtanDown * q11EdgeS001G002082F02AtanDown) := pow_two q11EdgeS001G002082F02AtanDown
  have hBridge8 : (q11EdgeS001G002082F02AtanDown ^ 2) = N3.frac (279748599701075833329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G002082F02AtanDown ^ 2)) = N3.frac (-279748599701075833329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (279748599701075833329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G002082F02AtanH1 = N3.frac (822240850636993539363009197120245897345656433691722708184248356436792988508977359803568591345525801) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2068c4b6cffc0edb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G002082F02AtanH2 = N3.frac (136024741117352754377310317896162100837738451946699237067286504394584034157) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_61cb5c48cfe69ac6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-279748599701075833329 : Int) * (136024741117352754377310317896162100837738451946699237067286504394584034157 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-38052730852280786358053251677222258794935805196202748454220858253868638856417318423937375018653 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G002082F02AtanDown ^ 2)) * q11EdgeS001G002082F02AtanH2) = N3.frac (-38052730852280786358053251677222258794935805196202748454220858253868638856417318423937375018653) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-38052730852280786358053251677222258794935805196202748454220858253868638856417318423937375018653 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (822240850636993539363009197120245897345656433691722708184248356436792988508977359803568591345525801 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G002082F02AtanDown ^ 2)) * q11EdgeS001G002082F02AtanH2)) = N3.frac (822240850636993539363009197120245897345656433691722708184248356436792988508977359803568591345525801) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (822240850636993539363009197120245897345656433691722708184248356436792988508977359803568591345525801 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (822240850636993539363009197120245897345656433691722708184248356436792988508977359803568591345525801 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G002082F02AtanDown ^ 2)) * q11EdgeS001G002082F02AtanH2)) = q11EdgeS001G002082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G002082F02AtanDown ^ 2) 1 4 q11EdgeS001G002082F02AtanH2 q11EdgeS001G002082F02AtanH1 q11EdgeS001G002082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_cb13509f3273b0df : q11EdgeS001G002082F02AtanH0 = N3.frac (994089529487932233554273438140692033463261359297397854006830524254445631117967582338792473395402666607598161890403869875917) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G002082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082F02AtanH0_exact : hsum (-q11EdgeS001G002082F02AtanDown ^ 2) 0 6 = q11EdgeS001G002082F02AtanH0 := by
  have hBridge1 : q11EdgeS001G002082F02AtanDown = N3.frac (16725686823) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16725686823 : Int) * (16725686823 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (279748599701075833329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G002082F02AtanDown * q11EdgeS001G002082F02AtanDown) = N3.frac (279748599701075833329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082F02AtanDown ^ 2) = (q11EdgeS001G002082F02AtanDown * q11EdgeS001G002082F02AtanDown) := pow_two q11EdgeS001G002082F02AtanDown
  have hBridge8 : (q11EdgeS001G002082F02AtanDown ^ 2) = N3.frac (279748599701075833329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G002082F02AtanDown ^ 2)) = N3.frac (-279748599701075833329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (279748599701075833329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G002082F02AtanH0 = N3.frac (994089529487932233554273438140692033463261359297397854006830524254445631117967582338792473395402666607598161890403869875917) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cb13509f3273b0df
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G002082F02AtanH1 = N3.frac (822240850636993539363009197120245897345656433691722708184248356436792988508977359803568591345525801) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2068c4b6cffc0edb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-279748599701075833329 : Int) * (822240850636993539363009197120245897345656433691722708184248356436792988508977359803568591345525801 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-76673575527573463255443080467538153675370941853198432973328013703703358516277593620987617450398495224559319103915073843 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G002082F02AtanDown ^ 2)) * q11EdgeS001G002082F02AtanH1) = N3.frac (-76673575527573463255443080467538153675370941853198432973328013703703358516277593620987617450398495224559319103915073843) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-76673575527573463255443080467538153675370941853198432973328013703703358516277593620987617450398495224559319103915073843 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (994089529487932233554273438140692033463261359297397854006830524254445631117967582338792473395402666607598161890403869875917 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G002082F02AtanDown ^ 2)) * q11EdgeS001G002082F02AtanH1)) = N3.frac (994089529487932233554273438140692033463261359297397854006830524254445631117967582338792473395402666607598161890403869875917) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (994089529487932233554273438140692033463261359297397854006830524254445631117967582338792473395402666607598161890403869875917 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (994089529487932233554273438140692033463261359297397854006830524254445631117967582338792473395402666607598161890403869875917 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G002082F02AtanDown ^ 2)) * q11EdgeS001G002082F02AtanH1)) = q11EdgeS001G002082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G002082F02AtanDown ^ 2) 0 5 q11EdgeS001G002082F02AtanH1 q11EdgeS001G002082F02AtanH0 q11EdgeS001G002082F02AtanH1_exact hBridge33
theorem q11EdgeS001G002082F02AtanP0_exact : (q11EdgeS001G002082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G002082F02AtanP0 := by
  have hBridge1 : q11EdgeS001G002082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G002082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_337344f4d4498e08 : q11EdgeS001G002082F02AtanP1 = N3.frac (279748599701075833329) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G002082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082F02AtanP1_exact : (q11EdgeS001G002082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G002082F02AtanP1 := by
  have hBridge1 : q11EdgeS001G002082F02AtanP1 = N3.frac (279748599701075833329) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_337344f4d4498e08
  have hBridge2 : q11EdgeS001G002082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G002082F02AtanDown = N3.frac (16725686823) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16725686823 : Int) * (16725686823 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (279748599701075833329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G002082F02AtanDown * q11EdgeS001G002082F02AtanDown) = N3.frac (279748599701075833329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082F02AtanDown ^ 2) = (q11EdgeS001G002082F02AtanDown * q11EdgeS001G002082F02AtanDown) := pow_two q11EdgeS001G002082F02AtanDown
  have hBridge10 : (q11EdgeS001G002082F02AtanDown ^ 2) = N3.frac (279748599701075833329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (279748599701075833329 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (279748599701075833329 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G002082F02AtanP0 * (q11EdgeS001G002082F02AtanDown ^ 2)) = N3.frac (279748599701075833329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (279748599701075833329 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (279748599701075833329 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G002082F02AtanP0 * (q11EdgeS001G002082F02AtanDown ^ 2)) = q11EdgeS001G002082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082F02AtanDown ^ 2) 0 q11EdgeS001G002082F02AtanP0 q11EdgeS001G002082F02AtanP1 q11EdgeS001G002082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c8c74a2c41eb071f : q11EdgeS001G002082F02AtanP2 = N3.frac (78259279034712765824597836219951787222241) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G002082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082F02AtanP2_exact : (q11EdgeS001G002082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G002082F02AtanP2 := by
  have hBridge1 : q11EdgeS001G002082F02AtanP2 = N3.frac (78259279034712765824597836219951787222241) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c8c74a2c41eb071f
  have hBridge2 : q11EdgeS001G002082F02AtanP1 = N3.frac (279748599701075833329) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_337344f4d4498e08
  have hBridge3 : q11EdgeS001G002082F02AtanDown = N3.frac (16725686823) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16725686823 : Int) * (16725686823 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (279748599701075833329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G002082F02AtanDown * q11EdgeS001G002082F02AtanDown) = N3.frac (279748599701075833329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082F02AtanDown ^ 2) = (q11EdgeS001G002082F02AtanDown * q11EdgeS001G002082F02AtanDown) := pow_two q11EdgeS001G002082F02AtanDown
  have hBridge10 : (q11EdgeS001G002082F02AtanDown ^ 2) = N3.frac (279748599701075833329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (279748599701075833329 : Int) * (279748599701075833329 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (78259279034712765824597836219951787222241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G002082F02AtanP1 * (q11EdgeS001G002082F02AtanDown ^ 2)) = N3.frac (78259279034712765824597836219951787222241) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (78259279034712765824597836219951787222241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (78259279034712765824597836219951787222241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G002082F02AtanP1 * (q11EdgeS001G002082F02AtanDown ^ 2)) = q11EdgeS001G002082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082F02AtanDown ^ 2) 1 q11EdgeS001G002082F02AtanP1 q11EdgeS001G002082F02AtanP2 q11EdgeS001G002082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e15e10148d9f0251 : q11EdgeS001G002082F02AtanP3 = N3.frac (21892923723576657871834315439597328197160979953394503197870289) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G002082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082F02AtanP3_exact : (q11EdgeS001G002082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G002082F02AtanP3 := by
  have hBridge1 : q11EdgeS001G002082F02AtanP3 = N3.frac (21892923723576657871834315439597328197160979953394503197870289) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e15e10148d9f0251
  have hBridge2 : q11EdgeS001G002082F02AtanP2 = N3.frac (78259279034712765824597836219951787222241) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c8c74a2c41eb071f
  have hBridge3 : q11EdgeS001G002082F02AtanDown = N3.frac (16725686823) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16725686823 : Int) * (16725686823 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (279748599701075833329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G002082F02AtanDown * q11EdgeS001G002082F02AtanDown) = N3.frac (279748599701075833329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082F02AtanDown ^ 2) = (q11EdgeS001G002082F02AtanDown * q11EdgeS001G002082F02AtanDown) := pow_two q11EdgeS001G002082F02AtanDown
  have hBridge10 : (q11EdgeS001G002082F02AtanDown ^ 2) = N3.frac (279748599701075833329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (78259279034712765824597836219951787222241 : Int) * (279748599701075833329 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (21892923723576657871834315439597328197160979953394503197870289 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G002082F02AtanP2 * (q11EdgeS001G002082F02AtanDown ^ 2)) = N3.frac (21892923723576657871834315439597328197160979953394503197870289) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21892923723576657871834315439597328197160979953394503197870289 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (21892923723576657871834315439597328197160979953394503197870289 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G002082F02AtanP2 * (q11EdgeS001G002082F02AtanDown ^ 2)) = q11EdgeS001G002082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082F02AtanDown ^ 2) 2 q11EdgeS001G002082F02AtanP2 q11EdgeS001G002082F02AtanP3 q11EdgeS001G002082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b6bb17552bd407fd : q11EdgeS001G002082F02AtanP4 = N3.frac (6124514755033033052262710366260392061932927749455740796693548043209979238725062081) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G002082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082F02AtanP4_exact : (q11EdgeS001G002082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G002082F02AtanP4 := by
  have hBridge1 : q11EdgeS001G002082F02AtanP4 = N3.frac (6124514755033033052262710366260392061932927749455740796693548043209979238725062081) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b6bb17552bd407fd
  have hBridge2 : q11EdgeS001G002082F02AtanP3 = N3.frac (21892923723576657871834315439597328197160979953394503197870289) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e15e10148d9f0251
  have hBridge3 : q11EdgeS001G002082F02AtanDown = N3.frac (16725686823) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16725686823 : Int) * (16725686823 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (279748599701075833329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G002082F02AtanDown * q11EdgeS001G002082F02AtanDown) = N3.frac (279748599701075833329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082F02AtanDown ^ 2) = (q11EdgeS001G002082F02AtanDown * q11EdgeS001G002082F02AtanDown) := pow_two q11EdgeS001G002082F02AtanDown
  have hBridge10 : (q11EdgeS001G002082F02AtanDown ^ 2) = N3.frac (279748599701075833329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (21892923723576657871834315439597328197160979953394503197870289 : Int) * (279748599701075833329 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (6124514755033033052262710366260392061932927749455740796693548043209979238725062081 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G002082F02AtanP3 * (q11EdgeS001G002082F02AtanDown ^ 2)) = N3.frac (6124514755033033052262710366260392061932927749455740796693548043209979238725062081) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6124514755033033052262710366260392061932927749455740796693548043209979238725062081 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (6124514755033033052262710366260392061932927749455740796693548043209979238725062081 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G002082F02AtanP3 * (q11EdgeS001G002082F02AtanDown ^ 2)) = q11EdgeS001G002082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082F02AtanDown ^ 2) 3 q11EdgeS001G002082F02AtanP3 q11EdgeS001G002082F02AtanP4 q11EdgeS001G002082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_54f800935c327ac5 : q11EdgeS001G002082F02AtanP5 = N3.frac (1713324426569068480711726948941601627574628940104350400836595902672134717083556158265736444954333897649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G002082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082F02AtanP5_exact : (q11EdgeS001G002082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G002082F02AtanP5 := by
  have hBridge1 : q11EdgeS001G002082F02AtanP5 = N3.frac (1713324426569068480711726948941601627574628940104350400836595902672134717083556158265736444954333897649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_54f800935c327ac5
  have hBridge2 : q11EdgeS001G002082F02AtanP4 = N3.frac (6124514755033033052262710366260392061932927749455740796693548043209979238725062081) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b6bb17552bd407fd
  have hBridge3 : q11EdgeS001G002082F02AtanDown = N3.frac (16725686823) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16725686823 : Int) * (16725686823 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (279748599701075833329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G002082F02AtanDown * q11EdgeS001G002082F02AtanDown) = N3.frac (279748599701075833329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082F02AtanDown ^ 2) = (q11EdgeS001G002082F02AtanDown * q11EdgeS001G002082F02AtanDown) := pow_two q11EdgeS001G002082F02AtanDown
  have hBridge10 : (q11EdgeS001G002082F02AtanDown ^ 2) = N3.frac (279748599701075833329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6124514755033033052262710366260392061932927749455740796693548043209979238725062081 : Int) * (279748599701075833329 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1713324426569068480711726948941601627574628940104350400836595902672134717083556158265736444954333897649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G002082F02AtanP4 * (q11EdgeS001G002082F02AtanDown ^ 2)) = N3.frac (1713324426569068480711726948941601627574628940104350400836595902672134717083556158265736444954333897649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1713324426569068480711726948941601627574628940104350400836595902672134717083556158265736444954333897649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1713324426569068480711726948941601627574628940104350400836595902672134717083556158265736444954333897649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G002082F02AtanP4 * (q11EdgeS001G002082F02AtanDown ^ 2)) = q11EdgeS001G002082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082F02AtanDown ^ 2) 4 q11EdgeS001G002082F02AtanP4 q11EdgeS001G002082F02AtanP5 q11EdgeS001G002082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d46310435178b57c : q11EdgeS001G002082F02AtanP6 = N3.frac (479300109166345634334004890327199521882062209546872627760743617186401694668880025859367826358136516419762718395385268943521) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G002082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082F02AtanP6_exact : (q11EdgeS001G002082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G002082F02AtanP6 := by
  have hBridge1 : q11EdgeS001G002082F02AtanP6 = N3.frac (479300109166345634334004890327199521882062209546872627760743617186401694668880025859367826358136516419762718395385268943521) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d46310435178b57c
  have hBridge2 : q11EdgeS001G002082F02AtanP5 = N3.frac (1713324426569068480711726948941601627574628940104350400836595902672134717083556158265736444954333897649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_54f800935c327ac5
  have hBridge3 : q11EdgeS001G002082F02AtanDown = N3.frac (16725686823) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16725686823 : Int) * (16725686823 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (279748599701075833329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G002082F02AtanDown * q11EdgeS001G002082F02AtanDown) = N3.frac (279748599701075833329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082F02AtanDown ^ 2) = (q11EdgeS001G002082F02AtanDown * q11EdgeS001G002082F02AtanDown) := pow_two q11EdgeS001G002082F02AtanDown
  have hBridge10 : (q11EdgeS001G002082F02AtanDown ^ 2) = N3.frac (279748599701075833329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1713324426569068480711726948941601627574628940104350400836595902672134717083556158265736444954333897649 : Int) * (279748599701075833329 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (479300109166345634334004890327199521882062209546872627760743617186401694668880025859367826358136516419762718395385268943521 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G002082F02AtanP5 * (q11EdgeS001G002082F02AtanDown ^ 2)) = N3.frac (479300109166345634334004890327199521882062209546872627760743617186401694668880025859367826358136516419762718395385268943521) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (479300109166345634334004890327199521882062209546872627760743617186401694668880025859367826358136516419762718395385268943521 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (479300109166345634334004890327199521882062209546872627760743617186401694668880025859367826358136516419762718395385268943521 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G002082F02AtanP5 * (q11EdgeS001G002082F02AtanDown ^ 2)) = q11EdgeS001G002082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082F02AtanDown ^ 2) 5 q11EdgeS001G002082F02AtanP5 q11EdgeS001G002082F02AtanP6 q11EdgeS001G002082F02AtanP5_exact hBridge19
def q11EdgeS001G002082F02AtanSeries : QI := ⟨((261307855376318998597589381274842139438417159664210430766951324217532882180975730857186638308632824144613342758841222235552190830430965174369204216817448930553 : Rat) / (5005 * 2 ^ 520)), ((261307855391943350091927095193017546000224214782802886135914763552787841745980184295185850322807623470563566698828565921543699182318288606068560344222542574343 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS001G002082F02AtanShifted : QI := ⟨((261307855376318998597589381274842139438417159664210430766951324217532882180975730857186638308632824144613342758841222235552190830430965174369204216817448930553 : Rat) / (5005 * 2 ^ 520)), ((261307855391943350091927095193017546000224214782802886135914763552787841745980184295185850322807623470563566698828565921543699182318288606068560344222542574343 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS001G002082F02AtanPositive : QI := ⟨((509713125491872257948146420929355033471277769915198458032426112572893718030611579772526514793498361764462501302689003350891774083578694278465642727670624104675507931032281173 : Rat) / (95462799072265625 * 2 ^ 520)), ((509713125492170268804397822728376938619221611637059312906084240329552235267322179242113045881305787657829005045741749051826087446619107709020773590903266243147012762899357611 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS001G002082F02AtanValue : QI := ⟨((855192214649 : Rat) / 549755813888), ((427596107325 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_635b893155bd93d2 : q11EdgeS001G002082F02AtanSeries.lo = N3.frac (261307855376318998597589381274842139438417159664210430766951324217532882180975730857186638308632824144613342758841222235552190830430965174369204216817448930553) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G002082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ebd7cccac7113443 : q11EdgeS001G002082F02AtanSeries.hi = N3.frac (261307855391943350091927095193017546000224214782802886135914763552787841745980184295185850322807623470563566698828565921543699182318288606068560344222542574343) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G002082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082F02AtanSeries_exact : atser q11EdgeS001G002082F02AtanRatio = q11EdgeS001G002082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G002082F02AtanRatio q11EdgeS001G002082F02AtanDown q11EdgeS001G002082F02AtanUp q11EdgeS001G002082F02AtanH0 q11EdgeS001G002082F02AtanP6 q11EdgeS001G002082F02AtanSeries
    q11EdgeS001G002082F02AtanDown_exact q11EdgeS001G002082F02AtanUp_exact q11EdgeS001G002082F02AtanH0_exact q11EdgeS001G002082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G002082F02AtanDown = N3.frac (16725686823) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G002082F02AtanUp = N3.frac (2090710853) (137438953472) := rfl
  have hBridge6 : q11EdgeS001G002082F02AtanH0 = N3.frac (994089529487932233554273438140692033463261359297397854006830524254445631117967582338792473395402666607598161890403869875917) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cb13509f3273b0df
  have hBridge7 : q11EdgeS001G002082F02AtanP6 = N3.frac (479300109166345634334004890327199521882062209546872627760743617186401694668880025859367826358136516419762718395385268943521) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d46310435178b57c
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (16725686823 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16725686823 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G002082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (16725686823 : Int) * (994089529487932233554273438140692033463261359297397854006830524254445631117967582338792473395402666607598161890403869875917 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (16626830144238578096275669699648678364197545571805555824950523051516763191559709150465108794001064449657766688009348776531831611941691 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G002082F02AtanDown * q11EdgeS001G002082F02AtanH0) = N3.frac (16626830144238578096275669699648678364197545571805555824950523051516763191559709150465108794001064449657766688009348776531831611941691) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (16725686823 : Int) * (479300109166345634334004890327199521882062209546872627760743617186401694668880025859367826358136516419762718395385268943521 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (8016623520146008691243841974963201201634708058284392310997253514655955159308155996683927704428436011517148435852355096776960320923783 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G002082F02AtanDown * q11EdgeS001G002082F02AtanP6) = N3.frac (8016623520146008691243841974963201201634708058284392310997253514655955159308155996683927704428436011517148435852355096776960320923783) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (8016623520146008691243841974963201201634708058284392310997253514655955159308155996683927704428436011517148435852355096776960320923783 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (8016623520146008691243841974963201201634708058284392310997253514655955159308155996683927704428436011517148435852355096776960320923783 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G002082F02AtanDown * q11EdgeS001G002082F02AtanP6) / (13 : Rat)) = N3.frac (8016623520146008691243841974963201201634708058284392310997253514655955159308155996683927704428436011517148435852355096776960320923783) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((16626830144238578096275669699648678364197545571805555824950523051516763191559709150465108794001064449657766688009348776531831611941691 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (8016623520146008691243841974963201201634708058284392310997253514655955159308155996683927704428436011517148435852355096776960320923783 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (261307855376318998597589381274842139438417159664210430766951324217532882180975730857186638308632824144613342758841222235552190830430965174369204216817448930553 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G002082F02AtanDown * q11EdgeS001G002082F02AtanH0) - ((q11EdgeS001G002082F02AtanDown * q11EdgeS001G002082F02AtanP6) / (13 : Rat))) = N3.frac (261307855376318998597589381274842139438417159664210430766951324217532882180975730857186638308632824144613342758841222235552190830430965174369204216817448930553) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((16626830144238578096275669699648678364197545571805555824950523051516763191559709150465108794001064449657766688009348776531831611941691 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (8016623520146008691243841974963201201634708058284392310997253514655955159308155996683927704428436011517148435852355096776960320923783 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (261307855376318998597595554074952651865109417422531152431876582942737761163055198742392923394105491424730789383173632131281059034726571487793722476264560243463 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G002082F02AtanDown * q11EdgeS001G002082F02AtanH0) + ((q11EdgeS001G002082F02AtanDown * q11EdgeS001G002082F02AtanP6) / (13 : Rat))) = N3.frac (261307855376318998597595554074952651865109417422531152431876582942737761163055198742392923394105491424730789383173632131281059034726571487793722476264560243463) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((2090710853 : Int) * 1099511627776 - (16725686823 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G002082F02AtanUp - q11EdgeS001G002082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((261307855376318998597595554074952651865109417422531152431876582942737761163055198742392923394105491424730789383173632131281059034726571487793722476264560243463 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (261307855391943350091927095193017546000224214782802886135914763552787841745980184295185850322807623470563566698828565921543699182318288606068560344222542574343 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G002082F02AtanDown * q11EdgeS001G002082F02AtanH0) + ((q11EdgeS001G002082F02AtanDown * q11EdgeS001G002082F02AtanP6) / (13 : Rat))) + (q11EdgeS001G002082F02AtanUp - q11EdgeS001G002082F02AtanDown)) = N3.frac (261307855391943350091927095193017546000224214782802886135914763552787841745980184295185850322807623470563566698828565921543699182318288606068560344222542574343) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G002082F02AtanSeries.lo = N3.frac (261307855376318998597589381274842139438417159664210430766951324217532882180975730857186638308632824144613342758841222235552190830430965174369204216817448930553) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_635b893155bd93d2
  have hBridge52 : q11EdgeS001G002082F02AtanSeries.hi = N3.frac (261307855391943350091927095193017546000224214782802886135914763552787841745980184295185850322807623470563566698828565921543699182318288606068560344222542574343) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ebd7cccac7113443
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (261307855376318998597589381274842139438417159664210430766951324217532882180975730857186638308632824144613342758841222235552190830430965174369204216817448930553 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (261307855376318998597589381274842139438417159664210430766951324217532882180975730857186638308632824144613342758841222235552190830430965174369204216817448930553 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G002082F02AtanDown * q11EdgeS001G002082F02AtanH0) - ((q11EdgeS001G002082F02AtanDown * q11EdgeS001G002082F02AtanP6) / (13 : Rat))) = q11EdgeS001G002082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (261307855391943350091927095193017546000224214782802886135914763552787841745980184295185850322807623470563566698828565921543699182318288606068560344222542574343 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (261307855391943350091927095193017546000224214782802886135914763552787841745980184295185850322807623470563566698828565921543699182318288606068560344222542574343 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G002082F02AtanDown * q11EdgeS001G002082F02AtanH0) + ((q11EdgeS001G002082F02AtanDown * q11EdgeS001G002082F02AtanP6) / (13 : Rat))) + (q11EdgeS001G002082F02AtanUp - q11EdgeS001G002082F02AtanDown)) = q11EdgeS001G002082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f3171d68354e1dca : q11EdgeS001G002082F02AtanShifted.lo = N3.frac (261307855376318998597589381274842139438417159664210430766951324217532882180975730857186638308632824144613342758841222235552190830430965174369204216817448930553) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G002082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5009e5811f795f73 : q11EdgeS001G002082F02AtanShifted.hi = N3.frac (261307855391943350091927095193017546000224214782802886135914763552787841745980184295185850322807623470563566698828565921543699182318288606068560344222542574343) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G002082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082F02AtanShifted_exact : atanS q11EdgeS001G002082F02AtanReduced = q11EdgeS001G002082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G002082F02AtanReduced q11EdgeS001G002082F02AtanRatio q11EdgeS001G002082F02AtanIndex q11EdgeS001G002082F02AtanSeries q11EdgeS001G002082F02AtanShifted
    q11EdgeS001G002082F02AtanIndex_exact q11EdgeS001G002082F02AtanRatio_exact q11EdgeS001G002082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G002082F02AtanSeries.lo = N3.frac (261307855376318998597589381274842139438417159664210430766951324217532882180975730857186638308632824144613342758841222235552190830430965174369204216817448930553) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_635b893155bd93d2
  have hBridge5 : q11EdgeS001G002082F02AtanSeries.hi = N3.frac (261307855391943350091927095193017546000224214782802886135914763552787841745980184295185850322807623470563566698828565921543699182318288606068560344222542574343) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ebd7cccac7113443
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (261307855376318998597589381274842139438417159664210430766951324217532882180975730857186638308632824144613342758841222235552190830430965174369204216817448930553 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (261307855376318998597589381274842139438417159664210430766951324217532882180975730857186638308632824144613342758841222235552190830430965174369204216817448930553 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G002082F02AtanSeries.lo) = N3.frac (261307855376318998597589381274842139438417159664210430766951324217532882180975730857186638308632824144613342758841222235552190830430965174369204216817448930553) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (261307855391943350091927095193017546000224214782802886135914763552787841745980184295185850322807623470563566698828565921543699182318288606068560344222542574343 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (261307855391943350091927095193017546000224214782802886135914763552787841745980184295185850322807623470563566698828565921543699182318288606068560344222542574343 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G002082F02AtanSeries.hi) = N3.frac (261307855391943350091927095193017546000224214782802886135914763552787841745980184295185850322807623470563566698828565921543699182318288606068560344222542574343) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G002082F02AtanShifted.lo = N3.frac (261307855376318998597589381274842139438417159664210430766951324217532882180975730857186638308632824144613342758841222235552190830430965174369204216817448930553) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f3171d68354e1dca
  have hBridge17 : q11EdgeS001G002082F02AtanShifted.hi = N3.frac (261307855391943350091927095193017546000224214782802886135914763552787841745980184295185850322807623470563566698828565921543699182318288606068560344222542574343) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5009e5811f795f73
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (261307855376318998597589381274842139438417159664210430766951324217532882180975730857186638308632824144613342758841222235552190830430965174369204216817448930553 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (261307855376318998597589381274842139438417159664210430766951324217532882180975730857186638308632824144613342758841222235552190830430965174369204216817448930553 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G002082F02AtanSeries.lo) = q11EdgeS001G002082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (261307855391943350091927095193017546000224214782802886135914763552787841745980184295185850322807623470563566698828565921543699182318288606068560344222542574343 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (261307855391943350091927095193017546000224214782802886135914763552787841745980184295185850322807623470563566698828565921543699182318288606068560344222542574343 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G002082F02AtanSeries.hi) = q11EdgeS001G002082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G002082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_23c05386132fa4e3 : q11EdgeS001G002082F02AtanPositive.lo = N3.frac (509713125491872257948146420929355033471277769915198458032426112572893718030611579772526514793498361764462501302689003350891774083578694278465642727670624104675507931032281173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G002082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_24adbb427a9d90c4 : q11EdgeS001G002082F02AtanPositive.hi = N3.frac (509713125492170268804397822728376938619221611637059312906084240329552235267322179242113045881305787657829005045741749051826087446619107709020773590903266243147012762899357611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G002082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082F02AtanPositive_exact : atanP q11EdgeS001G002082F02AtanMagnitude = q11EdgeS001G002082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G002082F02AtanMagnitude q11EdgeS001G002082F02AtanReduced q11EdgeS001G002082F02AtanShifted q11EdgeS001G002082F02AtanPositive
    q11EdgeS001G002082F02AtanReduced_exact q11EdgeS001G002082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G002082F02AtanMagnitude = N3.frac (6136123247047551460709) (93342237725000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (93342237725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93342237724999999999 rfl
  have hInt7 : (1 : Int) * 93342237725000000000 < (6136123247047551460709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6042781009322551460708 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G002082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G002082F02AtanShifted.lo = N3.frac (261307855376318998597589381274842139438417159664210430766951324217532882180975730857186638308632824144613342758841222235552190830430965174369204216817448930553) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f3171d68354e1dca
  have hBridge24 : q11EdgeS001G002082F02AtanShifted.hi = N3.frac (261307855391943350091927095193017546000224214782802886135914763552787841745980184295185850322807623470563566698828565921543699182318288606068560344222542574343) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5009e5811f795f73
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (261307855391943350091927095193017546000224214782802886135914763552787841745980184295185850322807623470563566698828565921543699182318288606068560344222542574343 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (509713125491872257948146420929355033471277769915198458032426112572893718030611579772526514793498361764462501302689003350891774083578694278465642727670624104675507931032281173 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G002082F02AtanShifted.hi) = N3.frac (509713125491872257948146420929355033471277769915198458032426112572893718030611579772526514793498361764462501302689003350891774083578694278465642727670624104675507931032281173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (261307855376318998597589381274842139438417159664210430766951324217532882180975730857186638308632824144613342758841222235552190830430965174369204216817448930553 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (509713125492170268804397822728376938619221611637059312906084240329552235267322179242113045881305787657829005045741749051826087446619107709020773590903266243147012762899357611 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G002082F02AtanShifted.lo) = N3.frac (509713125492170268804397822728376938619221611637059312906084240329552235267322179242113045881305787657829005045741749051826087446619107709020773590903266243147012762899357611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G002082F02AtanPositive.lo = N3.frac (509713125491872257948146420929355033471277769915198458032426112572893718030611579772526514793498361764462501302689003350891774083578694278465642727670624104675507931032281173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_23c05386132fa4e3
  have hBridge46 : q11EdgeS001G002082F02AtanPositive.hi = N3.frac (509713125492170268804397822728376938619221611637059312906084240329552235267322179242113045881305787657829005045741749051826087446619107709020773590903266243147012762899357611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_24adbb427a9d90c4
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (509713125491872257948146420929355033471277769915198458032426112572893718030611579772526514793498361764462501302689003350891774083578694278465642727670624104675507931032281173 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (509713125491872257948146420929355033471277769915198458032426112572893718030611579772526514793498361764462501302689003350891774083578694278465642727670624104675507931032281173 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G002082F02AtanShifted.hi) = q11EdgeS001G002082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (509713125492170268804397822728376938619221611637059312906084240329552235267322179242113045881305787657829005045741749051826087446619107709020773590903266243147012762899357611 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (509713125492170268804397822728376938619221611637059312906084240329552235267322179242113045881305787657829005045741749051826087446619107709020773590903266243147012762899357611 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G002082F02AtanShifted.lo) = q11EdgeS001G002082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G002082F02AtanValue_exact : atanI q11EdgeS001G002082F02AtanArgument = q11EdgeS001G002082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G002082F02AtanArgument q11EdgeS001G002082F02AtanMagnitude q11EdgeS001G002082F02AtanPositive q11EdgeS001G002082F02AtanValue
    q11EdgeS001G002082F02AtanMagnitude_exact q11EdgeS001G002082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G002082F02AtanArgument = N3.frac (6136123247047551460709) (93342237725000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (93342237725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93342237724999999999 rfl
  have hInt7 : (0 : Int) * 93342237725000000000 ≤ (6136123247047551460709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6136123247047551460709 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G002082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G002082F02AtanPositive.lo = N3.frac (509713125491872257948146420929355033471277769915198458032426112572893718030611579772526514793498361764462501302689003350891774083578694278465642727670624104675507931032281173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_23c05386132fa4e3
  have hBridge10 : q11EdgeS001G002082F02AtanPositive.hi = N3.frac (509713125492170268804397822728376938619221611637059312906084240329552235267322179242113045881305787657829005045741749051826087446619107709020773590903266243147012762899357611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_24adbb427a9d90c4
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1710384429298 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (509713125491872257948146420929355033471277769915198458032426112572893718030611579772526514793498361764462501302689003350891774083578694278465642727670624104675507931032281173 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 97848924087973947980837166160633790413285323287153550801871005280171849859750088049109785071945123723045408894260559127823798470480752431407089570991732728901416527748661248 rfl
  have hInt13 : (509713125491872257948146420929355033471277769915198458032426112572893718030611579772526514793498361764462501302689003350891774083578694278465642727670624104675507931032281173 : Int) * 1099511627776 < ((1710384429298 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 229817475762429853207483122491808884723600545521757234625406460666251143160357834894705551169877882407758348186908203980198848909762375413231096040704804871098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS001G002082F02AtanPositive.lo) = N3.frac (1710384429298) 1099511627776 := root129_rdn_cert (1710384429298 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1710384429300 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (509713125492170268804397822728376938619221611637059312906084240329552235267322179242113045881305787657829005045741749051826087446619107709020773590903266243147012762899357611 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 97848925889468484316906611404598626314530640388993638830767048843973583477491167145665279666017648670162928873564765869234958591921895328387291007389065407319828135344603135 rfl
  have hInt17 : (509713125492170268804397822728376938619221611637059312906084240329552235267322179242113045881305787657829005045741749051826087446619107709020773590903266243147012762899357611 : Int) * 1099511627776 ≤ (1710384429300 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 229817473960935316871413677247844048822355228419917146596510417102449409542616755798150056575805357460640828207603997238787688788321232516250894604307472192680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS001G002082F02AtanPositive.hi) = N3.frac (1710384429300) 1099511627776 := root129_rup_cert (1710384429300 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G002082F02AtanValue.lo = N3.frac (855192214649) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G002082F02AtanValue.hi = N3.frac (427596107325) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1710384429298 : Int) * 549755813888 = (855192214649 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G002082F02AtanPositive.lo) = q11EdgeS001G002082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1710384429300 : Int) * 274877906944 = (427596107325 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G002082F02AtanPositive.hi) = q11EdgeS001G002082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G002082F02 : EV := ⟨⟨((3309216244601 : Rat) / 1099511627776), ((1654608122355 : Rat) / 549755813888)⟩, ⟨((3496672437241 : Rat) / 2199023255552), ((3496672437285 : Rat) / 2199023255552)⟩, ⟨((855192214649 : Rat) / 549755813888), ((427596107325 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS001G002082F02AtU_exact : edge q11EdgeS001G002082F02U q11EdgeS001G002082Y = q11EdgeS001G002082F02 := by
  refine q11Edge082_exact q11EdgeS001G002082F02U q11EdgeS001G002082Y q11EdgeS001G002082F02LogArgument q11EdgeS001G002082F02AtanArgument q11EdgeS001G002082F02LogValue q11EdgeS001G002082F02AtanValue q11EdgeS001G002082F02
    q11EdgeS001G002082F02LogArgument_exact q11EdgeS001G002082F02AtanArgument_exact q11EdgeS001G002082F02LogValue_exact q11EdgeS001G002082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G002082F02U = N3.frac (6136123247047551460709) (1251329154416355205000) := rfl
  have hBridge5 : q11EdgeS001G002082Y = N3.frac (18668447545000000) (250265830883271041) := rfl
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
  have hInt17 : 0 < (1251329154416355205000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1251329154416355204999 rfl
  have hInt18 : (0 : Int) * 1251329154416355205000 ≤ (6136123247047551460709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6136123247047551460709 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G002082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250265830883271041 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250265830883271040 rfl
  have hInt22 : (0 : Int) * 250265830883271041 ≤ (18668447545000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18668447545000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G002082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G002082F02LogValue.lo = N3.frac (3496672437241) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G002082F02LogValue.hi = N3.frac (3496672437285) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3496672437241 : Int) * (2199023255552 : Int) = (3496672437241 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082F02LogValue.lo) = N3.frac (3496672437241) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3496672437285 : Int) * (2199023255552 : Int) = (3496672437285 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082F02LogValue.hi) = N3.frac (3496672437285) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G002082F02AtanValue.lo = N3.frac (855192214649) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G002082F02AtanValue.hi = N3.frac (427596107325) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3496672437241 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1297649181689 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082F02LogValue.lo) - (1 : Rat)) = N3.frac (1297649181689) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1251329154416355205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2751701910911784741373120348160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (6136123247047551460709 : Int) * (1297649181689 : Int) * (2751701910911784741373120348160000 : Int) = (7962535310274104738260150485757501 : Int) * 1251329154416355205000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G002082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082F02LogValue.lo) - (1 : Rat))) = N3.frac (7962535310274104738260150485757501) (2751701910911784741373120348160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250265830883271041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2149767117899831829197750272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (18668447545000000 : Int) * (855192214649 : Int) * (2149767117899831829197750272 : Int) = (249454859376050579479765625 : Int) * 250265830883271041 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G002082Y * q11EdgeS001G002082F02AtanValue.lo) = N3.frac (249454859376050579479765625) (2149767117899831829197750272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2751701910911784741373120348160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2149767117899831829197750272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2751701910911784741373120348160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((7962535310274104738260150485757501 : Int) * 2149767117899831829197750272 + (249454859376050579479765625 : Int) * 2751701910911784741373120348160000) * (2751701910911784741373120348160000 : Int) = (8281837530275449479994250485757501 : Int) * 2751701910911784741373120348160000 * 2149767117899831829197750272 := rfl
  have hBridge57 : ((q11EdgeS001G002082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G002082Y * q11EdgeS001G002082F02AtanValue.lo)) = N3.frac (8281837530275449479994250485757501) (2751701910911784741373120348160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3496672437285 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1297649181733 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082F02LogValue.hi) - (1 : Rat)) = N3.frac (1297649181733) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1251329154416355205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2751701910911784741373120348160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (6136123247047551460709 : Int) * (1297649181733 : Int) * (2751701910911784741373120348160000 : Int) = (7962535310544094161130242750028697 : Int) * 1251329154416355205000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G002082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082F02LogValue.hi) - (1 : Rat))) = N3.frac (7962535310544094161130242750028697) (2751701910911784741373120348160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250265830883271041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1074883558949915914598875136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (18668447545000000 : Int) * (427596107325 : Int) * (1074883558949915914598875136 : Int) = (124727429688171136986328125 : Int) * 250265830883271041 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS001G002082Y * q11EdgeS001G002082F02AtanValue.hi) = N3.frac (124727429688171136986328125) (1074883558949915914598875136) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2751701910911784741373120348160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1074883558949915914598875136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2751701910911784741373120348160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((7962535310544094161130242750028697 : Int) * 1074883558949915914598875136 + (124727429688171136986328125 : Int) * 2751701910911784741373120348160000) * (2751701910911784741373120348160000 : Int) = (8281837530545812271815242750028697 : Int) * 2751701910911784741373120348160000 * 1074883558949915914598875136 := rfl
  have hBridge77 : ((q11EdgeS001G002082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G002082Y * q11EdgeS001G002082F02AtanValue.hi)) = N3.frac (8281837530545812271815242750028697) (2751701910911784741373120348160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2751701910911784741373120348160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3309216244601 : Int) * 2751701910911784741373120348160000 ≤ (8281837530275449479994250485757501 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 635373757279748053055788627787776 rfl
  have hInt80 : (8281837530275449479994250485757501 : Int) * 1099511627776 < ((3309216244601 : Int)+1) * 2751701910911784741373120348160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2116328153632036688317331720372223 rfl
  have hBridge81 : (rdn ((q11EdgeS001G002082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G002082Y * q11EdgeS001G002082F02AtanValue.lo))) = N3.frac (3309216244601) 1099511627776 := root129_rdn_cert (3309216244601 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2751701910911784741373120348160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3309216244710 : Int)-1) * 2751701910911784741373120348160000 < (8281837530545812271815242750028697 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 718600703970019681085471296847871 rfl
  have hInt84 : (8281837530545812271815242750028697 : Int) * 1099511627776 ≤ (3309216244710 : Int) * 2751701910911784741373120348160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2033101206941765060287649051312128 rfl
  have hBridge85 : (rup ((q11EdgeS001G002082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G002082Y * q11EdgeS001G002082F02AtanValue.hi))) = N3.frac (3309216244710) 1099511627776 := root129_rup_cert (3309216244710 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G002082F02.g.lo = N3.frac (3309216244601) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3309216244601 : Int) * 1099511627776 = (3309216244601 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G002082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G002082Y * q11EdgeS001G002082F02AtanValue.lo))) = q11EdgeS001G002082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G002082F02.g.hi = N3.frac (1654608122355) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3309216244710 : Int) * 549755813888 = (1654608122355 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G002082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G002082Y * q11EdgeS001G002082F02AtanValue.hi))) = q11EdgeS001G002082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G002082F02.l.lo = N3.frac (3496672437241) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3496672437241 : Int) * 2199023255552 = (3496672437241 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082F02LogValue.lo) = q11EdgeS001G002082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G002082F02.l.hi = N3.frac (3496672437285) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3496672437285 : Int) * 2199023255552 = (3496672437285 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082F02LogValue.hi) = q11EdgeS001G002082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G002082F02.a.lo = N3.frac (855192214649) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (855192214649 : Int) * 549755813888 = (855192214649 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G002082F02AtanValue.lo = q11EdgeS001G002082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G002082F02.a.hi = N3.frac (427596107325) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (427596107325 : Int) * 274877906944 = (427596107325 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS001G002082F02AtanValue.hi = q11EdgeS001G002082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G002082F02_exact : edge (q11EdgeS001G002082X + frequencyEdge 2) q11EdgeS001G002082Y = q11EdgeS001G002082F02 := by
  rw [q11EdgeS001G002082F02U_exact]
  exact q11EdgeS001G002082F02AtU_exact

end Li2Lean.P0.Q11Data
end
