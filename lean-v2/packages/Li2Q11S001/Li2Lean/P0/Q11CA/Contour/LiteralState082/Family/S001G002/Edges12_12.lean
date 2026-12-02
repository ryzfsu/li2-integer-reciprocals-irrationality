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
def q11EdgeS001G002082F03U : Rat := ((7387452401463906665709 : Rat) / 1251329154416355205000)
def q11EdgeS001G002082F03LogArgument : Rat := ((54583165757238352037254547229107241876472681 : Rat) / 1565824652692350529045644796730592025000000)
def q11EdgeS001G002082F03AtanArgument : Rat := ((7387452401463906665709 : Rat) / 93342237725000000000)
theorem q11EdgeS001G002082F03U_exact : q11EdgeS001G002082X + frequencyEdge 3 = q11EdgeS001G002082F03U := by
  have hBridge1 : q11EdgeS001G002082X = N3.frac (3007800361006663448209) (1251329154416355205000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1251329154416355205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1251329154416355205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007800361006663448209 : Int) * 2 + (7 : Int) * 1251329154416355205000) * (1251329154416355205000 : Int) = (7387452401463906665709 : Int) * 1251329154416355205000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G002082X + frequencyEdge 3) = N3.frac (7387452401463906665709) (1251329154416355205000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G002082F03U = N3.frac (7387452401463906665709) (1251329154416355205000) := rfl
  have hInt9 : (1251329154416355205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1251329154416355205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7387452401463906665709 : Int) * 1251329154416355205000 = (7387452401463906665709 : Int) * 1251329154416355205000 := rfl
  have hBridge12 : (q11EdgeS001G002082X + frequencyEdge 3) = q11EdgeS001G002082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G002082F03LogArgument_exact : q11EdgeS001G002082F03U ^ 2 + q11EdgeS001G002082Y ^ 2 = q11EdgeS001G002082F03LogArgument := by
  have hBridge1 : q11EdgeS001G002082F03U = N3.frac (7387452401463906665709) (1251329154416355205000) := rfl
  have hInt2 : (1251329154416355205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1251329154416355205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1565824652692350529045644796730592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7387452401463906665709 : Int) * (7387452401463906665709 : Int) * (1565824652692350529045644796730592025000000 : Int) = (54574452983894841624078922229107241876472681 : Int) * 1251329154416355205000 * 1251329154416355205000 := rfl
  have hBridge6 : (q11EdgeS001G002082F03U * q11EdgeS001G002082F03U) = N3.frac (54574452983894841624078922229107241876472681) (1565824652692350529045644796730592025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082F03U ^ 2) = (q11EdgeS001G002082F03U * q11EdgeS001G002082F03U) := pow_two q11EdgeS001G002082F03U
  have hBridge8 : (q11EdgeS001G002082F03U ^ 2) = N3.frac (54574452983894841624078922229107241876472681) (1565824652692350529045644796730592025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((54574452983894841624078922229107241876472681 : Int) * 62632986107694021161825791869223681 + (348510933740416527025000000000000 : Int) * 1565824652692350529045644796730592025000000) * (1565824652692350529045644796730592025000000 : Int) = (54583165757238352037254547229107241876472681 : Int) * 1565824652692350529045644796730592025000000 * 62632986107694021161825791869223681 := rfl
  have hBridge21 : ((q11EdgeS001G002082F03U ^ 2) + (q11EdgeS001G002082Y ^ 2)) = N3.frac (54583165757238352037254547229107241876472681) (1565824652692350529045644796730592025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G002082F03LogArgument = N3.frac (54583165757238352037254547229107241876472681) (1565824652692350529045644796730592025000000) := rfl
  have hInt23 : (1565824652692350529045644796730592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1565824652692350529045644796730592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54583165757238352037254547229107241876472681 : Int) * 1565824652692350529045644796730592025000000 = (54583165757238352037254547229107241876472681 : Int) * 1565824652692350529045644796730592025000000 := rfl
  have hBridge26 : ((q11EdgeS001G002082F03U ^ 2) + (q11EdgeS001G002082Y ^ 2)) = q11EdgeS001G002082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G002082F03AtanArgument_exact : q11EdgeS001G002082F03U / q11EdgeS001G002082Y = q11EdgeS001G002082F03AtanArgument := by
  have hBridge1 : q11EdgeS001G002082F03U = N3.frac (7387452401463906665709) (1251329154416355205000) := rfl
  have hBridge2 : q11EdgeS001G002082Y = N3.frac (18668447545000000) (250265830883271041) := rfl
  have hInt3 : (1251329154416355205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250265830883271041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (93342237725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (18668447545000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7387452401463906665709 : Int) * 250265830883271041 * (93342237725000000000 : Int) = (7387452401463906665709 : Int) * 1251329154416355205000 * (18668447545000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G002082F03U / q11EdgeS001G002082Y) = N3.frac (7387452401463906665709) (93342237725000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G002082F03AtanArgument = N3.frac (7387452401463906665709) (93342237725000000000) := rfl
  have hInt10 : (93342237725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (93342237725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (7387452401463906665709 : Int) * 93342237725000000000 = (7387452401463906665709 : Int) * 93342237725000000000 := rfl
  have hBridge13 : (q11EdgeS001G002082F03U / q11EdgeS001G002082Y) = q11EdgeS001G002082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G002082F03LogK : Int := 5
def q11EdgeS001G002082F03LogDown : Rat := ((1197747967175 : Rat) / 1099511627776)
def q11EdgeS001G002082F03LogUp : Rat := ((149718495897 : Rat) / 137438953472)
def q11EdgeS001G002082F03LogY : Rat := ((98236339399 : Rat) / 2297259594951)
theorem q11EdgeS001G002082F03LogK_exact : logRed q11EdgeS001G002082F03LogArgument = q11EdgeS001G002082F03LogK := by
  have hBridge1 : q11EdgeS001G002082F03LogArgument = N3.frac (54583165757238352037254547229107241876472681) (1565824652692350529045644796730592025000000) := rfl
  have hInt2 : (1565824652692350529045644796730592025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-612690612651879885389165449901370845962279 : Int) * 54583165757238352037254547229107241876472681 + (21357815008710427850029541487707994032237588 : Int) * 1565824652692350529045644796730592025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G002082F03LogArgument.num = (54583165757238352037254547229107241876472681 : Int) ∧ q11EdgeS001G002082F03LogArgument.den = (1565824652692350529045644796730592025000000 : Nat) := N3.canonical hInt2 (-612690612651879885389165449901370845962279) (21357815008710427850029541487707994032237588) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 54583165757238352037254547229107241876472681 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (54583165757238352037254547229107241876472681 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 54583165757238352037254547229107241876472681 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1565824652692350529045644796730592025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1565824652692350529045644796730592025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1565824652692350529045644796730592025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (1565824652692350529045644796730592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50106388886155216929460633495378944800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54583165757238352037254547229107241876472681 : Int) * 1 * (50106388886155216929460633495378944800000000 : Int) = (54583165757238352037254547229107241876472681 : Int) * 1565824652692350529045644796730592025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS001G002082F03LogArgument / pow2z (5 : Int)) = N3.frac (54583165757238352037254547229107241876472681) (50106388886155216929460633495378944800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (50106388886155216929460633495378944800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50106388886155216929460633495378944799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (54583165757238352037254547229107241876472681 : Int) * 3 ≤ (4 : Int) * 50106388886155216929460633495378944800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36676058272905811606078892294194053570581957 rfl
  have hBridge42 : (q11EdgeS001G002082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (50106388886155216929460633495378944800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50106388886155216929460633495378944799999999 rfl
  have hInt45 : (2 : Int) * 50106388886155216929460633495378944800000000 ≤ (54583165757238352037254547229107241876472681 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 63536719499404622252842374696563836029418043 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G002082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 140 = 5 := rfl
  have he : (Nat.log2 q11EdgeS001G002082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G002082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 54583165757238352037254547229107241876472681 : Int) - (Nat.log2 1565824652692350529045644796730592025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G002082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS001G002082F03LogDown_exact : rdn (q11EdgeS001G002082F03LogArgument / pow2z q11EdgeS001G002082F03LogK) = q11EdgeS001G002082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G002082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G002082F03LogK]
  have hBridge8 : pow2z q11EdgeS001G002082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082F03LogArgument = N3.frac (54583165757238352037254547229107241876472681) (1565824652692350529045644796730592025000000) := rfl
  have hInt10 : (1565824652692350529045644796730592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50106388886155216929460633495378944800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (54583165757238352037254547229107241876472681 : Int) * 1 * (50106388886155216929460633495378944800000000 : Int) = (54583165757238352037254547229107241876472681 : Int) * 1565824652692350529045644796730592025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G002082F03LogArgument / pow2z q11EdgeS001G002082F03LogK) = N3.frac (54583165757238352037254547229107241876472681) (50106388886155216929460633495378944800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50106388886155216929460633495378944800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1197747967175 : Int) * 50106388886155216929460633495378944800000000 ≤ (54583165757238352037254547229107241876472681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35940524114853879655728032373693263504787456 rfl
  have hInt18 : (54583165757238352037254547229107241876472681 : Int) * 1099511627776 < ((1197747967175 : Int)+1) * 50106388886155216929460633495378944800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14165864771301337273732601121685681295212543 rfl
  have hBridge19 : (rdn (q11EdgeS001G002082F03LogArgument / pow2z q11EdgeS001G002082F03LogK)) = N3.frac (1197747967175) 1099511627776 := root129_rdn_cert (1197747967175 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G002082F03LogDown = N3.frac (1197747967175) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1197747967175 : Int) * 1099511627776 = (1197747967175 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G002082F03LogArgument / pow2z q11EdgeS001G002082F03LogK)) = q11EdgeS001G002082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G002082F03LogUp_exact : rup (q11EdgeS001G002082F03LogArgument / pow2z q11EdgeS001G002082F03LogK) = q11EdgeS001G002082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G002082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G002082F03LogK]
  have hBridge8 : pow2z q11EdgeS001G002082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082F03LogArgument = N3.frac (54583165757238352037254547229107241876472681) (1565824652692350529045644796730592025000000) := rfl
  have hInt10 : (1565824652692350529045644796730592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50106388886155216929460633495378944800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (54583165757238352037254547229107241876472681 : Int) * 1 * (50106388886155216929460633495378944800000000 : Int) = (54583165757238352037254547229107241876472681 : Int) * 1565824652692350529045644796730592025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G002082F03LogArgument / pow2z q11EdgeS001G002082F03LogK) = N3.frac (54583165757238352037254547229107241876472681) (50106388886155216929460633495378944800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50106388886155216929460633495378944800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1197747967176 : Int)-1) * 50106388886155216929460633495378944800000000 < (54583165757238352037254547229107241876472681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35940524114853879655728032373693263504787455 rfl
  have hInt18 : (54583165757238352037254547229107241876472681 : Int) * 1099511627776 ≤ (1197747967176 : Int) * 50106388886155216929460633495378944800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14165864771301337273732601121685681295212544 rfl
  have hBridge19 : (rup (q11EdgeS001G002082F03LogArgument / pow2z q11EdgeS001G002082F03LogK)) = N3.frac (1197747967176) 1099511627776 := root129_rup_cert (1197747967176 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G002082F03LogUp = N3.frac (149718495897) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1197747967176 : Int) * 137438953472 = (149718495897 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G002082F03LogArgument / pow2z q11EdgeS001G002082F03LogK)) = q11EdgeS001G002082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G002082F03LogY_exact : logCoordinate q11EdgeS001G002082F03LogDown = q11EdgeS001G002082F03LogY := by
  have hBridge1 : q11EdgeS001G002082F03LogDown = N3.frac (1197747967175) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1197747967175 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (98236339399 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G002082F03LogDown - (1 : Rat)) = N3.frac (98236339399) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1197747967175 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2297259594951 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G002082F03LogDown + (1 : Rat)) = N3.frac (2297259594951) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2297259594951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2297259594951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (98236339399 : Int) * 1099511627776 * (2297259594951 : Int) = (98236339399 : Int) * 1099511627776 * (2297259594951 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G002082F03LogDown - (1 : Rat)) / (q11EdgeS001G002082F03LogDown + (1 : Rat))) = N3.frac (98236339399) (2297259594951) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G002082F03LogDown = ((q11EdgeS001G002082F03LogDown - (1 : Rat)) / (q11EdgeS001G002082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G002082F03LogDown = N3.frac (98236339399) (2297259594951) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G002082F03LogY = N3.frac (98236339399) (2297259594951) := rfl
  have hInt23 : (2297259594951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2297259594951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (98236339399 : Int) * 2297259594951 = (98236339399 : Int) * 2297259594951 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G002082F03LogDown = q11EdgeS001G002082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G002082F03LogH0 : Rat := ((47787296444871713392948730091775745964454628529545685923126369449118753301178907449327565258018165391028024297691871103221964 : Rat) / 47758153909816164270873321434287454897116839947758927525751873201972836545893691530409708269515691131108849625351685645723345)
def q11EdgeS001G002082F03LogH1 : Rat := ((3019833410929116889195445671090407305483057558780679150950375109917845601844204270836262575724595819 : Rat) / 9049558306905642697064261305312641524548204138411386095011991857186191996664099702447580503648845345)
def q11EdgeS001G002082F03LogH2 : Rat := ((343403663972441339783244545038439018951028838185188690185777877639573175904 : Rat) / 1714775359716163689509210503427329316904542659204165048007226547630699167345)
def q11EdgeS001G002082F03LogH3 : Rat := ((9296879596084957973131928880790114333890229604087 : Rat) / 64985592325447799408985803619832421137891503337869)
def q11EdgeS001G002082F03LogH4 : Rat := ((195751755952678108110260 : Rat) / 1759133882198144194897467)
def q11EdgeS001G002082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G002082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G002082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G002082F03LogP1 : Rat := ((9650378378515519681201 : Rat) / 5277401646594432584692401)
def q11EdgeS001G002082F03LogP2 : Rat := ((93129802848519830854056927485661580672802401 : Rat) / 27850968139477628318136772979928180487667787144801)
def q11EdgeS001G002082F03LogP3 : Rat := ((898737835804768831252989171485352293965028815843902414854787363601 : Rat) / 146980745118528316243646614579485370020389370788928432686333704082631357201)
def q11EdgeS001G002082F03LogP4 : Rat := ((8673160178604172401009528459533420264455247906792965378843253094168408647570230791364801 : Rat) / 775676426306197945462650969026797844961274640435261665286742159187387885428351403066935471741329601)
def q11EdgeS001G002082F03LogP5 : Rat := ((83699277461003508329565929995193841730507971792281714927332840385555112728435432323657601621495154155212806001 : Rat) / 4093556049412814080360570408653210419752871995522193787921589131597671703933744988320832137387059239809329967887287341062001)
def q11EdgeS001G002082F03LogP6 : Rat := ((807729697507039619799236522274680670428681646691979288793638854337806432158625071504486267922419153129435961559820702599948179687201 : Rat) / 21603339435597785464222523606795144714173560723627446015475171807303803977940186751968988781616195603384831823525370241018664579446746200879254554401)
theorem q11EdgeS001G002082F03LogH6_exact : hsum (q11EdgeS001G002082F03LogY ^ 2) 6 0 = q11EdgeS001G002082F03LogH6 := by
  have hBridge1 : q11EdgeS001G002082F03LogY = N3.frac (98236339399) (2297259594951) := rfl
  have hInt2 : (2297259594951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2297259594951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5277401646594432584692401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (98236339399 : Int) * (98236339399 : Int) * (5277401646594432584692401 : Int) = (9650378378515519681201 : Int) * 2297259594951 * 2297259594951 := rfl
  have hBridge6 : (q11EdgeS001G002082F03LogY * q11EdgeS001G002082F03LogY) = N3.frac (9650378378515519681201) (5277401646594432584692401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082F03LogY ^ 2) = (q11EdgeS001G002082F03LogY * q11EdgeS001G002082F03LogY) := pow_two q11EdgeS001G002082F03LogY
  have hBridge8 : (q11EdgeS001G002082F03LogY ^ 2) = N3.frac (9650378378515519681201) (5277401646594432584692401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G002082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G002082F03LogH5_exact : hsum (q11EdgeS001G002082F03LogY ^ 2) 5 1 = q11EdgeS001G002082F03LogH5 := by
  have hBridge1 : q11EdgeS001G002082F03LogY = N3.frac (98236339399) (2297259594951) := rfl
  have hInt2 : (2297259594951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2297259594951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5277401646594432584692401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (98236339399 : Int) * (98236339399 : Int) * (5277401646594432584692401 : Int) = (9650378378515519681201 : Int) * 2297259594951 * 2297259594951 := rfl
  have hBridge6 : (q11EdgeS001G002082F03LogY * q11EdgeS001G002082F03LogY) = N3.frac (9650378378515519681201) (5277401646594432584692401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082F03LogY ^ 2) = (q11EdgeS001G002082F03LogY * q11EdgeS001G002082F03LogY) := pow_two q11EdgeS001G002082F03LogY
  have hBridge8 : (q11EdgeS001G002082F03LogY ^ 2) = N3.frac (9650378378515519681201) (5277401646594432584692401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G002082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5277401646594432584692401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9650378378515519681201 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5277401646594432584692401 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G002082F03LogY ^ 2) * q11EdgeS001G002082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G002082F03LogY ^ 2) * q11EdgeS001G002082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G002082F03LogY ^ 2) * q11EdgeS001G002082F03LogH6)) = q11EdgeS001G002082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G002082F03LogY ^ 2) 5 0 q11EdgeS001G002082F03LogH6 q11EdgeS001G002082F03LogH5 q11EdgeS001G002082F03LogH6_exact hBridge32
theorem q11EdgeS001G002082F03LogH4_exact : hsum (q11EdgeS001G002082F03LogY ^ 2) 4 2 = q11EdgeS001G002082F03LogH4 := by
  have hBridge1 : q11EdgeS001G002082F03LogY = N3.frac (98236339399) (2297259594951) := rfl
  have hInt2 : (2297259594951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2297259594951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5277401646594432584692401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (98236339399 : Int) * (98236339399 : Int) * (5277401646594432584692401 : Int) = (9650378378515519681201 : Int) * 2297259594951 * 2297259594951 := rfl
  have hBridge6 : (q11EdgeS001G002082F03LogY * q11EdgeS001G002082F03LogY) = N3.frac (9650378378515519681201) (5277401646594432584692401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082F03LogY ^ 2) = (q11EdgeS001G002082F03LogY * q11EdgeS001G002082F03LogY) := pow_two q11EdgeS001G002082F03LogY
  have hBridge8 : (q11EdgeS001G002082F03LogY ^ 2) = N3.frac (9650378378515519681201) (5277401646594432584692401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082F03LogH4 = N3.frac (195751755952678108110260) (1759133882198144194897467) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G002082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5277401646594432584692401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5277401646594432584692401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9650378378515519681201 : Int) * (1 : Int) * (5277401646594432584692401 : Int) = (877307125319592698291 : Int) * 5277401646594432584692401 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G002082F03LogY ^ 2) * q11EdgeS001G002082F03LogH5) = N3.frac (877307125319592698291) (5277401646594432584692401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5277401646594432584692401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1759133882198144194897467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5277401646594432584692401 + (877307125319592698291 : Int) * 9) * (1759133882198144194897467 : Int) = (195751755952678108110260 : Int) * 9 * 5277401646594432584692401 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G002082F03LogY ^ 2) * q11EdgeS001G002082F03LogH5)) = N3.frac (195751755952678108110260) (1759133882198144194897467) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1759133882198144194897467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1759133882198144194897467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (195751755952678108110260 : Int) * 1759133882198144194897467 = (195751755952678108110260 : Int) * 1759133882198144194897467 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G002082F03LogY ^ 2) * q11EdgeS001G002082F03LogH5)) = q11EdgeS001G002082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G002082F03LogY ^ 2) 4 1 q11EdgeS001G002082F03LogH5 q11EdgeS001G002082F03LogH4 q11EdgeS001G002082F03LogH5_exact hBridge32
theorem q11EdgeS001G002082F03LogH3_exact : hsum (q11EdgeS001G002082F03LogY ^ 2) 3 3 = q11EdgeS001G002082F03LogH3 := by
  have hBridge1 : q11EdgeS001G002082F03LogY = N3.frac (98236339399) (2297259594951) := rfl
  have hInt2 : (2297259594951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2297259594951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5277401646594432584692401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (98236339399 : Int) * (98236339399 : Int) * (5277401646594432584692401 : Int) = (9650378378515519681201 : Int) * 2297259594951 * 2297259594951 := rfl
  have hBridge6 : (q11EdgeS001G002082F03LogY * q11EdgeS001G002082F03LogY) = N3.frac (9650378378515519681201) (5277401646594432584692401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082F03LogY ^ 2) = (q11EdgeS001G002082F03LogY * q11EdgeS001G002082F03LogY) := pow_two q11EdgeS001G002082F03LogY
  have hBridge8 : (q11EdgeS001G002082F03LogY ^ 2) = N3.frac (9650378378515519681201) (5277401646594432584692401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082F03LogH3 = N3.frac (9296879596084957973131928880790114333890229604087) (64985592325447799408985803619832421137891503337869) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G002082F03LogH4 = N3.frac (195751755952678108110260) (1759133882198144194897467) := rfl
  have hInt19 : (5277401646594432584692401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1759133882198144194897467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9283656046492542772712257659976060162555929048267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9650378378515519681201 : Int) * (195751755952678108110260 : Int) * (9283656046492542772712257659976060162555929048267 : Int) = (1889078513202171488524460116293453047757222260 : Int) * 5277401646594432584692401 * 1759133882198144194897467 := rfl
  have hBridge23 : ((q11EdgeS001G002082F03LogY ^ 2) * q11EdgeS001G002082F03LogH4) = N3.frac (1889078513202171488524460116293453047757222260) (9283656046492542772712257659976060162555929048267) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9283656046492542772712257659976060162555929048267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (64985592325447799408985803619832421137891503337869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9283656046492542772712257659976060162555929048267 + (1889078513202171488524460116293453047757222260 : Int) * 7) * (64985592325447799408985803619832421137891503337869 : Int) = (9296879596084957973131928880790114333890229604087 : Int) * 7 * 9283656046492542772712257659976060162555929048267 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G002082F03LogY ^ 2) * q11EdgeS001G002082F03LogH4)) = N3.frac (9296879596084957973131928880790114333890229604087) (64985592325447799408985803619832421137891503337869) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (64985592325447799408985803619832421137891503337869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (64985592325447799408985803619832421137891503337869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9296879596084957973131928880790114333890229604087 : Int) * 64985592325447799408985803619832421137891503337869 = (9296879596084957973131928880790114333890229604087 : Int) * 64985592325447799408985803619832421137891503337869 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G002082F03LogY ^ 2) * q11EdgeS001G002082F03LogH4)) = q11EdgeS001G002082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G002082F03LogY ^ 2) 3 2 q11EdgeS001G002082F03LogH4 q11EdgeS001G002082F03LogH3 q11EdgeS001G002082F03LogH4_exact hBridge32
theorem q11EdgeS001G002082F03LogH2_exact : hsum (q11EdgeS001G002082F03LogY ^ 2) 2 4 = q11EdgeS001G002082F03LogH2 := by
  have hBridge1 : q11EdgeS001G002082F03LogY = N3.frac (98236339399) (2297259594951) := rfl
  have hInt2 : (2297259594951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2297259594951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5277401646594432584692401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (98236339399 : Int) * (98236339399 : Int) * (5277401646594432584692401 : Int) = (9650378378515519681201 : Int) * 2297259594951 * 2297259594951 := rfl
  have hBridge6 : (q11EdgeS001G002082F03LogY * q11EdgeS001G002082F03LogY) = N3.frac (9650378378515519681201) (5277401646594432584692401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082F03LogY ^ 2) = (q11EdgeS001G002082F03LogY * q11EdgeS001G002082F03LogY) := pow_two q11EdgeS001G002082F03LogY
  have hBridge8 : (q11EdgeS001G002082F03LogY ^ 2) = N3.frac (9650378378515519681201) (5277401646594432584692401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082F03LogH2 = N3.frac (343403663972441339783244545038439018951028838185188690185777877639573175904) (1714775359716163689509210503427329316904542659204165048007226547630699167345) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G002082F03LogH3 = N3.frac (9296879596084957973131928880790114333890229604087) (64985592325447799408985803619832421137891503337869) := rfl
  have hInt19 : (5277401646594432584692401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (64985592325447799408985803619832421137891503337869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (342955071943232737901842100685465863380908531840833009601445309526139833469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9650378378515519681201 : Int) * (9296879596084957973131928880790114333890229604087 : Int) * (342955071943232737901842100685465863380908531840833009601445309526139833469 : Int) = (89718405841720376280488870594631114024061268871136116866513622686668487 : Int) * 5277401646594432584692401 * 64985592325447799408985803619832421137891503337869 := rfl
  have hBridge23 : ((q11EdgeS001G002082F03LogY ^ 2) * q11EdgeS001G002082F03LogH3) = N3.frac (89718405841720376280488870594631114024061268871136116866513622686668487) (342955071943232737901842100685465863380908531840833009601445309526139833469) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (342955071943232737901842100685465863380908531840833009601445309526139833469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1714775359716163689509210503427329316904542659204165048007226547630699167345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 342955071943232737901842100685465863380908531840833009601445309526139833469 + (89718405841720376280488870594631114024061268871136116866513622686668487 : Int) * 5) * (1714775359716163689509210503427329316904542659204165048007226547630699167345 : Int) = (343403663972441339783244545038439018951028838185188690185777877639573175904 : Int) * 5 * 342955071943232737901842100685465863380908531840833009601445309526139833469 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G002082F03LogY ^ 2) * q11EdgeS001G002082F03LogH3)) = N3.frac (343403663972441339783244545038439018951028838185188690185777877639573175904) (1714775359716163689509210503427329316904542659204165048007226547630699167345) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1714775359716163689509210503427329316904542659204165048007226547630699167345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1714775359716163689509210503427329316904542659204165048007226547630699167345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (343403663972441339783244545038439018951028838185188690185777877639573175904 : Int) * 1714775359716163689509210503427329316904542659204165048007226547630699167345 = (343403663972441339783244545038439018951028838185188690185777877639573175904 : Int) * 1714775359716163689509210503427329316904542659204165048007226547630699167345 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G002082F03LogY ^ 2) * q11EdgeS001G002082F03LogH3)) = q11EdgeS001G002082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G002082F03LogY ^ 2) 2 3 q11EdgeS001G002082F03LogH3 q11EdgeS001G002082F03LogH2 q11EdgeS001G002082F03LogH3_exact hBridge32
theorem q11EdgeS001G002082F03LogH1_exact : hsum (q11EdgeS001G002082F03LogY ^ 2) 1 5 = q11EdgeS001G002082F03LogH1 := by
  have hBridge1 : q11EdgeS001G002082F03LogY = N3.frac (98236339399) (2297259594951) := rfl
  have hInt2 : (2297259594951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2297259594951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5277401646594432584692401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (98236339399 : Int) * (98236339399 : Int) * (5277401646594432584692401 : Int) = (9650378378515519681201 : Int) * 2297259594951 * 2297259594951 := rfl
  have hBridge6 : (q11EdgeS001G002082F03LogY * q11EdgeS001G002082F03LogY) = N3.frac (9650378378515519681201) (5277401646594432584692401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082F03LogY ^ 2) = (q11EdgeS001G002082F03LogY * q11EdgeS001G002082F03LogY) := pow_two q11EdgeS001G002082F03LogY
  have hBridge8 : (q11EdgeS001G002082F03LogY ^ 2) = N3.frac (9650378378515519681201) (5277401646594432584692401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082F03LogH1 = N3.frac (3019833410929116889195445671090407305483057558780679150950375109917845601844204270836262575724595819) (9049558306905642697064261305312641524548204138411386095011991857186191996664099702447580503648845345) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G002082F03LogH2 = N3.frac (343403663972441339783244545038439018951028838185188690185777877639573175904) (1714775359716163689509210503427329316904542659204165048007226547630699167345) := rfl
  have hInt19 : (5277401646594432584692401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1714775359716163689509210503427329316904542659204165048007226547630699167345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9049558306905642697064261305312641524548204138411386095011991857186191996664099702447580503648845345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9650378378515519681201 : Int) * (343403663972441339783244545038439018951028838185188690185777877639573175904 : Int) * (9049558306905642697064261305312641524548204138411386095011991857186191996664099702447580503648845345 : Int) = (3313975293902656840691902652860130633656179310217119279711157522448269622837703353735741174980704 : Int) * 5277401646594432584692401 * 1714775359716163689509210503427329316904542659204165048007226547630699167345 := rfl
  have hBridge23 : ((q11EdgeS001G002082F03LogY ^ 2) * q11EdgeS001G002082F03LogH2) = N3.frac (3313975293902656840691902652860130633656179310217119279711157522448269622837703353735741174980704) (9049558306905642697064261305312641524548204138411386095011991857186191996664099702447580503648845345) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9049558306905642697064261305312641524548204138411386095011991857186191996664099702447580503648845345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9049558306905642697064261305312641524548204138411386095011991857186191996664099702447580503648845345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9049558306905642697064261305312641524548204138411386095011991857186191996664099702447580503648845345 + (3313975293902656840691902652860130633656179310217119279711157522448269622837703353735741174980704 : Int) * 3) * (9049558306905642697064261305312641524548204138411386095011991857186191996664099702447580503648845345 : Int) = (3019833410929116889195445671090407305483057558780679150950375109917845601844204270836262575724595819 : Int) * 3 * 9049558306905642697064261305312641524548204138411386095011991857186191996664099702447580503648845345 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G002082F03LogY ^ 2) * q11EdgeS001G002082F03LogH2)) = N3.frac (3019833410929116889195445671090407305483057558780679150950375109917845601844204270836262575724595819) (9049558306905642697064261305312641524548204138411386095011991857186191996664099702447580503648845345) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9049558306905642697064261305312641524548204138411386095011991857186191996664099702447580503648845345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9049558306905642697064261305312641524548204138411386095011991857186191996664099702447580503648845345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3019833410929116889195445671090407305483057558780679150950375109917845601844204270836262575724595819 : Int) * 9049558306905642697064261305312641524548204138411386095011991857186191996664099702447580503648845345 = (3019833410929116889195445671090407305483057558780679150950375109917845601844204270836262575724595819 : Int) * 9049558306905642697064261305312641524548204138411386095011991857186191996664099702447580503648845345 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G002082F03LogY ^ 2) * q11EdgeS001G002082F03LogH2)) = q11EdgeS001G002082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G002082F03LogY ^ 2) 1 4 q11EdgeS001G002082F03LogH2 q11EdgeS001G002082F03LogH1 q11EdgeS001G002082F03LogH2_exact hBridge32
theorem q11EdgeS001G002082F03LogH0_exact : hsum (q11EdgeS001G002082F03LogY ^ 2) 0 6 = q11EdgeS001G002082F03LogH0 := by
  have hBridge1 : q11EdgeS001G002082F03LogY = N3.frac (98236339399) (2297259594951) := rfl
  have hInt2 : (2297259594951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2297259594951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5277401646594432584692401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (98236339399 : Int) * (98236339399 : Int) * (5277401646594432584692401 : Int) = (9650378378515519681201 : Int) * 2297259594951 * 2297259594951 := rfl
  have hBridge6 : (q11EdgeS001G002082F03LogY * q11EdgeS001G002082F03LogY) = N3.frac (9650378378515519681201) (5277401646594432584692401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082F03LogY ^ 2) = (q11EdgeS001G002082F03LogY * q11EdgeS001G002082F03LogY) := pow_two q11EdgeS001G002082F03LogY
  have hBridge8 : (q11EdgeS001G002082F03LogY ^ 2) = N3.frac (9650378378515519681201) (5277401646594432584692401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082F03LogH0 = N3.frac (47787296444871713392948730091775745964454628529545685923126369449118753301178907449327565258018165391028024297691871103221964) (47758153909816164270873321434287454897116839947758927525751873201972836545893691530409708269515691131108849625351685645723345) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G002082F03LogH1 = N3.frac (3019833410929116889195445671090407305483057558780679150950375109917845601844204270836262575724595819) (9049558306905642697064261305312641524548204138411386095011991857186191996664099702447580503648845345) := rfl
  have hInt19 : (5277401646594432584692401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9049558306905642697064261305312641524548204138411386095011991857186191996664099702447580503648845345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (47758153909816164270873321434287454897116839947758927525751873201972836545893691530409708269515691131108849625351685645723345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9650378378515519681201 : Int) * (3019833410929116889195445671090407305483057558780679150950375109917845601844204270836262575724595819 : Int) * (47758153909816164270873321434287454897116839947758927525751873201972836545893691530409708269515691131108849625351685645723345 : Int) = (29142535055549122075408657488291067337788581786758397374496247145916755285215918917856988502474259919174672340185457498619 : Int) * 5277401646594432584692401 * 9049558306905642697064261305312641524548204138411386095011991857186191996664099702447580503648845345 := rfl
  have hBridge23 : ((q11EdgeS001G002082F03LogY ^ 2) * q11EdgeS001G002082F03LogH1) = N3.frac (29142535055549122075408657488291067337788581786758397374496247145916755285215918917856988502474259919174672340185457498619) (47758153909816164270873321434287454897116839947758927525751873201972836545893691530409708269515691131108849625351685645723345) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (47758153909816164270873321434287454897116839947758927525751873201972836545893691530409708269515691131108849625351685645723345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (47758153909816164270873321434287454897116839947758927525751873201972836545893691530409708269515691131108849625351685645723345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 47758153909816164270873321434287454897116839947758927525751873201972836545893691530409708269515691131108849625351685645723345 + (29142535055549122075408657488291067337788581786758397374496247145916755285215918917856988502474259919174672340185457498619 : Int) * 1) * (47758153909816164270873321434287454897116839947758927525751873201972836545893691530409708269515691131108849625351685645723345 : Int) = (47787296444871713392948730091775745964454628529545685923126369449118753301178907449327565258018165391028024297691871103221964 : Int) * 1 * 47758153909816164270873321434287454897116839947758927525751873201972836545893691530409708269515691131108849625351685645723345 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G002082F03LogY ^ 2) * q11EdgeS001G002082F03LogH1)) = N3.frac (47787296444871713392948730091775745964454628529545685923126369449118753301178907449327565258018165391028024297691871103221964) (47758153909816164270873321434287454897116839947758927525751873201972836545893691530409708269515691131108849625351685645723345) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (47758153909816164270873321434287454897116839947758927525751873201972836545893691530409708269515691131108849625351685645723345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (47758153909816164270873321434287454897116839947758927525751873201972836545893691530409708269515691131108849625351685645723345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (47787296444871713392948730091775745964454628529545685923126369449118753301178907449327565258018165391028024297691871103221964 : Int) * 47758153909816164270873321434287454897116839947758927525751873201972836545893691530409708269515691131108849625351685645723345 = (47787296444871713392948730091775745964454628529545685923126369449118753301178907449327565258018165391028024297691871103221964 : Int) * 47758153909816164270873321434287454897116839947758927525751873201972836545893691530409708269515691131108849625351685645723345 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G002082F03LogY ^ 2) * q11EdgeS001G002082F03LogH1)) = q11EdgeS001G002082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G002082F03LogY ^ 2) 0 5 q11EdgeS001G002082F03LogH1 q11EdgeS001G002082F03LogH0 q11EdgeS001G002082F03LogH1_exact hBridge32
theorem q11EdgeS001G002082F03LogP0_exact : (q11EdgeS001G002082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G002082F03LogP0 := by
  have hBridge1 : q11EdgeS001G002082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G002082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G002082F03LogP1_exact : (q11EdgeS001G002082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G002082F03LogP1 := by
  have hBridge1 : q11EdgeS001G002082F03LogP1 = N3.frac (9650378378515519681201) (5277401646594432584692401) := rfl
  have hBridge2 : q11EdgeS001G002082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G002082F03LogY = N3.frac (98236339399) (2297259594951) := rfl
  have hInt4 : (2297259594951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2297259594951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5277401646594432584692401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (98236339399 : Int) * (98236339399 : Int) * (5277401646594432584692401 : Int) = (9650378378515519681201 : Int) * 2297259594951 * 2297259594951 := rfl
  have hBridge8 : (q11EdgeS001G002082F03LogY * q11EdgeS001G002082F03LogY) = N3.frac (9650378378515519681201) (5277401646594432584692401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082F03LogY ^ 2) = (q11EdgeS001G002082F03LogY * q11EdgeS001G002082F03LogY) := pow_two q11EdgeS001G002082F03LogY
  have hBridge10 : (q11EdgeS001G002082F03LogY ^ 2) = N3.frac (9650378378515519681201) (5277401646594432584692401) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5277401646594432584692401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5277401646594432584692401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (9650378378515519681201 : Int) * (5277401646594432584692401 : Int) = (9650378378515519681201 : Int) * 1 * 5277401646594432584692401 := rfl
  have hBridge15 : (q11EdgeS001G002082F03LogP0 * (q11EdgeS001G002082F03LogY ^ 2)) = N3.frac (9650378378515519681201) (5277401646594432584692401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5277401646594432584692401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5277401646594432584692401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9650378378515519681201 : Int) * 5277401646594432584692401 = (9650378378515519681201 : Int) * 5277401646594432584692401 := rfl
  have hBridge19 : (q11EdgeS001G002082F03LogP0 * (q11EdgeS001G002082F03LogY ^ 2)) = q11EdgeS001G002082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082F03LogY ^ 2) 0 q11EdgeS001G002082F03LogP0 q11EdgeS001G002082F03LogP1 q11EdgeS001G002082F03LogP0_exact hBridge19
theorem q11EdgeS001G002082F03LogP2_exact : (q11EdgeS001G002082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G002082F03LogP2 := by
  have hBridge1 : q11EdgeS001G002082F03LogP2 = N3.frac (93129802848519830854056927485661580672802401) (27850968139477628318136772979928180487667787144801) := rfl
  have hBridge2 : q11EdgeS001G002082F03LogP1 = N3.frac (9650378378515519681201) (5277401646594432584692401) := rfl
  have hBridge3 : q11EdgeS001G002082F03LogY = N3.frac (98236339399) (2297259594951) := rfl
  have hInt4 : (2297259594951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2297259594951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5277401646594432584692401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (98236339399 : Int) * (98236339399 : Int) * (5277401646594432584692401 : Int) = (9650378378515519681201 : Int) * 2297259594951 * 2297259594951 := rfl
  have hBridge8 : (q11EdgeS001G002082F03LogY * q11EdgeS001G002082F03LogY) = N3.frac (9650378378515519681201) (5277401646594432584692401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082F03LogY ^ 2) = (q11EdgeS001G002082F03LogY * q11EdgeS001G002082F03LogY) := pow_two q11EdgeS001G002082F03LogY
  have hBridge10 : (q11EdgeS001G002082F03LogY ^ 2) = N3.frac (9650378378515519681201) (5277401646594432584692401) := hBridge9.trans hBridge8
  have hInt11 : (5277401646594432584692401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5277401646594432584692401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (27850968139477628318136772979928180487667787144801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9650378378515519681201 : Int) * (9650378378515519681201 : Int) * (27850968139477628318136772979928180487667787144801 : Int) = (93129802848519830854056927485661580672802401 : Int) * 5277401646594432584692401 * 5277401646594432584692401 := rfl
  have hBridge15 : (q11EdgeS001G002082F03LogP1 * (q11EdgeS001G002082F03LogY ^ 2)) = N3.frac (93129802848519830854056927485661580672802401) (27850968139477628318136772979928180487667787144801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (27850968139477628318136772979928180487667787144801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (27850968139477628318136772979928180487667787144801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (93129802848519830854056927485661580672802401 : Int) * 27850968139477628318136772979928180487667787144801 = (93129802848519830854056927485661580672802401 : Int) * 27850968139477628318136772979928180487667787144801 := rfl
  have hBridge19 : (q11EdgeS001G002082F03LogP1 * (q11EdgeS001G002082F03LogY ^ 2)) = q11EdgeS001G002082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082F03LogY ^ 2) 1 q11EdgeS001G002082F03LogP1 q11EdgeS001G002082F03LogP2 q11EdgeS001G002082F03LogP1_exact hBridge19
theorem q11EdgeS001G002082F03LogP3_exact : (q11EdgeS001G002082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G002082F03LogP3 := by
  have hBridge1 : q11EdgeS001G002082F03LogP3 = N3.frac (898737835804768831252989171485352293965028815843902414854787363601) (146980745118528316243646614579485370020389370788928432686333704082631357201) := rfl
  have hBridge2 : q11EdgeS001G002082F03LogP2 = N3.frac (93129802848519830854056927485661580672802401) (27850968139477628318136772979928180487667787144801) := rfl
  have hBridge3 : q11EdgeS001G002082F03LogY = N3.frac (98236339399) (2297259594951) := rfl
  have hInt4 : (2297259594951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2297259594951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5277401646594432584692401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (98236339399 : Int) * (98236339399 : Int) * (5277401646594432584692401 : Int) = (9650378378515519681201 : Int) * 2297259594951 * 2297259594951 := rfl
  have hBridge8 : (q11EdgeS001G002082F03LogY * q11EdgeS001G002082F03LogY) = N3.frac (9650378378515519681201) (5277401646594432584692401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082F03LogY ^ 2) = (q11EdgeS001G002082F03LogY * q11EdgeS001G002082F03LogY) := pow_two q11EdgeS001G002082F03LogY
  have hBridge10 : (q11EdgeS001G002082F03LogY ^ 2) = N3.frac (9650378378515519681201) (5277401646594432584692401) := hBridge9.trans hBridge8
  have hInt11 : (27850968139477628318136772979928180487667787144801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5277401646594432584692401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (146980745118528316243646614579485370020389370788928432686333704082631357201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (93129802848519830854056927485661580672802401 : Int) * (9650378378515519681201 : Int) * (146980745118528316243646614579485370020389370788928432686333704082631357201 : Int) = (898737835804768831252989171485352293965028815843902414854787363601 : Int) * 27850968139477628318136772979928180487667787144801 * 5277401646594432584692401 := rfl
  have hBridge15 : (q11EdgeS001G002082F03LogP2 * (q11EdgeS001G002082F03LogY ^ 2)) = N3.frac (898737835804768831252989171485352293965028815843902414854787363601) (146980745118528316243646614579485370020389370788928432686333704082631357201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (146980745118528316243646614579485370020389370788928432686333704082631357201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (146980745118528316243646614579485370020389370788928432686333704082631357201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (898737835804768831252989171485352293965028815843902414854787363601 : Int) * 146980745118528316243646614579485370020389370788928432686333704082631357201 = (898737835804768831252989171485352293965028815843902414854787363601 : Int) * 146980745118528316243646614579485370020389370788928432686333704082631357201 := rfl
  have hBridge19 : (q11EdgeS001G002082F03LogP2 * (q11EdgeS001G002082F03LogY ^ 2)) = q11EdgeS001G002082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082F03LogY ^ 2) 2 q11EdgeS001G002082F03LogP2 q11EdgeS001G002082F03LogP3 q11EdgeS001G002082F03LogP2_exact hBridge19
theorem q11EdgeS001G002082F03LogP4_exact : (q11EdgeS001G002082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G002082F03LogP4 := by
  have hBridge1 : q11EdgeS001G002082F03LogP4 = N3.frac (8673160178604172401009528459533420264455247906792965378843253094168408647570230791364801) (775676426306197945462650969026797844961274640435261665286742159187387885428351403066935471741329601) := rfl
  have hBridge2 : q11EdgeS001G002082F03LogP3 = N3.frac (898737835804768831252989171485352293965028815843902414854787363601) (146980745118528316243646614579485370020389370788928432686333704082631357201) := rfl
  have hBridge3 : q11EdgeS001G002082F03LogY = N3.frac (98236339399) (2297259594951) := rfl
  have hInt4 : (2297259594951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2297259594951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5277401646594432584692401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (98236339399 : Int) * (98236339399 : Int) * (5277401646594432584692401 : Int) = (9650378378515519681201 : Int) * 2297259594951 * 2297259594951 := rfl
  have hBridge8 : (q11EdgeS001G002082F03LogY * q11EdgeS001G002082F03LogY) = N3.frac (9650378378515519681201) (5277401646594432584692401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082F03LogY ^ 2) = (q11EdgeS001G002082F03LogY * q11EdgeS001G002082F03LogY) := pow_two q11EdgeS001G002082F03LogY
  have hBridge10 : (q11EdgeS001G002082F03LogY ^ 2) = N3.frac (9650378378515519681201) (5277401646594432584692401) := hBridge9.trans hBridge8
  have hInt11 : (146980745118528316243646614579485370020389370788928432686333704082631357201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5277401646594432584692401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (775676426306197945462650969026797844961274640435261665286742159187387885428351403066935471741329601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (898737835804768831252989171485352293965028815843902414854787363601 : Int) * (9650378378515519681201 : Int) * (775676426306197945462650969026797844961274640435261665286742159187387885428351403066935471741329601 : Int) = (8673160178604172401009528459533420264455247906792965378843253094168408647570230791364801 : Int) * 146980745118528316243646614579485370020389370788928432686333704082631357201 * 5277401646594432584692401 := rfl
  have hBridge15 : (q11EdgeS001G002082F03LogP3 * (q11EdgeS001G002082F03LogY ^ 2)) = N3.frac (8673160178604172401009528459533420264455247906792965378843253094168408647570230791364801) (775676426306197945462650969026797844961274640435261665286742159187387885428351403066935471741329601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (775676426306197945462650969026797844961274640435261665286742159187387885428351403066935471741329601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (775676426306197945462650969026797844961274640435261665286742159187387885428351403066935471741329601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8673160178604172401009528459533420264455247906792965378843253094168408647570230791364801 : Int) * 775676426306197945462650969026797844961274640435261665286742159187387885428351403066935471741329601 = (8673160178604172401009528459533420264455247906792965378843253094168408647570230791364801 : Int) * 775676426306197945462650969026797844961274640435261665286742159187387885428351403066935471741329601 := rfl
  have hBridge19 : (q11EdgeS001G002082F03LogP3 * (q11EdgeS001G002082F03LogY ^ 2)) = q11EdgeS001G002082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082F03LogY ^ 2) 3 q11EdgeS001G002082F03LogP3 q11EdgeS001G002082F03LogP4 q11EdgeS001G002082F03LogP3_exact hBridge19
theorem q11EdgeS001G002082F03LogP5_exact : (q11EdgeS001G002082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G002082F03LogP5 := by
  have hBridge1 : q11EdgeS001G002082F03LogP5 = N3.frac (83699277461003508329565929995193841730507971792281714927332840385555112728435432323657601621495154155212806001) (4093556049412814080360570408653210419752871995522193787921589131597671703933744988320832137387059239809329967887287341062001) := rfl
  have hBridge2 : q11EdgeS001G002082F03LogP4 = N3.frac (8673160178604172401009528459533420264455247906792965378843253094168408647570230791364801) (775676426306197945462650969026797844961274640435261665286742159187387885428351403066935471741329601) := rfl
  have hBridge3 : q11EdgeS001G002082F03LogY = N3.frac (98236339399) (2297259594951) := rfl
  have hInt4 : (2297259594951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2297259594951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5277401646594432584692401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (98236339399 : Int) * (98236339399 : Int) * (5277401646594432584692401 : Int) = (9650378378515519681201 : Int) * 2297259594951 * 2297259594951 := rfl
  have hBridge8 : (q11EdgeS001G002082F03LogY * q11EdgeS001G002082F03LogY) = N3.frac (9650378378515519681201) (5277401646594432584692401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082F03LogY ^ 2) = (q11EdgeS001G002082F03LogY * q11EdgeS001G002082F03LogY) := pow_two q11EdgeS001G002082F03LogY
  have hBridge10 : (q11EdgeS001G002082F03LogY ^ 2) = N3.frac (9650378378515519681201) (5277401646594432584692401) := hBridge9.trans hBridge8
  have hInt11 : (775676426306197945462650969026797844961274640435261665286742159187387885428351403066935471741329601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5277401646594432584692401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4093556049412814080360570408653210419752871995522193787921589131597671703933744988320832137387059239809329967887287341062001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8673160178604172401009528459533420264455247906792965378843253094168408647570230791364801 : Int) * (9650378378515519681201 : Int) * (4093556049412814080360570408653210419752871995522193787921589131597671703933744988320832137387059239809329967887287341062001 : Int) = (83699277461003508329565929995193841730507971792281714927332840385555112728435432323657601621495154155212806001 : Int) * 775676426306197945462650969026797844961274640435261665286742159187387885428351403066935471741329601 * 5277401646594432584692401 := rfl
  have hBridge15 : (q11EdgeS001G002082F03LogP4 * (q11EdgeS001G002082F03LogY ^ 2)) = N3.frac (83699277461003508329565929995193841730507971792281714927332840385555112728435432323657601621495154155212806001) (4093556049412814080360570408653210419752871995522193787921589131597671703933744988320832137387059239809329967887287341062001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4093556049412814080360570408653210419752871995522193787921589131597671703933744988320832137387059239809329967887287341062001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4093556049412814080360570408653210419752871995522193787921589131597671703933744988320832137387059239809329967887287341062001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (83699277461003508329565929995193841730507971792281714927332840385555112728435432323657601621495154155212806001 : Int) * 4093556049412814080360570408653210419752871995522193787921589131597671703933744988320832137387059239809329967887287341062001 = (83699277461003508329565929995193841730507971792281714927332840385555112728435432323657601621495154155212806001 : Int) * 4093556049412814080360570408653210419752871995522193787921589131597671703933744988320832137387059239809329967887287341062001 := rfl
  have hBridge19 : (q11EdgeS001G002082F03LogP4 * (q11EdgeS001G002082F03LogY ^ 2)) = q11EdgeS001G002082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082F03LogY ^ 2) 4 q11EdgeS001G002082F03LogP4 q11EdgeS001G002082F03LogP5 q11EdgeS001G002082F03LogP4_exact hBridge19
theorem q11EdgeS001G002082F03LogP6_exact : (q11EdgeS001G002082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G002082F03LogP6 := by
  have hBridge1 : q11EdgeS001G002082F03LogP6 = N3.frac (807729697507039619799236522274680670428681646691979288793638854337806432158625071504486267922419153129435961559820702599948179687201) (21603339435597785464222523606795144714173560723627446015475171807303803977940186751968988781616195603384831823525370241018664579446746200879254554401) := rfl
  have hBridge2 : q11EdgeS001G002082F03LogP5 = N3.frac (83699277461003508329565929995193841730507971792281714927332840385555112728435432323657601621495154155212806001) (4093556049412814080360570408653210419752871995522193787921589131597671703933744988320832137387059239809329967887287341062001) := rfl
  have hBridge3 : q11EdgeS001G002082F03LogY = N3.frac (98236339399) (2297259594951) := rfl
  have hInt4 : (2297259594951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2297259594951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5277401646594432584692401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (98236339399 : Int) * (98236339399 : Int) * (5277401646594432584692401 : Int) = (9650378378515519681201 : Int) * 2297259594951 * 2297259594951 := rfl
  have hBridge8 : (q11EdgeS001G002082F03LogY * q11EdgeS001G002082F03LogY) = N3.frac (9650378378515519681201) (5277401646594432584692401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082F03LogY ^ 2) = (q11EdgeS001G002082F03LogY * q11EdgeS001G002082F03LogY) := pow_two q11EdgeS001G002082F03LogY
  have hBridge10 : (q11EdgeS001G002082F03LogY ^ 2) = N3.frac (9650378378515519681201) (5277401646594432584692401) := hBridge9.trans hBridge8
  have hInt11 : (4093556049412814080360570408653210419752871995522193787921589131597671703933744988320832137387059239809329967887287341062001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5277401646594432584692401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21603339435597785464222523606795144714173560723627446015475171807303803977940186751968988781616195603384831823525370241018664579446746200879254554401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (83699277461003508329565929995193841730507971792281714927332840385555112728435432323657601621495154155212806001 : Int) * (9650378378515519681201 : Int) * (21603339435597785464222523606795144714173560723627446015475171807303803977940186751968988781616195603384831823525370241018664579446746200879254554401 : Int) = (807729697507039619799236522274680670428681646691979288793638854337806432158625071504486267922419153129435961559820702599948179687201 : Int) * 4093556049412814080360570408653210419752871995522193787921589131597671703933744988320832137387059239809329967887287341062001 * 5277401646594432584692401 := rfl
  have hBridge15 : (q11EdgeS001G002082F03LogP5 * (q11EdgeS001G002082F03LogY ^ 2)) = N3.frac (807729697507039619799236522274680670428681646691979288793638854337806432158625071504486267922419153129435961559820702599948179687201) (21603339435597785464222523606795144714173560723627446015475171807303803977940186751968988781616195603384831823525370241018664579446746200879254554401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21603339435597785464222523606795144714173560723627446015475171807303803977940186751968988781616195603384831823525370241018664579446746200879254554401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21603339435597785464222523606795144714173560723627446015475171807303803977940186751968988781616195603384831823525370241018664579446746200879254554401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (807729697507039619799236522274680670428681646691979288793638854337806432158625071504486267922419153129435961559820702599948179687201 : Int) * 21603339435597785464222523606795144714173560723627446015475171807303803977940186751968988781616195603384831823525370241018664579446746200879254554401 = (807729697507039619799236522274680670428681646691979288793638854337806432158625071504486267922419153129435961559820702599948179687201 : Int) * 21603339435597785464222523606795144714173560723627446015475171807303803977940186751968988781616195603384831823525370241018664579446746200879254554401 := rfl
  have hBridge19 : (q11EdgeS001G002082F03LogP5 * (q11EdgeS001G002082F03LogY ^ 2)) = q11EdgeS001G002082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082F03LogY ^ 2) 5 q11EdgeS001G002082F03LogP5 q11EdgeS001G002082F03LogP6 q11EdgeS001G002082F03LogP5_exact hBridge19
def q11EdgeS001G002082F03LogPositive : QI := ⟨((488088727865 : Rat) / 137438953472), ((1952354911461 : Rat) / 549755813888)⟩
theorem q11EdgeS001G002082F03LogPositive_exact : logPos q11EdgeS001G002082F03LogArgument q11EdgeS001G002082F03LogK = q11EdgeS001G002082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G002082F03LogArgument q11EdgeS001G002082F03LogK q11EdgeS001G002082F03LogDown q11EdgeS001G002082F03LogUp q11EdgeS001G002082F03LogY q11EdgeS001G002082F03LogH0 q11EdgeS001G002082F03LogP6 q11EdgeS001G002082F03LogPositive
    q11EdgeS001G002082F03LogDown_exact q11EdgeS001G002082F03LogUp_exact q11EdgeS001G002082F03LogY_exact q11EdgeS001G002082F03LogH0_exact q11EdgeS001G002082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G002082F03LogDown = N3.frac (1197747967175) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G002082F03LogUp = N3.frac (149718495897) (137438953472) := rfl
  have hBridge6 : q11EdgeS001G002082F03LogY = N3.frac (98236339399) (2297259594951) := rfl
  have hBridge7 : q11EdgeS001G002082F03LogH0 = N3.frac (47787296444871713392948730091775745964454628529545685923126369449118753301178907449327565258018165391028024297691871103221964) (47758153909816164270873321434287454897116839947758927525751873201972836545893691530409708269515691131108849625351685645723345) := rfl
  have hBridge8 : q11EdgeS001G002082F03LogP6 = N3.frac (807729697507039619799236522274680670428681646691979288793638854337806432158625071504486267922419153129435961559820702599948179687201) (21603339435597785464222523606795144714173560723627446015475171807303803977940186751968988781616195603384831823525370241018664579446746200879254554401) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1197747967175 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1197747967174 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G002082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2297259594951 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2297259594950 rfl
  have hInt15 : (0 : Int) * 2297259594951 ≤ (98236339399 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 98236339399 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G002082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2297259594951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (47758153909816164270873321434287454897116839947758927525751873201972836545893691530409708269515691131108849625351685645723345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (109712877306471798515778924645163225000251313116109769848002912853693629897524271727455145718305691748789938925826981467419492420104831095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (98236339399 : Int) * (47787296444871713392948730091775745964454628529545685923126369449118753301178907449327565258018165391028024297691871103221964 : Int) * (109712877306471798515778924645163225000251313116109769848002912853693629897524271727455145718305691748789938925826981467419492420104831095 : Int) = (4694449072519043729884365302701726599160569478164918301620498652370294510750362819012152095012993501460344544428477262019473417935359636 : Int) * 2297259594951 * 47758153909816164270873321434287454897116839947758927525751873201972836545893691530409708269515691131108849625351685645723345 := rfl
  have hBridge21 : (q11EdgeS001G002082F03LogY * q11EdgeS001G002082F03LogH0) = N3.frac (4694449072519043729884365302701726599160569478164918301620498652370294510750362819012152095012993501460344544428477262019473417935359636) (109712877306471798515778924645163225000251313116109769848002912853693629897524271727455145718305691748789938925826981467419492420104831095) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (109712877306471798515778924645163225000251313116109769848002912853693629897524271727455145718305691748789938925826981467419492420104831095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (109712877306471798515778924645163225000251313116109769848002912853693629897524271727455145718305691748789938925826981467419492420104831095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (4694449072519043729884365302701726599160569478164918301620498652370294510750362819012152095012993501460344544428477262019473417935359636 : Int) * (109712877306471798515778924645163225000251313116109769848002912853693629897524271727455145718305691748789938925826981467419492420104831095 : Int) = (9388898145038087459768730605403453198321138956329836603240997304740589021500725638024304190025987002920689088856954524038946835870719272 : Int) * 1 * 109712877306471798515778924645163225000251313116109769848002912853693629897524271727455145718305691748789938925826981467419492420104831095 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G002082F03LogY * q11EdgeS001G002082F03LogH0)) = N3.frac (9388898145038087459768730605403453198321138956329836603240997304740589021500725638024304190025987002920689088856954524038946835870719272) (109712877306471798515778924645163225000251313116109769848002912853693629897524271727455145718305691748789938925826981467419492420104831095) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2297259594951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (21603339435597785464222523606795144714173560723627446015475171807303803977940186751968988781616195603384831823525370241018664579446746200879254554401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (49628478801410333586092430083077249737315782776673789088937112063843871349764375957133575470168684506973425799489146752754846637410762937106774397702063254429351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (98236339399 : Int) * (807729697507039619799236522274680670428681646691979288793638854337806432158625071504486267922419153129435961559820702599948179687201 : Int) * (49628478801410333586092430083077249737315782776673789088937112063843871349764375957133575470168684506973425799489146752754846637410762937106774397702063254429351 : Int) = (79348408706953148282337719243251953844576833068555483025010543766962276066699960729505356566761614527961424097226463982195151099564115092332199 : Int) * 2297259594951 * 21603339435597785464222523606795144714173560723627446015475171807303803977940186751968988781616195603384831823525370241018664579446746200879254554401 := rfl
  have hBridge31 : (q11EdgeS001G002082F03LogY * q11EdgeS001G002082F03LogP6) = N3.frac (79348408706953148282337719243251953844576833068555483025010543766962276066699960729505356566761614527961424097226463982195151099564115092332199) (49628478801410333586092430083077249737315782776673789088937112063843871349764375957133575470168684506973425799489146752754846637410762937106774397702063254429351) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2297259594951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2297259594951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5277401646594432584692401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (98236339399 : Int) * (98236339399 : Int) * (5277401646594432584692401 : Int) = (9650378378515519681201 : Int) * 2297259594951 * 2297259594951 := rfl
  have hBridge36 : (q11EdgeS001G002082F03LogY * q11EdgeS001G002082F03LogY) = N3.frac (9650378378515519681201) (5277401646594432584692401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G002082F03LogY ^ 2) = (q11EdgeS001G002082F03LogY * q11EdgeS001G002082F03LogY) := pow_two q11EdgeS001G002082F03LogY
  have hBridge38 : (q11EdgeS001G002082F03LogY ^ 2) = N3.frac (9650378378515519681201) (5277401646594432584692401) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5277401646594432584692401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5277401646594432584692401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5277401646594432584692401 - (9650378378515519681201 : Int) * 1) * (5277401646594432584692401 : Int) = (5267751268215917065011200 : Int) * 1 * 5277401646594432584692401 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G002082F03LogY ^ 2)) = N3.frac (5267751268215917065011200) (5277401646594432584692401) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (49628478801410333586092430083077249737315782776673789088937112063843871349764375957133575470168684506973425799489146752754846637410762937106774397702063254429351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5277401646594432584692401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (49537727020352924888544191037759930368885116194005741764665835875689557015999210976032238952277409601196861509377666077336439463098355841130225048353569452851200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5267751268215917065011200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (79348408706953148282337719243251953844576833068555483025010543766962276066699960729505356566761614527961424097226463982195151099564115092332199 : Int) * 5277401646594432584692401 * (49537727020352924888544191037759930368885116194005741764665835875689557015999210976032238952277409601196861509377666077336439463098355841130225048353569452851200 : Int) = (79348408706953148282337719243251953844576833068555483025010543766962276066699960729505356566761614527961424097226463982195151099564115092332199 : Int) * 49628478801410333586092430083077249737315782776673789088937112063843871349764375957133575470168684506973425799489146752754846637410762937106774397702063254429351 * (5267751268215917065011200 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G002082F03LogY * q11EdgeS001G002082F03LogP6) / ((1 : Rat) - (q11EdgeS001G002082F03LogY ^ 2))) = N3.frac (79348408706953148282337719243251953844576833068555483025010543766962276066699960729505356566761614527961424097226463982195151099564115092332199) (49537727020352924888544191037759930368885116194005741764665835875689557015999210976032238952277409601196861509377666077336439463098355841130225048353569452851200) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (49537727020352924888544191037759930368885116194005741764665835875689557015999210976032238952277409601196861509377666077336439463098355841130225048353569452851200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (24768863510176462444272095518879965184442558097002870882332917937844778507999605488016119476138704800598430754688833038668219731549177920565112524176784726425600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (79348408706953148282337719243251953844576833068555483025010543766962276066699960729505356566761614527961424097226463982195151099564115092332199 : Int) * (24768863510176462444272095518879965184442558097002870882332917937844778507999605488016119476138704800598430754688833038668219731549177920565112524176784726425600 : Int) = (79348408706953148282337719243251953844576833068555483025010543766962276066699960729505356566761614527961424097226463982195151099564115092332199 : Int) * 1 * 49537727020352924888544191037759930368885116194005741764665835875689557015999210976032238952277409601196861509377666077336439463098355841130225048353569452851200 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G002082F03LogY * q11EdgeS001G002082F03LogP6) / ((1 : Rat) - (q11EdgeS001G002082F03LogY ^ 2)))) = N3.frac (79348408706953148282337719243251953844576833068555483025010543766962276066699960729505356566761614527961424097226463982195151099564115092332199) (24768863510176462444272095518879965184442558097002870882332917937844778507999605488016119476138704800598430754688833038668219731549177920565112524176784726425600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS001G002082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS001G002082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G002082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G002082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((149718495897 : Int) * 1099511627776 - (1197747967175 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS001G002082F03LogUp - q11EdgeS001G002082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1197747967175 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1197747967175 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1197747967175 : Int) = (1 : Int) * 1099511627776 * (1197747967175 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G002082F03LogUp - q11EdgeS001G002082F03LogDown) / q11EdgeS001G002082F03LogDown) = N3.frac (1) (1197747967175) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (109712877306471798515778924645163225000251313116109769848002912853693629897524271727455145718305691748789938925826981467419492420104831095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (24768863510176462444272095518879965184442558097002870882332917937844778507999605488016119476138704800598430754688833038668219731549177920565112524176784726425600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (173382044571235237109904668632159756291097906679020096176330425564913449555997238416112836332970933604189015282821831270677538120844245443955787669237493084979200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((9388898145038087459768730605403453198321138956329836603240997304740589021500725638024304190025987002920689088856954524038946835870719272 : Int) * 24768863510176462444272095518879965184442558097002870882332917937844778507999605488016119476138704800598430754688833038668219731549177920565112524176784726425600 - (79348408706953148282337719243251953844576833068555483025010543766962276066699960729505356566761614527961424097226463982195151099564115092332199 : Int) * 109712877306471798515778924645163225000251313116109769848002912853693629897524271727455145718305691748789938925826981467419492420104831095) * (173382044571235237109904668632159756291097906679020096176330425564913449555997238416112836332970933604189015282821831270677538120844245443955787669237493084979200 : Int) = (14837514033202336381258345086362595435939554821227595683867570932884842832350030975362884708300387175695643606344816164740249785266770694527396960614472974428527 : Int) * 109712877306471798515778924645163225000251313116109769848002912853693629897524271727455145718305691748789938925826981467419492420104831095 * 24768863510176462444272095518879965184442558097002870882332917937844778507999605488016119476138704800598430754688833038668219731549177920565112524176784726425600 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G002082F03LogY * q11EdgeS001G002082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G002082F03LogY * q11EdgeS001G002082F03LogP6) / ((1 : Rat) - (q11EdgeS001G002082F03LogY ^ 2))))) = N3.frac (14837514033202336381258345086362595435939554821227595683867570932884842832350030975362884708300387175695643606344816164740249785266770694527396960614472974428527) (173382044571235237109904668632159756291097906679020096176330425564913449555997238416112836332970933604189015282821831270677538120844245443955787669237493084979200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G002082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (173382044571235237109904668632159756291097906679020096176330425564913449555997238416112836332970933604189015282821831270677538120844245443955787669237493084979200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (661400011334362934531801867035521531261817576137619385438272192248967931961049035705996842700847372452503262645041775782308723910691243911574507405233356800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((14837514033202336381258345086362595435939554821227595683867570932884842832350030975362884708300387175695643606344816164740249785266770694527396960614472974428527 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 173382044571235237109904668632159756291097906679020096176330425564913449555997238416112836332970933604189015282821831270677538120844245443955787669237493084979200) * (661400011334362934531801867035521531261817576137619385438272192248967931961049035705996842700847372452503262645041775782308723910691243911574507405233356800000000000000000000 : Int) = (2348838389604777213867298890874623145722527179262267945151341058176289974305314876965456980525364727472321890018440231142925534641287659643539913408534083097985831386224289303 : Int) * 173382044571235237109904668632159756291097906679020096176330425564913449555997238416112836332970933604189015282821831270677538120844245443955787669237493084979200 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G002082F03LogY * q11EdgeS001G002082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G002082F03LogY * q11EdgeS001G002082F03LogP6) / ((1 : Rat) - (q11EdgeS001G002082F03LogY ^ 2))))) + ((q11EdgeS001G002082F03LogK : Rat) * L2.lo)) = N3.frac (2348838389604777213867298890874623145722527179262267945151341058176289974305314876965456980525364727472321890018440231142925534641287659643539913408534083097985831386224289303) (661400011334362934531801867035521531261817576137619385438272192248967931961049035705996842700847372452503262645041775782308723910691243911574507405233356800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (109712877306471798515778924645163225000251313116109769848002912853693629897524271727455145718305691748789938925826981467419492420104831095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (24768863510176462444272095518879965184442558097002870882332917937844778507999605488016119476138704800598430754688833038668219731549177920565112524176784726425600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (173382044571235237109904668632159756291097906679020096176330425564913449555997238416112836332970933604189015282821831270677538120844245443955787669237493084979200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((9388898145038087459768730605403453198321138956329836603240997304740589021500725638024304190025987002920689088856954524038946835870719272 : Int) * 24768863510176462444272095518879965184442558097002870882332917937844778507999605488016119476138704800598430754688833038668219731549177920565112524176784726425600 + (79348408706953148282337719243251953844576833068555483025010543766962276066699960729505356566761614527961424097226463982195151099564115092332199 : Int) * 109712877306471798515778924645163225000251313116109769848002912853693629897524271727455145718305691748789938925826981467419492420104831095) * (173382044571235237109904668632159756291097906679020096176330425564913449555997238416112836332970933604189015282821831270677538120844245443955787669237493084979200 : Int) = (14837514033202337492136066983706671388667624226754949507943233892661605182497643712834749642099837388770635541007419556200187146437266445259512354512084267079313 : Int) * 109712877306471798515778924645163225000251313116109769848002912853693629897524271727455145718305691748789938925826981467419492420104831095 * 24768863510176462444272095518879965184442558097002870882332917937844778507999605488016119476138704800598430754688833038668219731549177920565112524176784726425600 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G002082F03LogY * q11EdgeS001G002082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G002082F03LogY * q11EdgeS001G002082F03LogP6) / ((1 : Rat) - (q11EdgeS001G002082F03LogY ^ 2))))) = N3.frac (14837514033202337492136066983706671388667624226754949507943233892661605182497643712834749642099837388770635541007419556200187146437266445259512354512084267079313) (173382044571235237109904668632159756291097906679020096176330425564913449555997238416112836332970933604189015282821831270677538120844245443955787669237493084979200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (173382044571235237109904668632159756291097906679020096176330425564913449555997238416112836332970933604189015282821831270677538120844245443955787669237493084979200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1197747967175 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (173382044571235237109904668632159756291097906679020096176330425564913449555997238416112836332970933604189015282821831270677538120844245443955787669237493084979200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((14837514033202337492136066983706671388667624226754949507943233892661605182497643712834749642099837388770635541007419556200187146437266445259512354512084267079313 : Int) * 1197747967175 + (1 : Int) * 173382044571235237109904668632159756291097906679020096176330425564913449555997238416112836332970933604189015282821831270677538120844245443955787669237493084979200) * (173382044571235237109904668632159756291097906679020096176330425564913449555997238416112836332970933604189015282821831270677538120844245443955787669237493084979200 : Int) = (14837514033347094193314339836833298252176214139625237579095284266982734470675108700445904456595265160009149422481992817592140325621486034724785742271074255672977 : Int) * 173382044571235237109904668632159756291097906679020096176330425564913449555997238416112836332970933604189015282821831270677538120844245443955787669237493084979200 * 1197747967175 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G002082F03LogY * q11EdgeS001G002082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G002082F03LogY * q11EdgeS001G002082F03LogP6) / ((1 : Rat) - (q11EdgeS001G002082F03LogY ^ 2))))) + ((q11EdgeS001G002082F03LogUp - q11EdgeS001G002082F03LogDown) / q11EdgeS001G002082F03LogDown)) = N3.frac (14837514033347094193314339836833298252176214139625237579095284266982734470675108700445904456595265160009149422481992817592140325621486034724785742271074255672977) (173382044571235237109904668632159756291097906679020096176330425564913449555997238416112836332970933604189015282821831270677538120844245443955787669237493084979200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G002082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (173382044571235237109904668632159756291097906679020096176330425564913449555997238416112836332970933604189015282821831270677538120844245443955787669237493084979200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (661400011334362934531801867035521531261817576137619385438272192248967931961049035705996842700847372452503262645041775782308723910691243911574507405233356800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((14837514033347094193314339836833298252176214139625237579095284266982734470675108700445904456595265160009149422481992817592140325621486034724785742271074255672977 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 173382044571235237109904668632159756291097906679020096176330425564913449555997238416112836332970933604189015282821831270677538120844245443955787669237493084979200) * (661400011334362934531801867035521531261817576137619385438272192248967931961049035705996842700847372452503262645041775782308723910691243911574507405233356800000000000000000000 : Int) = (2348838389605329421100433751765304904609956159752221713601823246849282650541302463379441611095108319453805616511520489782729747656915804848277677661238026382837778935457487337 : Int) * 173382044571235237109904668632159756291097906679020096176330425564913449555997238416112836332970933604189015282821831270677538120844245443955787669237493084979200 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G002082F03LogY * q11EdgeS001G002082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G002082F03LogY * q11EdgeS001G002082F03LogP6) / ((1 : Rat) - (q11EdgeS001G002082F03LogY ^ 2))))) + ((q11EdgeS001G002082F03LogUp - q11EdgeS001G002082F03LogDown) / q11EdgeS001G002082F03LogDown)) + ((q11EdgeS001G002082F03LogK : Rat) * L2.hi)) = N3.frac (2348838389605329421100433751765304904609956159752221713601823246849282650541302463379441611095108319453805616511520489782729747656915804848277677661238026382837778935457487337) (661400011334362934531801867035521531261817576137619385438272192248967931961049035705996842700847372452503262645041775782308723910691243911574507405233356800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (661400011334362934531801867035521531261817576137619385438272192248967931961049035705996842700847372452503262645041775782308723910691243911574507405233356800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3904709822920 : Int) * 661400011334362934531801867035521531261817576137619385438272192248967931961049035705996842700847372452503262645041775782308723910691243911574507405233356800000000000000000000 ≤ (2348838389604777213867298890874623145722527179262267945151341058176289974305314876965456980525364727472321890018440231142925534641287659643539913408534083097985831386224289303 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 420784718384262221079623600762558625390571125782655157527133456639586631519083136640864936225966486968742069582701690110894002571411165968428885236872518452138874170274480128 rfl
  have hInt114 : (2348838389604777213867298890874623145722527179262267945151341058176289974305314876965456980525364727472321890018440231142925534641287659643539913408534083097985831386224289303 : Int) * 1099511627776 < ((3904709822920 : Int)+1) * 661400011334362934531801867035521531261817576137619385438272192248967931961049035705996842700847372452503262645041775782308723910691243911574507405233356800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 240615292950100713452178266272962905871246450354964227911138735609381300441965899065131906474880885483761193062340085671414721339280077943145622168360838347861125829725519871 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G002082F03LogY * q11EdgeS001G002082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G002082F03LogY * q11EdgeS001G002082F03LogP6) / ((1 : Rat) - (q11EdgeS001G002082F03LogY ^ 2))))) + ((q11EdgeS001G002082F03LogK : Rat) * L2.lo))) = N3.frac (3904709822920) 1099511627776 := root129_rdn_cert (3904709822920 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (661400011334362934531801867035521531261817576137619385438272192248967931961049035705996842700847372452503262645041775782308723910691243911574507405233356800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3904709822922 : Int)-1) * 661400011334362934531801867035521531261817576137619385438272192248967931961049035705996842700847372452503262645041775782308723910691243911574507405233356800000000000000000000 < (2348838389605329421100433751765304904609956159752221713601823246849282650541302463379441611095108319453805616511520489782729747656915804848277677661238026382837778935457487337 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 366542980823691307792643638434830176233967513620100292026188081947882548527737868919655208031472482577289984199877833084532939841627882766311268373188454673306345151777472511 rfl
  have hInt118 : (2348838389605329421100433751765304904609956159752221713601823246849282650541302463379441611095108319453805616511520489782729747656915804848277677661238026382837778935457487337 : Int) * 1099511627776 ≤ (3904709822922 : Int) * 661400011334362934531801867035521531261817576137619385438272192248967931961049035705996842700847372452503262645041775782308723910691243911574507405233356800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 294857030510671626739158228600691355027850062517519093412084110301085383433311166786341634669374889875213278445163942697775784069063361145263239032044902126693654848222527488 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G002082F03LogY * q11EdgeS001G002082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G002082F03LogY * q11EdgeS001G002082F03LogP6) / ((1 : Rat) - (q11EdgeS001G002082F03LogY ^ 2))))) + ((q11EdgeS001G002082F03LogUp - q11EdgeS001G002082F03LogDown) / q11EdgeS001G002082F03LogDown)) + ((q11EdgeS001G002082F03LogK : Rat) * L2.hi))) = N3.frac (3904709822922) 1099511627776 := root129_rup_cert (3904709822922 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G002082F03LogPositive.lo = N3.frac (488088727865) (137438953472) := rfl
  have hBridge121 : q11EdgeS001G002082F03LogPositive.hi = N3.frac (1952354911461) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3904709822920 : Int) * 137438953472 = (488088727865 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G002082F03LogY * q11EdgeS001G002082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G002082F03LogY * q11EdgeS001G002082F03LogP6) / ((1 : Rat) - (q11EdgeS001G002082F03LogY ^ 2))))) + ((q11EdgeS001G002082F03LogK : Rat) * L2.lo))) = q11EdgeS001G002082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3904709822922 : Int) * 549755813888 = (1952354911461 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G002082F03LogY * q11EdgeS001G002082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G002082F03LogY * q11EdgeS001G002082F03LogP6) / ((1 : Rat) - (q11EdgeS001G002082F03LogY ^ 2))))) + ((q11EdgeS001G002082F03LogUp - q11EdgeS001G002082F03LogDown) / q11EdgeS001G002082F03LogDown)) + ((q11EdgeS001G002082F03LogK : Rat) * L2.hi))) = q11EdgeS001G002082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G002082F03LogValue : QI := ⟨((488088727865 : Rat) / 137438953472), ((1952354911461 : Rat) / 549755813888)⟩
theorem q11EdgeS001G002082F03LogValue_exact : logI q11EdgeS001G002082F03LogArgument = q11EdgeS001G002082F03LogValue := by
  refine q11LogI082_exact q11EdgeS001G002082F03LogArgument q11EdgeS001G002082F03LogK q11EdgeS001G002082F03LogPositive q11EdgeS001G002082F03LogValue q11EdgeS001G002082F03LogK_exact q11EdgeS001G002082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G002082F03LogArgument = N3.frac (54583165757238352037254547229107241876472681) (1565824652692350529045644796730592025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1565824652692350529045644796730592025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1565824652692350529045644796730592024999999 rfl
  have hInt7 : (0 : Int) * 1565824652692350529045644796730592025000000 < (54583165757238352037254547229107241876472681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54583165757238352037254547229107241876472680 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G002082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G002082F03LogPositive.lo = N3.frac (488088727865) (137438953472) := rfl
  have hBridge10 : q11EdgeS001G002082F03LogPositive.hi = N3.frac (1952354911461) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G002082F03LogValue.lo = N3.frac (488088727865) (137438953472) := rfl
  have hBridge12 : q11EdgeS001G002082F03LogValue.hi = N3.frac (1952354911461) (549755813888) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (488088727865 : Int) * 137438953472 = (488088727865 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS001G002082F03LogPositive.lo = q11EdgeS001G002082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1952354911461 : Int) * 549755813888 = (1952354911461 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G002082F03LogPositive.hi = q11EdgeS001G002082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G002082F03AtanMagnitude : Rat := ((7387452401463906665709 : Rat) / 93342237725000000000)
def q11EdgeS001G002082F03AtanReduced : Rat := ((93342237725000000000 : Rat) / 7387452401463906665709)
def q11EdgeS001G002082F03AtanRatio : Rat := ((93342237725000000000 : Rat) / 7387452401463906665709)
def q11EdgeS001G002082F03AtanDown : Rat := ((6946296921 : Rat) / 549755813888)
def q11EdgeS001G002082F03AtanUp : Rat := ((13892593843 : Rat) / 1099511627776)
def q11EdgeS001G002082F03AtanIndex : Nat := 0
theorem q11EdgeS001G002082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G002082F03AtanArgument = q11EdgeS001G002082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS001G002082F03AtanArgument = N3.frac (7387452401463906665709) (93342237725000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (93342237725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93342237724999999999 rfl
  have hInt5 : (0 : Int) * 93342237725000000000 ≤ (7387452401463906665709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7387452401463906665709 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G002082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G002082F03AtanMagnitude = N3.frac (7387452401463906665709) (93342237725000000000) := rfl
  have hInt8 : (93342237725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (93342237725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7387452401463906665709 : Int) * 93342237725000000000 = (7387452401463906665709 : Int) * 93342237725000000000 := rfl
  have hBridge11 : q11EdgeS001G002082F03AtanArgument = q11EdgeS001G002082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G002082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS001G002082F03AtanMagnitude = q11EdgeS001G002082F03AtanReduced := by
  have hBridge1 : q11EdgeS001G002082F03AtanMagnitude = N3.frac (7387452401463906665709) (93342237725000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (93342237725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93342237724999999999 rfl
  have hInt5 : (1 : Int) * 93342237725000000000 < (7387452401463906665709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7294110163738906665708 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G002082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (93342237725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7387452401463906665709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7387452401463906665709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 93342237725000000000 * (7387452401463906665709 : Int) = (93342237725000000000 : Int) * 1 * (7387452401463906665709 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G002082F03AtanMagnitude) = N3.frac (93342237725000000000) (7387452401463906665709) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G002082F03AtanReduced = N3.frac (93342237725000000000) (7387452401463906665709) := rfl
  have hInt14 : (7387452401463906665709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7387452401463906665709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (93342237725000000000 : Int) * 7387452401463906665709 = (93342237725000000000 : Int) * 7387452401463906665709 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G002082F03AtanMagnitude) = q11EdgeS001G002082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G002082F03AtanIndex_exact : atIdx q11EdgeS001G002082F03AtanReduced = q11EdgeS001G002082F03AtanIndex := by
  have hBridge1 : q11EdgeS001G002082F03AtanReduced = N3.frac (93342237725000000000) (7387452401463906665709) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (7387452401463906665709 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7387452401463906665708 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (93342237725000000000 : Int) * 8 < (1 : Int) * 7387452401463906665709 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6640714499663906665708 rfl
  have hBridge13 : q11EdgeS001G002082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G002082F03AtanIndex]
theorem q11EdgeS001G002082F03AtanRatio_exact : (q11EdgeS001G002082F03AtanReduced - (q11EdgeS001G002082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS001G002082F03AtanReduced * ((q11EdgeS001G002082F03AtanIndex : Rat) / 4)) = q11EdgeS001G002082F03AtanRatio := by
  have hBridge1 : q11EdgeS001G002082F03AtanReduced = N3.frac (93342237725000000000) (7387452401463906665709) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G002082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G002082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G002082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G002082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (7387452401463906665709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7387452401463906665709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((93342237725000000000 : Int) * 1 - (0 : Int) * 7387452401463906665709) * (7387452401463906665709 : Int) = (93342237725000000000 : Int) * 7387452401463906665709 * 1 := rfl
  have hBridge16 : (q11EdgeS001G002082F03AtanReduced - ((q11EdgeS001G002082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (93342237725000000000) (7387452401463906665709) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (7387452401463906665709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (93342237725000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 7387452401463906665709 * 1 := rfl
  have hBridge22 : (q11EdgeS001G002082F03AtanReduced * ((q11EdgeS001G002082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G002082F03AtanReduced * ((q11EdgeS001G002082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (7387452401463906665709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7387452401463906665709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (93342237725000000000 : Int) * 1 * (7387452401463906665709 : Int) = (93342237725000000000 : Int) * 7387452401463906665709 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G002082F03AtanReduced - ((q11EdgeS001G002082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G002082F03AtanReduced * ((q11EdgeS001G002082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (93342237725000000000) (7387452401463906665709) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G002082F03AtanRatio = N3.frac (93342237725000000000) (7387452401463906665709) := rfl
  have hInt35 : (7387452401463906665709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (7387452401463906665709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (93342237725000000000 : Int) * 7387452401463906665709 = (93342237725000000000 : Int) * 7387452401463906665709 := rfl
  have hBridge38 : ((q11EdgeS001G002082F03AtanReduced - ((q11EdgeS001G002082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G002082F03AtanReduced * ((q11EdgeS001G002082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G002082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G002082F03AtanDown_exact : rdn q11EdgeS001G002082F03AtanRatio = q11EdgeS001G002082F03AtanDown := by
  have hBridge1 : q11EdgeS001G002082F03AtanRatio = N3.frac (93342237725000000000) (7387452401463906665709) := rfl
  have hInt2 : 0 < (7387452401463906665709 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (13892593842 : Int) * 7387452401463906665709 ≤ (93342237725000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 623523520308394036022 rfl
  have hInt4 : (93342237725000000000 : Int) * 1099511627776 < ((13892593842 : Int)+1) * 7387452401463906665709 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6763928881155512629686 rfl
  have hBridge5 : (rdn q11EdgeS001G002082F03AtanRatio) = N3.frac (13892593842) 1099511627776 := root129_rdn_cert (13892593842 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G002082F03AtanDown = N3.frac (6946296921) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (13892593842 : Int) * 549755813888 = (6946296921 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G002082F03AtanRatio) = q11EdgeS001G002082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G002082F03AtanUp_exact : rup q11EdgeS001G002082F03AtanRatio = q11EdgeS001G002082F03AtanUp := by
  have hBridge1 : q11EdgeS001G002082F03AtanRatio = N3.frac (93342237725000000000) (7387452401463906665709) := rfl
  have hInt2 : 0 < (7387452401463906665709 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((13892593843 : Int)-1) * 7387452401463906665709 < (93342237725000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 623523520308394036021 rfl
  have hInt4 : (93342237725000000000 : Int) * 1099511627776 ≤ (13892593843 : Int) * 7387452401463906665709 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6763928881155512629687 rfl
  have hBridge5 : (rup q11EdgeS001G002082F03AtanRatio) = N3.frac (13892593843) 1099511627776 := root129_rup_cert (13892593843 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G002082F03AtanUp = N3.frac (13892593843) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (13892593843 : Int) * 1099511627776 = (13892593843 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G002082F03AtanRatio) = q11EdgeS001G002082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G002082F03AtanH0 : Rat := ((970813771631335041044708239337633039904160377057937219342862183990447094981864188582526364243143191172343820172297831373 : Rat) / (385 * 2 ^ 390))
def q11EdgeS001G002082F03AtanH1 : Rat := ((3212016581130016786091328376053952591542511089513596591433353897396286182691481335889701388113961 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS001G002082F03AtanH2 : Rat := ((2125495495930298894011251872117634399850046139631521750820592178219503213 : Rat) / (385 * 2 ^ 234))
def q11EdgeS001G002082F03AtanH3 : Rat := ((1004657626446935032915379565121782429489797875751 : Rat) / (77 * 2 ^ 156))
def q11EdgeS001G002082F03AtanH4 : Rat := ((3324111744571997983719815 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G002082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G002082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G002082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G002082F03AtanP1 : Rat := ((48251040914694080241 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G002082F03AtanP2 : Rat := ((2328162949351482143608661707928946618081 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G002082F03AtanP3 : Rat := ((112336285725233206578775107194007818001875058045587795437521 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G002082F03AtanP4 : Rat := ((5420342718732992009093106385026205973930356934548407173575058867778127276122561 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G002082F03AtanP5 : Rat := ((261537178293249744452907326527576518881462497669220036504048644756322041165025695803800574684417201 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G002082F03AtanP6 : Rat := ((12619441090541233897357514709835514492162066494565352160640138866002305249241838462695932601509221595289260503814625441 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G002082F03AtanH6_exact : hsum (-q11EdgeS001G002082F03AtanDown ^ 2) 6 0 = q11EdgeS001G002082F03AtanH6 := by
  have hBridge1 : q11EdgeS001G002082F03AtanDown = N3.frac (6946296921) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6946296921 : Int) * (6946296921 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (48251040914694080241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G002082F03AtanDown * q11EdgeS001G002082F03AtanDown) = N3.frac (48251040914694080241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082F03AtanDown ^ 2) = (q11EdgeS001G002082F03AtanDown * q11EdgeS001G002082F03AtanDown) := pow_two q11EdgeS001G002082F03AtanDown
  have hBridge8 : (q11EdgeS001G002082F03AtanDown ^ 2) = N3.frac (48251040914694080241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G002082F03AtanDown ^ 2)) = N3.frac (-48251040914694080241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (48251040914694080241) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G002082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G002082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G002082F03AtanH5_exact : hsum (-q11EdgeS001G002082F03AtanDown ^ 2) 5 1 = q11EdgeS001G002082F03AtanH5 := by
  have hBridge1 : q11EdgeS001G002082F03AtanDown = N3.frac (6946296921) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6946296921 : Int) * (6946296921 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (48251040914694080241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G002082F03AtanDown * q11EdgeS001G002082F03AtanDown) = N3.frac (48251040914694080241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082F03AtanDown ^ 2) = (q11EdgeS001G002082F03AtanDown * q11EdgeS001G002082F03AtanDown) := pow_two q11EdgeS001G002082F03AtanDown
  have hBridge8 : (q11EdgeS001G002082F03AtanDown ^ 2) = N3.frac (48251040914694080241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G002082F03AtanDown ^ 2)) = N3.frac (-48251040914694080241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (48251040914694080241) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G002082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G002082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-48251040914694080241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G002082F03AtanDown ^ 2)) * q11EdgeS001G002082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G002082F03AtanDown ^ 2)) * q11EdgeS001G002082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G002082F03AtanDown ^ 2)) * q11EdgeS001G002082F03AtanH6)) = q11EdgeS001G002082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G002082F03AtanDown ^ 2) 5 0 q11EdgeS001G002082F03AtanH6 q11EdgeS001G002082F03AtanH5 q11EdgeS001G002082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d9b73b9a5ccc0e76 : q11EdgeS001G002082F03AtanH4 = N3.frac (3324111744571997983719815) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G002082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082F03AtanH4_exact : hsum (-q11EdgeS001G002082F03AtanDown ^ 2) 4 2 = q11EdgeS001G002082F03AtanH4 := by
  have hBridge1 : q11EdgeS001G002082F03AtanDown = N3.frac (6946296921) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6946296921 : Int) * (6946296921 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (48251040914694080241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G002082F03AtanDown * q11EdgeS001G002082F03AtanDown) = N3.frac (48251040914694080241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082F03AtanDown ^ 2) = (q11EdgeS001G002082F03AtanDown * q11EdgeS001G002082F03AtanDown) := pow_two q11EdgeS001G002082F03AtanDown
  have hBridge8 : (q11EdgeS001G002082F03AtanDown ^ 2) = N3.frac (48251040914694080241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G002082F03AtanDown ^ 2)) = N3.frac (-48251040914694080241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (48251040914694080241) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G002082F03AtanH4 = N3.frac (3324111744571997983719815) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d9b73b9a5ccc0e76
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G002082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-48251040914694080241 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-48251040914694080241 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G002082F03AtanDown ^ 2)) * q11EdgeS001G002082F03AtanH5) = N3.frac (-48251040914694080241) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-48251040914694080241 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3324111744571997983719815 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G002082F03AtanDown ^ 2)) * q11EdgeS001G002082F03AtanH5)) = N3.frac (3324111744571997983719815) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3324111744571997983719815 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3324111744571997983719815 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G002082F03AtanDown ^ 2)) * q11EdgeS001G002082F03AtanH5)) = q11EdgeS001G002082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G002082F03AtanDown ^ 2) 4 1 q11EdgeS001G002082F03AtanH5 q11EdgeS001G002082F03AtanH4 q11EdgeS001G002082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_59e8e7643845f18c : q11EdgeS001G002082F03AtanH3 = N3.frac (1004657626446935032915379565121782429489797875751) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G002082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082F03AtanH3_exact : hsum (-q11EdgeS001G002082F03AtanDown ^ 2) 3 3 = q11EdgeS001G002082F03AtanH3 := by
  have hBridge1 : q11EdgeS001G002082F03AtanDown = N3.frac (6946296921) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6946296921 : Int) * (6946296921 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (48251040914694080241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G002082F03AtanDown * q11EdgeS001G002082F03AtanDown) = N3.frac (48251040914694080241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082F03AtanDown ^ 2) = (q11EdgeS001G002082F03AtanDown * q11EdgeS001G002082F03AtanDown) := pow_two q11EdgeS001G002082F03AtanDown
  have hBridge8 : (q11EdgeS001G002082F03AtanDown ^ 2) = N3.frac (48251040914694080241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G002082F03AtanDown ^ 2)) = N3.frac (-48251040914694080241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (48251040914694080241) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G002082F03AtanH3 = N3.frac (1004657626446935032915379565121782429489797875751) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_59e8e7643845f18c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G002082F03AtanH4 = N3.frac (3324111744571997983719815) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d9b73b9a5ccc0e76
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-48251040914694080241 : Int) * (3324111744571997983719815 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-17821316865817621379108195808878074807963935 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G002082F03AtanDown ^ 2)) * q11EdgeS001G002082F03AtanH4) = N3.frac (-17821316865817621379108195808878074807963935) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-17821316865817621379108195808878074807963935 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1004657626446935032915379565121782429489797875751 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G002082F03AtanDown ^ 2)) * q11EdgeS001G002082F03AtanH4)) = N3.frac (1004657626446935032915379565121782429489797875751) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1004657626446935032915379565121782429489797875751 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1004657626446935032915379565121782429489797875751 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G002082F03AtanDown ^ 2)) * q11EdgeS001G002082F03AtanH4)) = q11EdgeS001G002082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G002082F03AtanDown ^ 2) 3 2 q11EdgeS001G002082F03AtanH4 q11EdgeS001G002082F03AtanH3 q11EdgeS001G002082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_0eb6b4cd9f52df4d : q11EdgeS001G002082F03AtanH2 = N3.frac (2125495495930298894011251872117634399850046139631521750820592178219503213) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G002082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082F03AtanH2_exact : hsum (-q11EdgeS001G002082F03AtanDown ^ 2) 2 4 = q11EdgeS001G002082F03AtanH2 := by
  have hBridge1 : q11EdgeS001G002082F03AtanDown = N3.frac (6946296921) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6946296921 : Int) * (6946296921 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (48251040914694080241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G002082F03AtanDown * q11EdgeS001G002082F03AtanDown) = N3.frac (48251040914694080241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082F03AtanDown ^ 2) = (q11EdgeS001G002082F03AtanDown * q11EdgeS001G002082F03AtanDown) := pow_two q11EdgeS001G002082F03AtanDown
  have hBridge8 : (q11EdgeS001G002082F03AtanDown ^ 2) = N3.frac (48251040914694080241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G002082F03AtanDown ^ 2)) = N3.frac (-48251040914694080241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (48251040914694080241) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G002082F03AtanH2 = N3.frac (2125495495930298894011251872117634399850046139631521750820592178219503213) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_0eb6b4cd9f52df4d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G002082F03AtanH3 = N3.frac (1004657626446935032915379565121782429489797875751) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_59e8e7643845f18c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-48251040914694080241 : Int) * (1004657626446935032915379565121782429489797875751 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-48475776238950503730586692737887900979084759391461633893056542135991 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G002082F03AtanDown ^ 2)) * q11EdgeS001G002082F03AtanH3) = N3.frac (-48475776238950503730586692737887900979084759391461633893056542135991) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-48475776238950503730586692737887900979084759391461633893056542135991 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2125495495930298894011251872117634399850046139631521750820592178219503213 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G002082F03AtanDown ^ 2)) * q11EdgeS001G002082F03AtanH3)) = N3.frac (2125495495930298894011251872117634399850046139631521750820592178219503213) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2125495495930298894011251872117634399850046139631521750820592178219503213 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2125495495930298894011251872117634399850046139631521750820592178219503213 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G002082F03AtanDown ^ 2)) * q11EdgeS001G002082F03AtanH3)) = q11EdgeS001G002082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G002082F03AtanDown ^ 2) 2 3 q11EdgeS001G002082F03AtanH3 q11EdgeS001G002082F03AtanH2 q11EdgeS001G002082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_18b783af625c16e3 : q11EdgeS001G002082F03AtanH1 = N3.frac (3212016581130016786091328376053952591542511089513596591433353897396286182691481335889701388113961) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G002082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082F03AtanH1_exact : hsum (-q11EdgeS001G002082F03AtanDown ^ 2) 1 5 = q11EdgeS001G002082F03AtanH1 := by
  have hBridge1 : q11EdgeS001G002082F03AtanDown = N3.frac (6946296921) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6946296921 : Int) * (6946296921 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (48251040914694080241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G002082F03AtanDown * q11EdgeS001G002082F03AtanDown) = N3.frac (48251040914694080241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082F03AtanDown ^ 2) = (q11EdgeS001G002082F03AtanDown * q11EdgeS001G002082F03AtanDown) := pow_two q11EdgeS001G002082F03AtanDown
  have hBridge8 : (q11EdgeS001G002082F03AtanDown ^ 2) = N3.frac (48251040914694080241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G002082F03AtanDown ^ 2)) = N3.frac (-48251040914694080241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (48251040914694080241) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G002082F03AtanH1 = N3.frac (3212016581130016786091328376053952591542511089513596591433353897396286182691481335889701388113961) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_18b783af625c16e3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G002082F03AtanH2 = N3.frac (2125495495930298894011251872117634399850046139631521750820592178219503213) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_0eb6b4cd9f52df4d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-48251040914694080241 : Int) * (2125495495930298894011251872117634399850046139631521750820592178219503213 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-102557370138130836853245580033464436404169520612746123271381872532983927770038764422979314333 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G002082F03AtanDown ^ 2)) * q11EdgeS001G002082F03AtanH2) = N3.frac (-102557370138130836853245580033464436404169520612746123271381872532983927770038764422979314333) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-102557370138130836853245580033464436404169520612746123271381872532983927770038764422979314333 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3212016581130016786091328376053952591542511089513596591433353897396286182691481335889701388113961 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G002082F03AtanDown ^ 2)) * q11EdgeS001G002082F03AtanH2)) = N3.frac (3212016581130016786091328376053952591542511089513596591433353897396286182691481335889701388113961) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3212016581130016786091328376053952591542511089513596591433353897396286182691481335889701388113961 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3212016581130016786091328376053952591542511089513596591433353897396286182691481335889701388113961 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G002082F03AtanDown ^ 2)) * q11EdgeS001G002082F03AtanH2)) = q11EdgeS001G002082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G002082F03AtanDown ^ 2) 1 4 q11EdgeS001G002082F03AtanH2 q11EdgeS001G002082F03AtanH1 q11EdgeS001G002082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e1774f63559b8342 : q11EdgeS001G002082F03AtanH0 = N3.frac (970813771631335041044708239337633039904160377057937219342862183990447094981864188582526364243143191172343820172297831373) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G002082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082F03AtanH0_exact : hsum (-q11EdgeS001G002082F03AtanDown ^ 2) 0 6 = q11EdgeS001G002082F03AtanH0 := by
  have hBridge1 : q11EdgeS001G002082F03AtanDown = N3.frac (6946296921) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6946296921 : Int) * (6946296921 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (48251040914694080241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G002082F03AtanDown * q11EdgeS001G002082F03AtanDown) = N3.frac (48251040914694080241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082F03AtanDown ^ 2) = (q11EdgeS001G002082F03AtanDown * q11EdgeS001G002082F03AtanDown) := pow_two q11EdgeS001G002082F03AtanDown
  have hBridge8 : (q11EdgeS001G002082F03AtanDown ^ 2) = N3.frac (48251040914694080241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G002082F03AtanDown ^ 2)) = N3.frac (-48251040914694080241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (48251040914694080241) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G002082F03AtanH0 = N3.frac (970813771631335041044708239337633039904160377057937219342862183990447094981864188582526364243143191172343820172297831373) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e1774f63559b8342
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G002082F03AtanH1 = N3.frac (3212016581130016786091328376053952591542511089513596591433353897396286182691481335889701388113961) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_18b783af625c16e3
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-48251040914694080241 : Int) * (3212016581130016786091328376053952591542511089513596591433353897396286182691481335889701388113961 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-51661047824926745847308729905604253004398566331386555383765490167489467827080882721156277221130217131493508862114867 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G002082F03AtanDown ^ 2)) * q11EdgeS001G002082F03AtanH1) = N3.frac (-51661047824926745847308729905604253004398566331386555383765490167489467827080882721156277221130217131493508862114867) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-51661047824926745847308729905604253004398566331386555383765490167489467827080882721156277221130217131493508862114867 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (970813771631335041044708239337633039904160377057937219342862183990447094981864188582526364243143191172343820172297831373 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G002082F03AtanDown ^ 2)) * q11EdgeS001G002082F03AtanH1)) = N3.frac (970813771631335041044708239337633039904160377057937219342862183990447094981864188582526364243143191172343820172297831373) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (970813771631335041044708239337633039904160377057937219342862183990447094981864188582526364243143191172343820172297831373 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (970813771631335041044708239337633039904160377057937219342862183990447094981864188582526364243143191172343820172297831373 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G002082F03AtanDown ^ 2)) * q11EdgeS001G002082F03AtanH1)) = q11EdgeS001G002082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G002082F03AtanDown ^ 2) 0 5 q11EdgeS001G002082F03AtanH1 q11EdgeS001G002082F03AtanH0 q11EdgeS001G002082F03AtanH1_exact hBridge33
theorem q11EdgeS001G002082F03AtanP0_exact : (q11EdgeS001G002082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G002082F03AtanP0 := by
  have hBridge1 : q11EdgeS001G002082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G002082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ef1d4a8071284dbb : q11EdgeS001G002082F03AtanP1 = N3.frac (48251040914694080241) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G002082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082F03AtanP1_exact : (q11EdgeS001G002082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G002082F03AtanP1 := by
  have hBridge1 : q11EdgeS001G002082F03AtanP1 = N3.frac (48251040914694080241) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_ef1d4a8071284dbb
  have hBridge2 : q11EdgeS001G002082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G002082F03AtanDown = N3.frac (6946296921) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6946296921 : Int) * (6946296921 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (48251040914694080241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G002082F03AtanDown * q11EdgeS001G002082F03AtanDown) = N3.frac (48251040914694080241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082F03AtanDown ^ 2) = (q11EdgeS001G002082F03AtanDown * q11EdgeS001G002082F03AtanDown) := pow_two q11EdgeS001G002082F03AtanDown
  have hBridge10 : (q11EdgeS001G002082F03AtanDown ^ 2) = N3.frac (48251040914694080241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (48251040914694080241 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (48251040914694080241 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G002082F03AtanP0 * (q11EdgeS001G002082F03AtanDown ^ 2)) = N3.frac (48251040914694080241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (48251040914694080241 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (48251040914694080241 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G002082F03AtanP0 * (q11EdgeS001G002082F03AtanDown ^ 2)) = q11EdgeS001G002082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082F03AtanDown ^ 2) 0 q11EdgeS001G002082F03AtanP0 q11EdgeS001G002082F03AtanP1 q11EdgeS001G002082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f2194b6e4f246dce : q11EdgeS001G002082F03AtanP2 = N3.frac (2328162949351482143608661707928946618081) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G002082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082F03AtanP2_exact : (q11EdgeS001G002082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G002082F03AtanP2 := by
  have hBridge1 : q11EdgeS001G002082F03AtanP2 = N3.frac (2328162949351482143608661707928946618081) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f2194b6e4f246dce
  have hBridge2 : q11EdgeS001G002082F03AtanP1 = N3.frac (48251040914694080241) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_ef1d4a8071284dbb
  have hBridge3 : q11EdgeS001G002082F03AtanDown = N3.frac (6946296921) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6946296921 : Int) * (6946296921 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (48251040914694080241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G002082F03AtanDown * q11EdgeS001G002082F03AtanDown) = N3.frac (48251040914694080241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082F03AtanDown ^ 2) = (q11EdgeS001G002082F03AtanDown * q11EdgeS001G002082F03AtanDown) := pow_two q11EdgeS001G002082F03AtanDown
  have hBridge10 : (q11EdgeS001G002082F03AtanDown ^ 2) = N3.frac (48251040914694080241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (48251040914694080241 : Int) * (48251040914694080241 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (2328162949351482143608661707928946618081 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G002082F03AtanP1 * (q11EdgeS001G002082F03AtanDown ^ 2)) = N3.frac (2328162949351482143608661707928946618081) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2328162949351482143608661707928946618081 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (2328162949351482143608661707928946618081 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G002082F03AtanP1 * (q11EdgeS001G002082F03AtanDown ^ 2)) = q11EdgeS001G002082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082F03AtanDown ^ 2) 1 q11EdgeS001G002082F03AtanP1 q11EdgeS001G002082F03AtanP2 q11EdgeS001G002082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_b65ad0b59457f784 : q11EdgeS001G002082F03AtanP3 = N3.frac (112336285725233206578775107194007818001875058045587795437521) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G002082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082F03AtanP3_exact : (q11EdgeS001G002082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G002082F03AtanP3 := by
  have hBridge1 : q11EdgeS001G002082F03AtanP3 = N3.frac (112336285725233206578775107194007818001875058045587795437521) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_b65ad0b59457f784
  have hBridge2 : q11EdgeS001G002082F03AtanP2 = N3.frac (2328162949351482143608661707928946618081) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f2194b6e4f246dce
  have hBridge3 : q11EdgeS001G002082F03AtanDown = N3.frac (6946296921) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6946296921 : Int) * (6946296921 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (48251040914694080241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G002082F03AtanDown * q11EdgeS001G002082F03AtanDown) = N3.frac (48251040914694080241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082F03AtanDown ^ 2) = (q11EdgeS001G002082F03AtanDown * q11EdgeS001G002082F03AtanDown) := pow_two q11EdgeS001G002082F03AtanDown
  have hBridge10 : (q11EdgeS001G002082F03AtanDown ^ 2) = N3.frac (48251040914694080241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2328162949351482143608661707928946618081 : Int) * (48251040914694080241 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (112336285725233206578775107194007818001875058045587795437521 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G002082F03AtanP2 * (q11EdgeS001G002082F03AtanDown ^ 2)) = N3.frac (112336285725233206578775107194007818001875058045587795437521) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (112336285725233206578775107194007818001875058045587795437521 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (112336285725233206578775107194007818001875058045587795437521 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G002082F03AtanP2 * (q11EdgeS001G002082F03AtanDown ^ 2)) = q11EdgeS001G002082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082F03AtanDown ^ 2) 2 q11EdgeS001G002082F03AtanP2 q11EdgeS001G002082F03AtanP3 q11EdgeS001G002082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_230ed06b3b7ef762 : q11EdgeS001G002082F03AtanP4 = N3.frac (5420342718732992009093106385026205973930356934548407173575058867778127276122561) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G002082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082F03AtanP4_exact : (q11EdgeS001G002082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G002082F03AtanP4 := by
  have hBridge1 : q11EdgeS001G002082F03AtanP4 = N3.frac (5420342718732992009093106385026205973930356934548407173575058867778127276122561) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_230ed06b3b7ef762
  have hBridge2 : q11EdgeS001G002082F03AtanP3 = N3.frac (112336285725233206578775107194007818001875058045587795437521) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_b65ad0b59457f784
  have hBridge3 : q11EdgeS001G002082F03AtanDown = N3.frac (6946296921) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6946296921 : Int) * (6946296921 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (48251040914694080241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G002082F03AtanDown * q11EdgeS001G002082F03AtanDown) = N3.frac (48251040914694080241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082F03AtanDown ^ 2) = (q11EdgeS001G002082F03AtanDown * q11EdgeS001G002082F03AtanDown) := pow_two q11EdgeS001G002082F03AtanDown
  have hBridge10 : (q11EdgeS001G002082F03AtanDown ^ 2) = N3.frac (48251040914694080241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (112336285725233206578775107194007818001875058045587795437521 : Int) * (48251040914694080241 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (5420342718732992009093106385026205973930356934548407173575058867778127276122561 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G002082F03AtanP3 * (q11EdgeS001G002082F03AtanDown ^ 2)) = N3.frac (5420342718732992009093106385026205973930356934548407173575058867778127276122561) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5420342718732992009093106385026205973930356934548407173575058867778127276122561 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (5420342718732992009093106385026205973930356934548407173575058867778127276122561 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G002082F03AtanP3 * (q11EdgeS001G002082F03AtanDown ^ 2)) = q11EdgeS001G002082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082F03AtanDown ^ 2) 3 q11EdgeS001G002082F03AtanP3 q11EdgeS001G002082F03AtanP4 q11EdgeS001G002082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_da0da6736e780d3d : q11EdgeS001G002082F03AtanP5 = N3.frac (261537178293249744452907326527576518881462497669220036504048644756322041165025695803800574684417201) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G002082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082F03AtanP5_exact : (q11EdgeS001G002082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G002082F03AtanP5 := by
  have hBridge1 : q11EdgeS001G002082F03AtanP5 = N3.frac (261537178293249744452907326527576518881462497669220036504048644756322041165025695803800574684417201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_da0da6736e780d3d
  have hBridge2 : q11EdgeS001G002082F03AtanP4 = N3.frac (5420342718732992009093106385026205973930356934548407173575058867778127276122561) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_230ed06b3b7ef762
  have hBridge3 : q11EdgeS001G002082F03AtanDown = N3.frac (6946296921) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6946296921 : Int) * (6946296921 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (48251040914694080241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G002082F03AtanDown * q11EdgeS001G002082F03AtanDown) = N3.frac (48251040914694080241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082F03AtanDown ^ 2) = (q11EdgeS001G002082F03AtanDown * q11EdgeS001G002082F03AtanDown) := pow_two q11EdgeS001G002082F03AtanDown
  have hBridge10 : (q11EdgeS001G002082F03AtanDown ^ 2) = N3.frac (48251040914694080241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5420342718732992009093106385026205973930356934548407173575058867778127276122561 : Int) * (48251040914694080241 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (261537178293249744452907326527576518881462497669220036504048644756322041165025695803800574684417201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G002082F03AtanP4 * (q11EdgeS001G002082F03AtanDown ^ 2)) = N3.frac (261537178293249744452907326527576518881462497669220036504048644756322041165025695803800574684417201) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (261537178293249744452907326527576518881462497669220036504048644756322041165025695803800574684417201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (261537178293249744452907326527576518881462497669220036504048644756322041165025695803800574684417201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G002082F03AtanP4 * (q11EdgeS001G002082F03AtanDown ^ 2)) = q11EdgeS001G002082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082F03AtanDown ^ 2) 4 q11EdgeS001G002082F03AtanP4 q11EdgeS001G002082F03AtanP5 q11EdgeS001G002082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_33c967b8ef63d260 : q11EdgeS001G002082F03AtanP6 = N3.frac (12619441090541233897357514709835514492162066494565352160640138866002305249241838462695932601509221595289260503814625441) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G002082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082F03AtanP6_exact : (q11EdgeS001G002082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G002082F03AtanP6 := by
  have hBridge1 : q11EdgeS001G002082F03AtanP6 = N3.frac (12619441090541233897357514709835514492162066494565352160640138866002305249241838462695932601509221595289260503814625441) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_33c967b8ef63d260
  have hBridge2 : q11EdgeS001G002082F03AtanP5 = N3.frac (261537178293249744452907326527576518881462497669220036504048644756322041165025695803800574684417201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_da0da6736e780d3d
  have hBridge3 : q11EdgeS001G002082F03AtanDown = N3.frac (6946296921) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6946296921 : Int) * (6946296921 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (48251040914694080241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G002082F03AtanDown * q11EdgeS001G002082F03AtanDown) = N3.frac (48251040914694080241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082F03AtanDown ^ 2) = (q11EdgeS001G002082F03AtanDown * q11EdgeS001G002082F03AtanDown) := pow_two q11EdgeS001G002082F03AtanDown
  have hBridge10 : (q11EdgeS001G002082F03AtanDown ^ 2) = N3.frac (48251040914694080241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (261537178293249744452907326527576518881462497669220036504048644756322041165025695803800574684417201 : Int) * (48251040914694080241 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (12619441090541233897357514709835514492162066494565352160640138866002305249241838462695932601509221595289260503814625441 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G002082F03AtanP5 * (q11EdgeS001G002082F03AtanDown ^ 2)) = N3.frac (12619441090541233897357514709835514492162066494565352160640138866002305249241838462695932601509221595289260503814625441) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12619441090541233897357514709835514492162066494565352160640138866002305249241838462695932601509221595289260503814625441 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (12619441090541233897357514709835514492162066494565352160640138866002305249241838462695932601509221595289260503814625441 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G002082F03AtanP5 * (q11EdgeS001G002082F03AtanDown ^ 2)) = q11EdgeS001G002082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082F03AtanDown ^ 2) 5 q11EdgeS001G002082F03AtanP5 q11EdgeS001G002082F03AtanP6 q11EdgeS001G002082F03AtanP5_exact hBridge19
def q11EdgeS001G002082F03AtanSeries : QI := ⟨((26495510150781258628736414654721746319691088908875098012693609700480751677783676817693633418168160705140622358590913728778263745297994527623363176937760391 : Rat) / (5005 * 2 ^ 507)), ((26495510152688528098259375354566817156984507907625181790697237603786671286549600954357426577812784600646169117435914235732392442853284909782692898022939001 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS001G002082F03AtanShifted : QI := ⟨((26495510150781258628736414654721746319691088908875098012693609700480751677783676817693633418168160705140622358590913728778263745297994527623363176937760391 : Rat) / (5005 * 2 ^ 507)), ((26495510152688528098259375354566817156984507907625181790697237603786671286549600954357426577812784600646169117435914235732392442853284909782692898022939001 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS001G002082F03AtanPositive : QI := ⟨((62323883525117745542486117607702909406994318285336471892420633612117491649579941869841255132580949462248761527210508415907757788346136978855236036619442150316578965202219 : Rat) / (95462799072265625 * 2 ^ 507)), ((62323883525154123820837105719104619773726337103917638148035562347949535578535760104226732750536883556290731542137100989133539208560841316959790297583892198782849830443733 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS001G002082F03AtanValue : QI := ⟨((1713216971579 : Rat) / 1099511627776), ((1713216971581 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_a45291fdf843350e : q11EdgeS001G002082F03AtanSeries.lo = N3.frac (26495510150781258628736414654721746319691088908875098012693609700480751677783676817693633418168160705140622358590913728778263745297994527623363176937760391) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G002082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_670b97b7a5e0bbd9 : q11EdgeS001G002082F03AtanSeries.hi = N3.frac (26495510152688528098259375354566817156984507907625181790697237603786671286549600954357426577812784600646169117435914235732392442853284909782692898022939001) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G002082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082F03AtanSeries_exact : atser q11EdgeS001G002082F03AtanRatio = q11EdgeS001G002082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G002082F03AtanRatio q11EdgeS001G002082F03AtanDown q11EdgeS001G002082F03AtanUp q11EdgeS001G002082F03AtanH0 q11EdgeS001G002082F03AtanP6 q11EdgeS001G002082F03AtanSeries
    q11EdgeS001G002082F03AtanDown_exact q11EdgeS001G002082F03AtanUp_exact q11EdgeS001G002082F03AtanH0_exact q11EdgeS001G002082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G002082F03AtanDown = N3.frac (6946296921) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G002082F03AtanUp = N3.frac (13892593843) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G002082F03AtanH0 = N3.frac (970813771631335041044708239337633039904160377057937219342862183990447094981864188582526364243143191172343820172297831373) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e1774f63559b8342
  have hBridge7 : q11EdgeS001G002082F03AtanP6 = N3.frac (12619441090541233897357514709835514492162066494565352160640138866002305249241838462695932601509221595289260503814625441) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_33c967b8ef63d260
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (6946296921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6946296921 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G002082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (6946296921 : Int) * (970813771631335041044708239337633039904160377057937219342862183990447094981864188582526364243143191172343820172297831373 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (6743560712747139742728265466254331464514139362247748345332625231980178149285917763990966238343470044202566258416210115561247102533 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G002082F03AtanDown * q11EdgeS001G002082F03AtanH0) = N3.frac (6743560712747139742728265466254331464514139362247748345332625231980178149285917763990966238343470044202566258416210115561247102533) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (6946296921 : Int) * (12619441090541233897357514709835514492162066494565352160640138866002305249241838462695932601509221595289260503814625441 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (87658384791967455244755334465142642733356241124196568946735293993924244531710720097804129989087025920464498342014441455586567161 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G002082F03AtanDown * q11EdgeS001G002082F03AtanP6) = N3.frac (87658384791967455244755334465142642733356241124196568946735293993924244531710720097804129989087025920464498342014441455586567161) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (87658384791967455244755334465142642733356241124196568946735293993924244531710720097804129989087025920464498342014441455586567161 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (87658384791967455244755334465142642733356241124196568946735293993924244531710720097804129989087025920464498342014441455586567161 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G002082F03AtanDown * q11EdgeS001G002082F03AtanP6) / (13 : Rat)) = N3.frac (87658384791967455244755334465142642733356241124196568946735293993924244531710720097804129989087025920464498342014441455586567161) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((6743560712747139742728265466254331464514139362247748345332625231980178149285917763990966238343470044202566258416210115561247102533 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (87658384791967455244755334465142642733356241124196568946735293993924244531710720097804129989087025920464498342014441455586567161 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (26495510150781258628736414654721746319691088908875098012693609700480751677783676817693633418168160705140622358590913728778263745297994527623363176937760391 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G002082F03AtanDown * q11EdgeS001G002082F03AtanH0) - ((q11EdgeS001G002082F03AtanDown * q11EdgeS001G002082F03AtanP6) / (13 : Rat))) = N3.frac (26495510150781258628736414654721746319691088908875098012693609700480751677783676817693633418168160705140622358590913728778263745297994527623363176937760391) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((6743560712747139742728265466254331464514139362247748345332625231980178149285917763990966238343470044202566258416210115561247102533 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (87658384791967455244755334465142642733356241124196568946735293993924244531710720097804129989087025920464498342014441455586567161 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (26495510150781258628736482151678036134631627370482636172528514384786417309141765803870008739836450122395097667771005325788222502961717878743283978594474361 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G002082F03AtanDown * q11EdgeS001G002082F03AtanH0) + ((q11EdgeS001G002082F03AtanDown * q11EdgeS001G002082F03AtanP6) / (13 : Rat))) = N3.frac (26495510150781258628736482151678036134631627370482636172528514384786417309141765803870008739836450122395097667771005325788222502961717878743283978594474361) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((13892593843 : Int) * 549755813888 - (6946296921 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G002082F03AtanUp - q11EdgeS001G002082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((26495510150781258628736482151678036134631627370482636172528514384786417309141765803870008739836450122395097667771005325788222502961717878743283978594474361 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (26495510152688528098259375354566817156984507907625181790697237603786671286549600954357426577812784600646169117435914235732392442853284909782692898022939001 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G002082F03AtanDown * q11EdgeS001G002082F03AtanH0) + ((q11EdgeS001G002082F03AtanDown * q11EdgeS001G002082F03AtanP6) / (13 : Rat))) + (q11EdgeS001G002082F03AtanUp - q11EdgeS001G002082F03AtanDown)) = N3.frac (26495510152688528098259375354566817156984507907625181790697237603786671286549600954357426577812784600646169117435914235732392442853284909782692898022939001) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G002082F03AtanSeries.lo = N3.frac (26495510150781258628736414654721746319691088908875098012693609700480751677783676817693633418168160705140622358590913728778263745297994527623363176937760391) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a45291fdf843350e
  have hBridge52 : q11EdgeS001G002082F03AtanSeries.hi = N3.frac (26495510152688528098259375354566817156984507907625181790697237603786671286549600954357426577812784600646169117435914235732392442853284909782692898022939001) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_670b97b7a5e0bbd9
  have hInt53 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (26495510150781258628736414654721746319691088908875098012693609700480751677783676817693633418168160705140622358590913728778263745297994527623363176937760391 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (26495510150781258628736414654721746319691088908875098012693609700480751677783676817693633418168160705140622358590913728778263745297994527623363176937760391 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G002082F03AtanDown * q11EdgeS001G002082F03AtanH0) - ((q11EdgeS001G002082F03AtanDown * q11EdgeS001G002082F03AtanP6) / (13 : Rat))) = q11EdgeS001G002082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (26495510152688528098259375354566817156984507907625181790697237603786671286549600954357426577812784600646169117435914235732392442853284909782692898022939001 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (26495510152688528098259375354566817156984507907625181790697237603786671286549600954357426577812784600646169117435914235732392442853284909782692898022939001 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G002082F03AtanDown * q11EdgeS001G002082F03AtanH0) + ((q11EdgeS001G002082F03AtanDown * q11EdgeS001G002082F03AtanP6) / (13 : Rat))) + (q11EdgeS001G002082F03AtanUp - q11EdgeS001G002082F03AtanDown)) = q11EdgeS001G002082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_18ae100414b5c273 : q11EdgeS001G002082F03AtanShifted.lo = N3.frac (26495510150781258628736414654721746319691088908875098012693609700480751677783676817693633418168160705140622358590913728778263745297994527623363176937760391) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G002082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_66832fa5d9c89c38 : q11EdgeS001G002082F03AtanShifted.hi = N3.frac (26495510152688528098259375354566817156984507907625181790697237603786671286549600954357426577812784600646169117435914235732392442853284909782692898022939001) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G002082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082F03AtanShifted_exact : atanS q11EdgeS001G002082F03AtanReduced = q11EdgeS001G002082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G002082F03AtanReduced q11EdgeS001G002082F03AtanRatio q11EdgeS001G002082F03AtanIndex q11EdgeS001G002082F03AtanSeries q11EdgeS001G002082F03AtanShifted
    q11EdgeS001G002082F03AtanIndex_exact q11EdgeS001G002082F03AtanRatio_exact q11EdgeS001G002082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G002082F03AtanSeries.lo = N3.frac (26495510150781258628736414654721746319691088908875098012693609700480751677783676817693633418168160705140622358590913728778263745297994527623363176937760391) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a45291fdf843350e
  have hBridge5 : q11EdgeS001G002082F03AtanSeries.hi = N3.frac (26495510152688528098259375354566817156984507907625181790697237603786671286549600954357426577812784600646169117435914235732392442853284909782692898022939001) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_670b97b7a5e0bbd9
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (26495510150781258628736414654721746319691088908875098012693609700480751677783676817693633418168160705140622358590913728778263745297994527623363176937760391 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (26495510150781258628736414654721746319691088908875098012693609700480751677783676817693633418168160705140622358590913728778263745297994527623363176937760391 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G002082F03AtanSeries.lo) = N3.frac (26495510150781258628736414654721746319691088908875098012693609700480751677783676817693633418168160705140622358590913728778263745297994527623363176937760391) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (26495510152688528098259375354566817156984507907625181790697237603786671286549600954357426577812784600646169117435914235732392442853284909782692898022939001 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (26495510152688528098259375354566817156984507907625181790697237603786671286549600954357426577812784600646169117435914235732392442853284909782692898022939001 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G002082F03AtanSeries.hi) = N3.frac (26495510152688528098259375354566817156984507907625181790697237603786671286549600954357426577812784600646169117435914235732392442853284909782692898022939001) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G002082F03AtanShifted.lo = N3.frac (26495510150781258628736414654721746319691088908875098012693609700480751677783676817693633418168160705140622358590913728778263745297994527623363176937760391) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_18ae100414b5c273
  have hBridge17 : q11EdgeS001G002082F03AtanShifted.hi = N3.frac (26495510152688528098259375354566817156984507907625181790697237603786671286549600954357426577812784600646169117435914235732392442853284909782692898022939001) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_66832fa5d9c89c38
  have hInt18 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (26495510150781258628736414654721746319691088908875098012693609700480751677783676817693633418168160705140622358590913728778263745297994527623363176937760391 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (26495510150781258628736414654721746319691088908875098012693609700480751677783676817693633418168160705140622358590913728778263745297994527623363176937760391 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G002082F03AtanSeries.lo) = q11EdgeS001G002082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (26495510152688528098259375354566817156984507907625181790697237603786671286549600954357426577812784600646169117435914235732392442853284909782692898022939001 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (26495510152688528098259375354566817156984507907625181790697237603786671286549600954357426577812784600646169117435914235732392442853284909782692898022939001 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G002082F03AtanSeries.hi) = q11EdgeS001G002082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G002082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_e3168263d679c796 : q11EdgeS001G002082F03AtanPositive.lo = N3.frac (62323883525117745542486117607702909406994318285336471892420633612117491649579941869841255132580949462248761527210508415907757788346136978855236036619442150316578965202219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G002082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_52d7a2517f97c0e5 : q11EdgeS001G002082F03AtanPositive.hi = N3.frac (62323883525154123820837105719104619773726337103917638148035562347949535578535760104226732750536883556290731542137100989133539208560841316959790297583892198782849830443733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G002082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082F03AtanPositive_exact : atanP q11EdgeS001G002082F03AtanMagnitude = q11EdgeS001G002082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G002082F03AtanMagnitude q11EdgeS001G002082F03AtanReduced q11EdgeS001G002082F03AtanShifted q11EdgeS001G002082F03AtanPositive
    q11EdgeS001G002082F03AtanReduced_exact q11EdgeS001G002082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G002082F03AtanMagnitude = N3.frac (7387452401463906665709) (93342237725000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (93342237725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93342237724999999999 rfl
  have hInt7 : (1 : Int) * 93342237725000000000 < (7387452401463906665709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7294110163738906665708 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G002082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G002082F03AtanShifted.lo = N3.frac (26495510150781258628736414654721746319691088908875098012693609700480751677783676817693633418168160705140622358590913728778263745297994527623363176937760391) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_18ae100414b5c273
  have hBridge24 : q11EdgeS001G002082F03AtanShifted.hi = N3.frac (26495510152688528098259375354566817156984507907625181790697237603786671286549600954357426577812784600646169117435914235732392442853284909782692898022939001) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_66832fa5d9c89c38
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (26495510152688528098259375354566817156984507907625181790697237603786671286549600954357426577812784600646169117435914235732392442853284909782692898022939001 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (62323883525117745542486117607702909406994318285336471892420633612117491649579941869841255132580949462248761527210508415907757788346136978855236036619442150316578965202219 : Int) * 100000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G002082F03AtanShifted.hi) = N3.frac (62323883525117745542486117607702909406994318285336471892420633612117491649579941869841255132580949462248761527210508415907757788346136978855236036619442150316578965202219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (26495510150781258628736414654721746319691088908875098012693609700480751677783676817693633418168160705140622358590913728778263745297994527623363176937760391 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (62323883525154123820837105719104619773726337103917638148035562347949535578535760104226732750536883556290731542137100989133539208560841316959790297583892198782849830443733 : Int) * 200000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G002082F03AtanShifted.lo) = N3.frac (62323883525154123820837105719104619773726337103917638148035562347949535578535760104226732750536883556290731542137100989133539208560841316959790297583892198782849830443733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G002082F03AtanPositive.lo = N3.frac (62323883525117745542486117607702909406994318285336471892420633612117491649579941869841255132580949462248761527210508415907757788346136978855236036619442150316578965202219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e3168263d679c796
  have hBridge46 : q11EdgeS001G002082F03AtanPositive.hi = N3.frac (62323883525154123820837105719104619773726337103917638148035562347949535578535760104226732750536883556290731542137100989133539208560841316959790297583892198782849830443733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_52d7a2517f97c0e5
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (62323883525117745542486117607702909406994318285336471892420633612117491649579941869841255132580949462248761527210508415907757788346136978855236036619442150316578965202219 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (62323883525117745542486117607702909406994318285336471892420633612117491649579941869841255132580949462248761527210508415907757788346136978855236036619442150316578965202219 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G002082F03AtanShifted.hi) = q11EdgeS001G002082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (62323883525154123820837105719104619773726337103917638148035562347949535578535760104226732750536883556290731542137100989133539208560841316959790297583892198782849830443733 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (62323883525154123820837105719104619773726337103917638148035562347949535578535760104226732750536883556290731542137100989133539208560841316959790297583892198782849830443733 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G002082F03AtanShifted.lo) = q11EdgeS001G002082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G002082F03AtanValue_exact : atanI q11EdgeS001G002082F03AtanArgument = q11EdgeS001G002082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G002082F03AtanArgument q11EdgeS001G002082F03AtanMagnitude q11EdgeS001G002082F03AtanPositive q11EdgeS001G002082F03AtanValue
    q11EdgeS001G002082F03AtanMagnitude_exact q11EdgeS001G002082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G002082F03AtanArgument = N3.frac (7387452401463906665709) (93342237725000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (93342237725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93342237724999999999 rfl
  have hInt7 : (0 : Int) * 93342237725000000000 ≤ (7387452401463906665709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7387452401463906665709 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G002082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G002082F03AtanPositive.lo = N3.frac (62323883525117745542486117607702909406994318285336471892420633612117491649579941869841255132580949462248761527210508415907757788346136978855236036619442150316578965202219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e3168263d679c796
  have hBridge10 : q11EdgeS001G002082F03AtanPositive.hi = N3.frac (62323883525154123820837105719104619773726337103917638148035562347949535578535760104226732750536883556290731542137100989133539208560841316959790297583892198782849830443733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_52d7a2517f97c0e5
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1713216971579 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (62323883525117745542486117607702909406994318285336471892420633612117491649579941869841255132580949462248761527210508415907757788346136978855236036619442150316578965202219 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 12505871748382072199075286103378033626261108884345282971245741981871996857404503246166583085279033507068064520999408251709788343666329176809239751276211749133473697234944 rfl
  have hInt13 : (62323883525117745542486117607702909406994318285336471892420633612117491649579941869841255132580949462248761527210508415907757788346136978855236036619442150316578965202219 : Int) * 1099511627776 < ((1713216971579 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 27492468077106673063170842882515847616034529397992459390482464310415966157745389691310874952052876421008565982072950526125007479117255765163195015776588250866526302765055 rfl
  have hBridge14 : (rdn q11EdgeS001G002082F03AtanPositive.lo) = N3.frac (1713216971579) 1099511627776 := root129_rdn_cert (1713216971579 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1713216971581 : Int)-1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) < (62323883525154123820837105719104619773726337103917638148035562347949535578535760104226732750536883556290731542137100989133539208560841316959790297583892198782849830443733 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 12505871968276686362147747473500081180808015089660734790446053756934240717413401082633266626609437952712251354558453983721630720789862186775973442014983023354471207927807 rfl
  have hInt17 : (62323883525154123820837105719104619773726337103917638148035562347949535578535760104226732750536883556290731542137100989133539208560841316959790297583892198782849830443733 : Int) * 1099511627776 ≤ (1713216971581 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 27492467857212058900098381512393800061487623192677007571282152535353722297736491854844191410722471975364379148513904794113165101993722755196461325037816976645528792072192 rfl
  have hBridge18 : (rup q11EdgeS001G002082F03AtanPositive.hi) = N3.frac (1713216971581) 1099511627776 := root129_rup_cert (1713216971581 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G002082F03AtanValue.lo = N3.frac (1713216971579) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G002082F03AtanValue.hi = N3.frac (1713216971581) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1713216971579 : Int) * 1099511627776 = (1713216971579 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G002082F03AtanPositive.lo) = q11EdgeS001G002082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1713216971581 : Int) * 1099511627776 = (1713216971581 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G002082F03AtanPositive.hi) = q11EdgeS001G002082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G002082F03 : EV := ⟨⟨((5162714100569 : Rat) / 1099511627776), ((161334815643 : Rat) / 34359738368)⟩, ⟨((488088727865 : Rat) / 274877906944), ((1952354911461 : Rat) / 1099511627776)⟩, ⟨((1713216971579 : Rat) / 1099511627776), ((1713216971581 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G002082F03AtU_exact : edge q11EdgeS001G002082F03U q11EdgeS001G002082Y = q11EdgeS001G002082F03 := by
  refine q11Edge082_exact q11EdgeS001G002082F03U q11EdgeS001G002082Y q11EdgeS001G002082F03LogArgument q11EdgeS001G002082F03AtanArgument q11EdgeS001G002082F03LogValue q11EdgeS001G002082F03AtanValue q11EdgeS001G002082F03
    q11EdgeS001G002082F03LogArgument_exact q11EdgeS001G002082F03AtanArgument_exact q11EdgeS001G002082F03LogValue_exact q11EdgeS001G002082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G002082F03U = N3.frac (7387452401463906665709) (1251329154416355205000) := rfl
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
  have hInt18 : (0 : Int) * 1251329154416355205000 ≤ (7387452401463906665709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7387452401463906665709 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G002082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250265830883271041 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250265830883271040 rfl
  have hInt22 : (0 : Int) * 250265830883271041 ≤ (18668447545000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18668447545000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G002082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G002082F03LogValue.lo = N3.frac (488088727865) (137438953472) := rfl
  have hBridge25 : q11EdgeS001G002082F03LogValue.hi = N3.frac (1952354911461) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (488088727865 : Int) * (274877906944 : Int) = (488088727865 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082F03LogValue.lo) = N3.frac (488088727865) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1952354911461 : Int) * (1099511627776 : Int) = (1952354911461 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082F03LogValue.hi) = N3.frac (1952354911461) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G002082F03AtanValue.lo = N3.frac (1713216971579) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G002082F03AtanValue.hi = N3.frac (1713216971581) (1099511627776) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((488088727865 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (213210820921 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082F03LogValue.lo) - (1 : Rat)) = N3.frac (213210820921) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1251329154416355205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (343962738863973092671640043520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (7387452401463906665709 : Int) * (213210820921 : Int) * (343962738863973092671640043520000 : Int) = (1575084791030932402347539810497989 : Int) * 1251329154416355205000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS001G002082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082F03LogValue.lo) - (1 : Rat))) = N3.frac (1575084791030932402347539810497989) (343962738863973092671640043520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250265830883271041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4299534235799663658395500544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (18668447545000000 : Int) * (1713216971579 : Int) * (4299534235799663658395500544 : Int) = (499735955736348708180546875 : Int) * 250265830883271041 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G002082Y * q11EdgeS001G002082F03AtanValue.lo) = N3.frac (499735955736348708180546875) (4299534235799663658395500544) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (343962738863973092671640043520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4299534235799663658395500544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (343962738863973092671640043520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((1575084791030932402347539810497989 : Int) * 4299534235799663658395500544 + (499735955736348708180546875 : Int) * 343962738863973092671640043520000) * (343962738863973092671640043520000 : Int) = (1615063667489840299001983560497989 : Int) * 343962738863973092671640043520000 * 4299534235799663658395500544 := rfl
  have hBridge57 : ((q11EdgeS001G002082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G002082Y * q11EdgeS001G002082F03AtanValue.lo)) = N3.frac (1615063667489840299001983560497989) (343962738863973092671640043520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1952354911461 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (852843283685 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082F03LogValue.hi) - (1 : Rat)) = N3.frac (852843283685) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1251329154416355205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (275170191091178474137312034816000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (7387452401463906665709 : Int) * (852843283685 : Int) * (275170191091178474137312034816000 : Int) = (1260067832826223412358324629731533 : Int) * 1251329154416355205000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G002082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082F03LogValue.hi) - (1 : Rat))) = N3.frac (1260067832826223412358324629731533) (275170191091178474137312034816000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250265830883271041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4299534235799663658395500544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (18668447545000000 : Int) * (1713216971581 : Int) * (4299534235799663658395500544 : Int) = (499735955736932097166328125 : Int) * 250265830883271041 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G002082Y * q11EdgeS001G002082F03AtanValue.hi) = N3.frac (499735955736932097166328125) (4299534235799663658395500544) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (275170191091178474137312034816000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4299534235799663658395500544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (275170191091178474137312034816000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((1260067832826223412358324629731533 : Int) * 4299534235799663658395500544 + (499735955736932097166328125 : Int) * 275170191091178474137312034816000) * (275170191091178474137312034816000 : Int) = (1292050933993387066576969629731533 : Int) * 275170191091178474137312034816000 * 4299534235799663658395500544 := rfl
  have hBridge77 : ((q11EdgeS001G002082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G002082Y * q11EdgeS001G002082F03AtanValue.hi)) = N3.frac (1292050933993387066576969629731533) (275170191091178474137312034816000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (343962738863973092671640043520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5162714100569 : Int) * 343962738863973092671640043520000 ≤ (1615063667489840299001983560497989 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 264053127870080320455241801662464 rfl
  have hInt80 : (1615063667489840299001983560497989 : Int) * 1099511627776 < ((5162714100569 : Int)+1) * 343962738863973092671640043520000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79909610993892772216398241857535 rfl
  have hBridge81 : (rdn ((q11EdgeS001G002082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G002082Y * q11EdgeS001G002082F03AtanValue.lo))) = N3.frac (5162714100569) 1099511627776 := root129_rdn_cert (5162714100569 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (275170191091178474137312034816000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5162714100576 : Int)-1) * 275170191091178474137312034816000 < (1292050933993387066576969629731533 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 225791669055761106225329086660607 rfl
  have hInt84 : (1292050933993387066576969629731533 : Int) * 1099511627776 ≤ (5162714100576 : Int) * 275170191091178474137312034816000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49378522035417367911982948155392 rfl
  have hBridge85 : (rup ((q11EdgeS001G002082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G002082Y * q11EdgeS001G002082F03AtanValue.hi))) = N3.frac (5162714100576) 1099511627776 := root129_rup_cert (5162714100576 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G002082F03.g.lo = N3.frac (5162714100569) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5162714100569 : Int) * 1099511627776 = (5162714100569 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G002082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G002082Y * q11EdgeS001G002082F03AtanValue.lo))) = q11EdgeS001G002082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G002082F03.g.hi = N3.frac (161334815643) (34359738368) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5162714100576 : Int) * 34359738368 = (161334815643 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G002082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G002082Y * q11EdgeS001G002082F03AtanValue.hi))) = q11EdgeS001G002082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G002082F03.l.lo = N3.frac (488088727865) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (488088727865 : Int) * 274877906944 = (488088727865 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082F03LogValue.lo) = q11EdgeS001G002082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G002082F03.l.hi = N3.frac (1952354911461) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1952354911461 : Int) * 1099511627776 = (1952354911461 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082F03LogValue.hi) = q11EdgeS001G002082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G002082F03.a.lo = N3.frac (1713216971579) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1713216971579 : Int) * 1099511627776 = (1713216971579 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G002082F03AtanValue.lo = q11EdgeS001G002082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G002082F03.a.hi = N3.frac (1713216971581) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1713216971581 : Int) * 1099511627776 = (1713216971581 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G002082F03AtanValue.hi = q11EdgeS001G002082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G002082F03_exact : edge (q11EdgeS001G002082X + frequencyEdge 3) q11EdgeS001G002082Y = q11EdgeS001G002082F03 := by
  rw [q11EdgeS001G002082F03U_exact]
  exact q11EdgeS001G002082F03AtU_exact

end Li2Lean.P0.Q11Data
end
