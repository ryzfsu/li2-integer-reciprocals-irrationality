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
def q11EdgeS001G002082F01U : Rat := ((4884794092631196255709 : Rat) / 1251329154416355205000)
def q11EdgeS001G002082F01LogArgument : Rat := ((23869926100748142359133722655677061315092681 : Rat) / 1565824652692350529045644796730592025000000)
def q11EdgeS001G002082F01AtanArgument : Rat := ((4884794092631196255709 : Rat) / 93342237725000000000)
theorem q11EdgeS001G002082F01U_exact : q11EdgeS001G002082X + frequencyEdge 1 = q11EdgeS001G002082F01U := by
  have hBridge1 : q11EdgeS001G002082X = N3.frac (3007800361006663448209) (1251329154416355205000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1251329154416355205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1251329154416355205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007800361006663448209 : Int) * 2 + (3 : Int) * 1251329154416355205000) * (1251329154416355205000 : Int) = (4884794092631196255709 : Int) * 1251329154416355205000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G002082X + frequencyEdge 1) = N3.frac (4884794092631196255709) (1251329154416355205000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G002082F01U = N3.frac (4884794092631196255709) (1251329154416355205000) := rfl
  have hInt9 : (1251329154416355205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1251329154416355205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4884794092631196255709 : Int) * 1251329154416355205000 = (4884794092631196255709 : Int) * 1251329154416355205000 := rfl
  have hBridge12 : (q11EdgeS001G002082X + frequencyEdge 1) = q11EdgeS001G002082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G002082F01LogArgument_exact : q11EdgeS001G002082F01U ^ 2 + q11EdgeS001G002082Y ^ 2 = q11EdgeS001G002082F01LogArgument := by
  have hBridge1 : q11EdgeS001G002082F01U = N3.frac (4884794092631196255709) (1251329154416355205000) := rfl
  have hInt2 : (1251329154416355205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1251329154416355205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1565824652692350529045644796730592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4884794092631196255709 : Int) * (4884794092631196255709 : Int) * (1565824652692350529045644796730592025000000 : Int) = (23861213327404631945958097655677061315092681 : Int) * 1251329154416355205000 * 1251329154416355205000 := rfl
  have hBridge6 : (q11EdgeS001G002082F01U * q11EdgeS001G002082F01U) = N3.frac (23861213327404631945958097655677061315092681) (1565824652692350529045644796730592025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082F01U ^ 2) = (q11EdgeS001G002082F01U * q11EdgeS001G002082F01U) := pow_two q11EdgeS001G002082F01U
  have hBridge8 : (q11EdgeS001G002082F01U ^ 2) = N3.frac (23861213327404631945958097655677061315092681) (1565824652692350529045644796730592025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((23861213327404631945958097655677061315092681 : Int) * 62632986107694021161825791869223681 + (348510933740416527025000000000000 : Int) * 1565824652692350529045644796730592025000000) * (1565824652692350529045644796730592025000000 : Int) = (23869926100748142359133722655677061315092681 : Int) * 1565824652692350529045644796730592025000000 * 62632986107694021161825791869223681 := rfl
  have hBridge21 : ((q11EdgeS001G002082F01U ^ 2) + (q11EdgeS001G002082Y ^ 2)) = N3.frac (23869926100748142359133722655677061315092681) (1565824652692350529045644796730592025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G002082F01LogArgument = N3.frac (23869926100748142359133722655677061315092681) (1565824652692350529045644796730592025000000) := rfl
  have hInt23 : (1565824652692350529045644796730592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1565824652692350529045644796730592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (23869926100748142359133722655677061315092681 : Int) * 1565824652692350529045644796730592025000000 = (23869926100748142359133722655677061315092681 : Int) * 1565824652692350529045644796730592025000000 := rfl
  have hBridge26 : ((q11EdgeS001G002082F01U ^ 2) + (q11EdgeS001G002082Y ^ 2)) = q11EdgeS001G002082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G002082F01AtanArgument_exact : q11EdgeS001G002082F01U / q11EdgeS001G002082Y = q11EdgeS001G002082F01AtanArgument := by
  have hBridge1 : q11EdgeS001G002082F01U = N3.frac (4884794092631196255709) (1251329154416355205000) := rfl
  have hBridge2 : q11EdgeS001G002082Y = N3.frac (18668447545000000) (250265830883271041) := rfl
  have hInt3 : (1251329154416355205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250265830883271041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (93342237725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (18668447545000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (4884794092631196255709 : Int) * 250265830883271041 * (93342237725000000000 : Int) = (4884794092631196255709 : Int) * 1251329154416355205000 * (18668447545000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G002082F01U / q11EdgeS001G002082Y) = N3.frac (4884794092631196255709) (93342237725000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G002082F01AtanArgument = N3.frac (4884794092631196255709) (93342237725000000000) := rfl
  have hInt10 : (93342237725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (93342237725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4884794092631196255709 : Int) * 93342237725000000000 = (4884794092631196255709 : Int) * 93342237725000000000 := rfl
  have hBridge13 : (q11EdgeS001G002082F01U / q11EdgeS001G002082Y) = q11EdgeS001G002082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G002082F01LogK : Int := 4
def q11EdgeS001G002082F01LogDown : Rat := ((1047581431643 : Rat) / 1099511627776)
def q11EdgeS001G002082F01LogUp : Rat := ((261895357911 : Rat) / 274877906944)
def q11EdgeS001G002082F01LogY : Rat := ((-51930196133 : Rat) / 2147093059419)
theorem q11EdgeS001G002082F01LogK_exact : logRed q11EdgeS001G002082F01LogArgument = q11EdgeS001G002082F01LogK := by
  have hBridge1 : q11EdgeS001G002082F01LogArgument = N3.frac (23869926100748142359133722655677061315092681) (1565824652692350529045644796730592025000000) := rfl
  have hInt2 : (1565824652692350529045644796730592025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (229109755903221834750176390420716289617721 : Int) * 23869926100748142359133722655677061315092681 + (-3492621560764795185587216398571874313555887 : Int) * 1565824652692350529045644796730592025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G002082F01LogArgument.num = (23869926100748142359133722655677061315092681 : Int) ∧ q11EdgeS001G002082F01LogArgument.den = (1565824652692350529045644796730592025000000 : Nat) := N3.canonical hInt2 (229109755903221834750176390420716289617721) (-3492621560764795185587216398571874313555887) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 23869926100748142359133722655677061315092681 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (23869926100748142359133722655677061315092681 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 23869926100748142359133722655677061315092681 = 144 := N3.log2 hInt5 hInt6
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
  have hInt21 : (23869926100748142359133722655677061315092681 : Int) * 1 * (25053194443077608464730316747689472400000000 : Int) = (23869926100748142359133722655677061315092681 : Int) * 1565824652692350529045644796730592025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS001G002082F01LogArgument / pow2z (4 : Int)) = N3.frac (23869926100748142359133722655677061315092681) (25053194443077608464730316747689472400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (25053194443077608464730316747689472400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25053194443077608464730316747689472399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (23869926100748142359133722655677061315092681 : Int) * 3 ≤ (4 : Int) * 25053194443077608464730316747689472400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28602999470066006781520099023726705654721957 rfl
  have hBridge42 : (q11EdgeS001G002082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (25053194443077608464730316747689472400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25053194443077608464730316747689472399999999 rfl
  have hInt45 : (2 : Int) * 25053194443077608464730316747689472400000000 ≤ (23869926100748142359133722655677061315092681 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21503389416089210147940534471652239145278043 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G002082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 140 = 4 := rfl
  have he : (Nat.log2 q11EdgeS001G002082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G002082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 23869926100748142359133722655677061315092681 : Int) - (Nat.log2 1565824652692350529045644796730592025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G002082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS001G002082F01LogDown_exact : rdn (q11EdgeS001G002082F01LogArgument / pow2z q11EdgeS001G002082F01LogK) = q11EdgeS001G002082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G002082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS001G002082F01LogK]
  have hBridge8 : pow2z q11EdgeS001G002082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082F01LogArgument = N3.frac (23869926100748142359133722655677061315092681) (1565824652692350529045644796730592025000000) := rfl
  have hInt10 : (1565824652692350529045644796730592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25053194443077608464730316747689472400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23869926100748142359133722655677061315092681 : Int) * 1 * (25053194443077608464730316747689472400000000 : Int) = (23869926100748142359133722655677061315092681 : Int) * 1565824652692350529045644796730592025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS001G002082F01LogArgument / pow2z q11EdgeS001G002082F01LogK) = N3.frac (23869926100748142359133722655677061315092681) (25053194443077608464730316747689472400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25053194443077608464730316747689472400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1047581431643 : Int) * 25053194443077608464730316747689472400000000 ≤ (23869926100748142359133722655677061315092681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16725430260495687948618144750377769413907456 rfl
  have hInt18 : (23869926100748142359133722655677061315092681 : Int) * 1099511627776 < ((1047581431643 : Int)+1) * 25053194443077608464730316747689472400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8327764182581920516112171997311702986092543 rfl
  have hBridge19 : (rdn (q11EdgeS001G002082F01LogArgument / pow2z q11EdgeS001G002082F01LogK)) = N3.frac (1047581431643) 1099511627776 := root129_rdn_cert (1047581431643 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G002082F01LogDown = N3.frac (1047581431643) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1047581431643 : Int) * 1099511627776 = (1047581431643 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G002082F01LogArgument / pow2z q11EdgeS001G002082F01LogK)) = q11EdgeS001G002082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G002082F01LogUp_exact : rup (q11EdgeS001G002082F01LogArgument / pow2z q11EdgeS001G002082F01LogK) = q11EdgeS001G002082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G002082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS001G002082F01LogK]
  have hBridge8 : pow2z q11EdgeS001G002082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082F01LogArgument = N3.frac (23869926100748142359133722655677061315092681) (1565824652692350529045644796730592025000000) := rfl
  have hInt10 : (1565824652692350529045644796730592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25053194443077608464730316747689472400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23869926100748142359133722655677061315092681 : Int) * 1 * (25053194443077608464730316747689472400000000 : Int) = (23869926100748142359133722655677061315092681 : Int) * 1565824652692350529045644796730592025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS001G002082F01LogArgument / pow2z q11EdgeS001G002082F01LogK) = N3.frac (23869926100748142359133722655677061315092681) (25053194443077608464730316747689472400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25053194443077608464730316747689472400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1047581431644 : Int)-1) * 25053194443077608464730316747689472400000000 < (23869926100748142359133722655677061315092681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16725430260495687948618144750377769413907455 rfl
  have hInt18 : (23869926100748142359133722655677061315092681 : Int) * 1099511627776 ≤ (1047581431644 : Int) * 25053194443077608464730316747689472400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8327764182581920516112171997311702986092544 rfl
  have hBridge19 : (rup (q11EdgeS001G002082F01LogArgument / pow2z q11EdgeS001G002082F01LogK)) = N3.frac (1047581431644) 1099511627776 := root129_rup_cert (1047581431644 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G002082F01LogUp = N3.frac (261895357911) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1047581431644 : Int) * 274877906944 = (261895357911 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G002082F01LogArgument / pow2z q11EdgeS001G002082F01LogK)) = q11EdgeS001G002082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G002082F01LogY_exact : logCoordinate q11EdgeS001G002082F01LogDown = q11EdgeS001G002082F01LogY := by
  have hBridge1 : q11EdgeS001G002082F01LogDown = N3.frac (1047581431643) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1047581431643 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-51930196133 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G002082F01LogDown - (1 : Rat)) = N3.frac (-51930196133) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1047581431643 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2147093059419 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G002082F01LogDown + (1 : Rat)) = N3.frac (2147093059419) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2147093059419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2147093059419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-51930196133 : Int) * 1099511627776 * (2147093059419 : Int) = (-51930196133 : Int) * 1099511627776 * (2147093059419 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G002082F01LogDown - (1 : Rat)) / (q11EdgeS001G002082F01LogDown + (1 : Rat))) = N3.frac (-51930196133) (2147093059419) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G002082F01LogDown = ((q11EdgeS001G002082F01LogDown - (1 : Rat)) / (q11EdgeS001G002082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G002082F01LogDown = N3.frac (-51930196133) (2147093059419) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G002082F01LogY = N3.frac (-51930196133) (2147093059419) := rfl
  have hInt23 : (2147093059419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2147093059419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-51930196133 : Int) * 2147093059419 = (-51930196133 : Int) * 2147093059419 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G002082F01LogDown = q11EdgeS001G002082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G002082F01LogH0 : Rat := ((114539709031363513932860031249186567357300160529315059961127337643376276260305327228510790081413723407615601370024878114515956 : Rat) / 114517371212080942063648616987304149308556273913398633548601770799553606508791272814002821999821478015301581793046585865109055)
def q11EdgeS001G002082F01LogH1 : Rat := ((8283251491217198789492936632343809402268514820991307795387527041596288963441260655316054664499653309 : Rat) / 24841031981561325759869053753117948056088366054407573157689740474669335621414192190001484510172871255)
def q11EdgeS001G002082F01LogH2 : Rat := ((1078150537733028783578026833453775307606948379871326555482446828670540774816 : Rat) / 5388500132142873087190344982255474590228787010207819659206369939786927121455)
def q11EdgeS001G002082F01LogH3 : Rat := ((33411483791004394745905048055611120401886273306945 : Rat) / 233773972801582248063907255350206692182679885475931)
def q11EdgeS001G002082F01LogH4 : Rat := ((5637151707921262527130708 : Rat) / 50710094663857656110793171)
def q11EdgeS001G002082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G002082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G002082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G002082F01LogP1 : Rat := ((2696745270411848153689 : Rat) / 4610008605805241464617561)
def q11EdgeS001G002082F01LogP2 : Rat := ((7272435053488672021007706503757038164308721 : Rat) / 21252179345598386187627932304564244743879989588721)
def q11EdgeS001G002082F01LogP3 : Rat := ((19611904834872912220836346677683526043621759686309326560851021769 : Rat) / 97972729675324965221642636041008628913250672912869448349206726177944129481)
def q11EdgeS001G002082F01LogP4 : Rat := ((52888311607210783879232394666233277429686683483648328761332108084845244054151796655841 : Rat) / 451655126937478650179437340965780873747061200989228602867086190448533374934803494363663354730415841)
def q11EdgeS001G002082F01LogP5 : Rat := ((142626304186813732806470481066650086518951667968103529041017616199060275635927185018636057209720280407547449 : Rat) / 2082134022037835310248156672496439078337386798425429700883668559991883754705295869345505854542208691187301487146301561183801)
def q11EdgeS001G002082F01LogP6 : Rat := ((384626811252111510363718021607208211545053145436636056372162293049839474747389870680901690637330925430993129941304007331311889361 : Rat) / 9598655760034301065252646482995578477288185255005412817051769001321596995797178739087594765341945480580266639795874580239642741624291628750893329361)
theorem q11EdgeS001G002082F01LogH6_exact : hsum (q11EdgeS001G002082F01LogY ^ 2) 6 0 = q11EdgeS001G002082F01LogH6 := by
  have hBridge1 : q11EdgeS001G002082F01LogY = N3.frac (-51930196133) (2147093059419) := rfl
  have hInt2 : (2147093059419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2147093059419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4610008605805241464617561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51930196133 : Int) * (-51930196133 : Int) * (4610008605805241464617561 : Int) = (2696745270411848153689 : Int) * 2147093059419 * 2147093059419 := rfl
  have hBridge6 : (q11EdgeS001G002082F01LogY * q11EdgeS001G002082F01LogY) = N3.frac (2696745270411848153689) (4610008605805241464617561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082F01LogY ^ 2) = (q11EdgeS001G002082F01LogY * q11EdgeS001G002082F01LogY) := pow_two q11EdgeS001G002082F01LogY
  have hBridge8 : (q11EdgeS001G002082F01LogY ^ 2) = N3.frac (2696745270411848153689) (4610008605805241464617561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G002082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G002082F01LogH5_exact : hsum (q11EdgeS001G002082F01LogY ^ 2) 5 1 = q11EdgeS001G002082F01LogH5 := by
  have hBridge1 : q11EdgeS001G002082F01LogY = N3.frac (-51930196133) (2147093059419) := rfl
  have hInt2 : (2147093059419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2147093059419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4610008605805241464617561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51930196133 : Int) * (-51930196133 : Int) * (4610008605805241464617561 : Int) = (2696745270411848153689 : Int) * 2147093059419 * 2147093059419 := rfl
  have hBridge6 : (q11EdgeS001G002082F01LogY * q11EdgeS001G002082F01LogY) = N3.frac (2696745270411848153689) (4610008605805241464617561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082F01LogY ^ 2) = (q11EdgeS001G002082F01LogY * q11EdgeS001G002082F01LogY) := pow_two q11EdgeS001G002082F01LogY
  have hBridge8 : (q11EdgeS001G002082F01LogY ^ 2) = N3.frac (2696745270411848153689) (4610008605805241464617561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G002082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4610008605805241464617561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2696745270411848153689 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4610008605805241464617561 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G002082F01LogY ^ 2) * q11EdgeS001G002082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G002082F01LogY ^ 2) * q11EdgeS001G002082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G002082F01LogY ^ 2) * q11EdgeS001G002082F01LogH6)) = q11EdgeS001G002082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G002082F01LogY ^ 2) 5 0 q11EdgeS001G002082F01LogH6 q11EdgeS001G002082F01LogH5 q11EdgeS001G002082F01LogH6_exact hBridge32
theorem q11EdgeS001G002082F01LogH4_exact : hsum (q11EdgeS001G002082F01LogY ^ 2) 4 2 = q11EdgeS001G002082F01LogH4 := by
  have hBridge1 : q11EdgeS001G002082F01LogY = N3.frac (-51930196133) (2147093059419) := rfl
  have hInt2 : (2147093059419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2147093059419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4610008605805241464617561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51930196133 : Int) * (-51930196133 : Int) * (4610008605805241464617561 : Int) = (2696745270411848153689 : Int) * 2147093059419 * 2147093059419 := rfl
  have hBridge6 : (q11EdgeS001G002082F01LogY * q11EdgeS001G002082F01LogY) = N3.frac (2696745270411848153689) (4610008605805241464617561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082F01LogY ^ 2) = (q11EdgeS001G002082F01LogY * q11EdgeS001G002082F01LogY) := pow_two q11EdgeS001G002082F01LogY
  have hBridge8 : (q11EdgeS001G002082F01LogY ^ 2) = N3.frac (2696745270411848153689) (4610008605805241464617561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082F01LogH4 = N3.frac (5637151707921262527130708) (50710094663857656110793171) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G002082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4610008605805241464617561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (50710094663857656110793171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2696745270411848153689 : Int) * (1 : Int) * (50710094663857656110793171 : Int) = (2696745270411848153689 : Int) * 4610008605805241464617561 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G002082F01LogY ^ 2) * q11EdgeS001G002082F01LogH5) = N3.frac (2696745270411848153689) (50710094663857656110793171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (50710094663857656110793171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (50710094663857656110793171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 50710094663857656110793171 + (2696745270411848153689 : Int) * 9) * (50710094663857656110793171 : Int) = (5637151707921262527130708 : Int) * 9 * 50710094663857656110793171 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G002082F01LogY ^ 2) * q11EdgeS001G002082F01LogH5)) = N3.frac (5637151707921262527130708) (50710094663857656110793171) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (50710094663857656110793171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (50710094663857656110793171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5637151707921262527130708 : Int) * 50710094663857656110793171 = (5637151707921262527130708 : Int) * 50710094663857656110793171 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G002082F01LogY ^ 2) * q11EdgeS001G002082F01LogH5)) = q11EdgeS001G002082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G002082F01LogY ^ 2) 4 1 q11EdgeS001G002082F01LogH5 q11EdgeS001G002082F01LogH4 q11EdgeS001G002082F01LogH5_exact hBridge32
theorem q11EdgeS001G002082F01LogH3_exact : hsum (q11EdgeS001G002082F01LogY ^ 2) 3 3 = q11EdgeS001G002082F01LogH3 := by
  have hBridge1 : q11EdgeS001G002082F01LogY = N3.frac (-51930196133) (2147093059419) := rfl
  have hInt2 : (2147093059419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2147093059419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4610008605805241464617561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51930196133 : Int) * (-51930196133 : Int) * (4610008605805241464617561 : Int) = (2696745270411848153689 : Int) * 2147093059419 * 2147093059419 := rfl
  have hBridge6 : (q11EdgeS001G002082F01LogY * q11EdgeS001G002082F01LogY) = N3.frac (2696745270411848153689) (4610008605805241464617561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082F01LogY ^ 2) = (q11EdgeS001G002082F01LogY * q11EdgeS001G002082F01LogY) := pow_two q11EdgeS001G002082F01LogY
  have hBridge8 : (q11EdgeS001G002082F01LogY ^ 2) = N3.frac (2696745270411848153689) (4610008605805241464617561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082F01LogH3 = N3.frac (33411483791004394745905048055611120401886273306945) (233773972801582248063907255350206692182679885475931) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G002082F01LogH4 = N3.frac (5637151707921262527130708) (50710094663857656110793171) := rfl
  have hInt19 : (4610008605805241464617561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (50710094663857656110793171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (233773972801582248063907255350206692182679885475931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2696745270411848153689 : Int) * (5637151707921262527130708 : Int) * (233773972801582248063907255350206692182679885475931 : Int) = (15201962206930736775440148438735804360575381812 : Int) * 4610008605805241464617561 * 50710094663857656110793171 := rfl
  have hBridge23 : ((q11EdgeS001G002082F01LogY ^ 2) * q11EdgeS001G002082F01LogH4) = N3.frac (15201962206930736775440148438735804360575381812) (233773972801582248063907255350206692182679885475931) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (233773972801582248063907255350206692182679885475931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (233773972801582248063907255350206692182679885475931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 233773972801582248063907255350206692182679885475931 + (15201962206930736775440148438735804360575381812 : Int) * 7) * (233773972801582248063907255350206692182679885475931 : Int) = (33411483791004394745905048055611120401886273306945 : Int) * 7 * 233773972801582248063907255350206692182679885475931 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G002082F01LogY ^ 2) * q11EdgeS001G002082F01LogH4)) = N3.frac (33411483791004394745905048055611120401886273306945) (233773972801582248063907255350206692182679885475931) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (233773972801582248063907255350206692182679885475931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (233773972801582248063907255350206692182679885475931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (33411483791004394745905048055611120401886273306945 : Int) * 233773972801582248063907255350206692182679885475931 = (33411483791004394745905048055611120401886273306945 : Int) * 233773972801582248063907255350206692182679885475931 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G002082F01LogY ^ 2) * q11EdgeS001G002082F01LogH4)) = q11EdgeS001G002082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G002082F01LogY ^ 2) 3 2 q11EdgeS001G002082F01LogH4 q11EdgeS001G002082F01LogH3 q11EdgeS001G002082F01LogH4_exact hBridge32
theorem q11EdgeS001G002082F01LogH2_exact : hsum (q11EdgeS001G002082F01LogY ^ 2) 2 4 = q11EdgeS001G002082F01LogH2 := by
  have hBridge1 : q11EdgeS001G002082F01LogY = N3.frac (-51930196133) (2147093059419) := rfl
  have hInt2 : (2147093059419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2147093059419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4610008605805241464617561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51930196133 : Int) * (-51930196133 : Int) * (4610008605805241464617561 : Int) = (2696745270411848153689 : Int) * 2147093059419 * 2147093059419 := rfl
  have hBridge6 : (q11EdgeS001G002082F01LogY * q11EdgeS001G002082F01LogY) = N3.frac (2696745270411848153689) (4610008605805241464617561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082F01LogY ^ 2) = (q11EdgeS001G002082F01LogY * q11EdgeS001G002082F01LogY) := pow_two q11EdgeS001G002082F01LogY
  have hBridge8 : (q11EdgeS001G002082F01LogY ^ 2) = N3.frac (2696745270411848153689) (4610008605805241464617561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082F01LogH2 = N3.frac (1078150537733028783578026833453775307606948379871326555482446828670540774816) (5388500132142873087190344982255474590228787010207819659206369939786927121455) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G002082F01LogH3 = N3.frac (33411483791004394745905048055611120401886273306945) (233773972801582248063907255350206692182679885475931) := rfl
  have hInt19 : (4610008605805241464617561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (233773972801582248063907255350206692182679885475931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1077700026428574617438068996451094918045757402041563931841273987957385424291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2696745270411848153689 : Int) * (33411483791004394745905048055611120401886273306945 : Int) * (1077700026428574617438068996451094918045757402041563931841273987957385424291 : Int) = (90102260890833227991567400536077912238195565952524728234568142631070105 : Int) * 4610008605805241464617561 * 233773972801582248063907255350206692182679885475931 := rfl
  have hBridge23 : ((q11EdgeS001G002082F01LogY ^ 2) * q11EdgeS001G002082F01LogH3) = N3.frac (90102260890833227991567400536077912238195565952524728234568142631070105) (1077700026428574617438068996451094918045757402041563931841273987957385424291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1077700026428574617438068996451094918045757402041563931841273987957385424291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5388500132142873087190344982255474590228787010207819659206369939786927121455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1077700026428574617438068996451094918045757402041563931841273987957385424291 + (90102260890833227991567400536077912238195565952524728234568142631070105 : Int) * 5) * (5388500132142873087190344982255474590228787010207819659206369939786927121455 : Int) = (1078150537733028783578026833453775307606948379871326555482446828670540774816 : Int) * 5 * 1077700026428574617438068996451094918045757402041563931841273987957385424291 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G002082F01LogY ^ 2) * q11EdgeS001G002082F01LogH3)) = N3.frac (1078150537733028783578026833453775307606948379871326555482446828670540774816) (5388500132142873087190344982255474590228787010207819659206369939786927121455) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5388500132142873087190344982255474590228787010207819659206369939786927121455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5388500132142873087190344982255474590228787010207819659206369939786927121455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1078150537733028783578026833453775307606948379871326555482446828670540774816 : Int) * 5388500132142873087190344982255474590228787010207819659206369939786927121455 = (1078150537733028783578026833453775307606948379871326555482446828670540774816 : Int) * 5388500132142873087190344982255474590228787010207819659206369939786927121455 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G002082F01LogY ^ 2) * q11EdgeS001G002082F01LogH3)) = q11EdgeS001G002082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G002082F01LogY ^ 2) 2 3 q11EdgeS001G002082F01LogH3 q11EdgeS001G002082F01LogH2 q11EdgeS001G002082F01LogH3_exact hBridge32
theorem q11EdgeS001G002082F01LogH1_exact : hsum (q11EdgeS001G002082F01LogY ^ 2) 1 5 = q11EdgeS001G002082F01LogH1 := by
  have hBridge1 : q11EdgeS001G002082F01LogY = N3.frac (-51930196133) (2147093059419) := rfl
  have hInt2 : (2147093059419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2147093059419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4610008605805241464617561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51930196133 : Int) * (-51930196133 : Int) * (4610008605805241464617561 : Int) = (2696745270411848153689 : Int) * 2147093059419 * 2147093059419 := rfl
  have hBridge6 : (q11EdgeS001G002082F01LogY * q11EdgeS001G002082F01LogY) = N3.frac (2696745270411848153689) (4610008605805241464617561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082F01LogY ^ 2) = (q11EdgeS001G002082F01LogY * q11EdgeS001G002082F01LogY) := pow_two q11EdgeS001G002082F01LogY
  have hBridge8 : (q11EdgeS001G002082F01LogY ^ 2) = N3.frac (2696745270411848153689) (4610008605805241464617561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082F01LogH1 = N3.frac (8283251491217198789492936632343809402268514820991307795387527041596288963441260655316054664499653309) (24841031981561325759869053753117948056088366054407573157689740474669335621414192190001484510172871255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G002082F01LogH2 = N3.frac (1078150537733028783578026833453775307606948379871326555482446828670540774816) (5388500132142873087190344982255474590228787010207819659206369939786927121455) := rfl
  have hInt19 : (4610008605805241464617561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5388500132142873087190344982255474590228787010207819659206369939786927121455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (24841031981561325759869053753117948056088366054407573157689740474669335621414192190001484510172871255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2696745270411848153689 : Int) * (1078150537733028783578026833453775307606948379871326555482446828670540774816 : Int) * (24841031981561325759869053753117948056088366054407573157689740474669335621414192190001484510172871255 : Int) = (2907497363423536203252047971160050239059469522116742824280216706510422969863258648893161108696224 : Int) * 4610008605805241464617561 * 5388500132142873087190344982255474590228787010207819659206369939786927121455 := rfl
  have hBridge23 : ((q11EdgeS001G002082F01LogY ^ 2) * q11EdgeS001G002082F01LogH2) = N3.frac (2907497363423536203252047971160050239059469522116742824280216706510422969863258648893161108696224) (24841031981561325759869053753117948056088366054407573157689740474669335621414192190001484510172871255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (24841031981561325759869053753117948056088366054407573157689740474669335621414192190001484510172871255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (24841031981561325759869053753117948056088366054407573157689740474669335621414192190001484510172871255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 24841031981561325759869053753117948056088366054407573157689740474669335621414192190001484510172871255 + (2907497363423536203252047971160050239059469522116742824280216706510422969863258648893161108696224 : Int) * 3) * (24841031981561325759869053753117948056088366054407573157689740474669335621414192190001484510172871255 : Int) = (8283251491217198789492936632343809402268514820991307795387527041596288963441260655316054664499653309 : Int) * 3 * 24841031981561325759869053753117948056088366054407573157689740474669335621414192190001484510172871255 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G002082F01LogY ^ 2) * q11EdgeS001G002082F01LogH2)) = N3.frac (8283251491217198789492936632343809402268514820991307795387527041596288963441260655316054664499653309) (24841031981561325759869053753117948056088366054407573157689740474669335621414192190001484510172871255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (24841031981561325759869053753117948056088366054407573157689740474669335621414192190001484510172871255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24841031981561325759869053753117948056088366054407573157689740474669335621414192190001484510172871255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8283251491217198789492936632343809402268514820991307795387527041596288963441260655316054664499653309 : Int) * 24841031981561325759869053753117948056088366054407573157689740474669335621414192190001484510172871255 = (8283251491217198789492936632343809402268514820991307795387527041596288963441260655316054664499653309 : Int) * 24841031981561325759869053753117948056088366054407573157689740474669335621414192190001484510172871255 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G002082F01LogY ^ 2) * q11EdgeS001G002082F01LogH2)) = q11EdgeS001G002082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G002082F01LogY ^ 2) 1 4 q11EdgeS001G002082F01LogH2 q11EdgeS001G002082F01LogH1 q11EdgeS001G002082F01LogH2_exact hBridge32
theorem q11EdgeS001G002082F01LogH0_exact : hsum (q11EdgeS001G002082F01LogY ^ 2) 0 6 = q11EdgeS001G002082F01LogH0 := by
  have hBridge1 : q11EdgeS001G002082F01LogY = N3.frac (-51930196133) (2147093059419) := rfl
  have hInt2 : (2147093059419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2147093059419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4610008605805241464617561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51930196133 : Int) * (-51930196133 : Int) * (4610008605805241464617561 : Int) = (2696745270411848153689 : Int) * 2147093059419 * 2147093059419 := rfl
  have hBridge6 : (q11EdgeS001G002082F01LogY * q11EdgeS001G002082F01LogY) = N3.frac (2696745270411848153689) (4610008605805241464617561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082F01LogY ^ 2) = (q11EdgeS001G002082F01LogY * q11EdgeS001G002082F01LogY) := pow_two q11EdgeS001G002082F01LogY
  have hBridge8 : (q11EdgeS001G002082F01LogY ^ 2) = N3.frac (2696745270411848153689) (4610008605805241464617561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082F01LogH0 = N3.frac (114539709031363513932860031249186567357300160529315059961127337643376276260305327228510790081413723407615601370024878114515956) (114517371212080942063648616987304149308556273913398633548601770799553606508791272814002821999821478015301581793046585865109055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G002082F01LogH1 = N3.frac (8283251491217198789492936632343809402268514820991307795387527041596288963441260655316054664499653309) (24841031981561325759869053753117948056088366054407573157689740474669335621414192190001484510172871255) := rfl
  have hInt19 : (4610008605805241464617561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (24841031981561325759869053753117948056088366054407573157689740474669335621414192190001484510172871255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (114517371212080942063648616987304149308556273913398633548601770799553606508791272814002821999821478015301581793046585865109055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2696745270411848153689 : Int) * (8283251491217198789492936632343809402268514820991307795387527041596288963441260655316054664499653309 : Int) * (114517371212080942063648616987304149308556273913398633548601770799553606508791272814002821999821478015301581793046585865109055 : Int) = (22337819282571869211414261882418048743886615916426412525566843822669751514054414507968081592245392314019576978292249406901 : Int) * 4610008605805241464617561 * 24841031981561325759869053753117948056088366054407573157689740474669335621414192190001484510172871255 := rfl
  have hBridge23 : ((q11EdgeS001G002082F01LogY ^ 2) * q11EdgeS001G002082F01LogH1) = N3.frac (22337819282571869211414261882418048743886615916426412525566843822669751514054414507968081592245392314019576978292249406901) (114517371212080942063648616987304149308556273913398633548601770799553606508791272814002821999821478015301581793046585865109055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (114517371212080942063648616987304149308556273913398633548601770799553606508791272814002821999821478015301581793046585865109055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (114517371212080942063648616987304149308556273913398633548601770799553606508791272814002821999821478015301581793046585865109055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 114517371212080942063648616987304149308556273913398633548601770799553606508791272814002821999821478015301581793046585865109055 + (22337819282571869211414261882418048743886615916426412525566843822669751514054414507968081592245392314019576978292249406901 : Int) * 1) * (114517371212080942063648616987304149308556273913398633548601770799553606508791272814002821999821478015301581793046585865109055 : Int) = (114539709031363513932860031249186567357300160529315059961127337643376276260305327228510790081413723407615601370024878114515956 : Int) * 1 * 114517371212080942063648616987304149308556273913398633548601770799553606508791272814002821999821478015301581793046585865109055 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G002082F01LogY ^ 2) * q11EdgeS001G002082F01LogH1)) = N3.frac (114539709031363513932860031249186567357300160529315059961127337643376276260305327228510790081413723407615601370024878114515956) (114517371212080942063648616987304149308556273913398633548601770799553606508791272814002821999821478015301581793046585865109055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (114517371212080942063648616987304149308556273913398633548601770799553606508791272814002821999821478015301581793046585865109055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (114517371212080942063648616987304149308556273913398633548601770799553606508791272814002821999821478015301581793046585865109055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (114539709031363513932860031249186567357300160529315059961127337643376276260305327228510790081413723407615601370024878114515956 : Int) * 114517371212080942063648616987304149308556273913398633548601770799553606508791272814002821999821478015301581793046585865109055 = (114539709031363513932860031249186567357300160529315059961127337643376276260305327228510790081413723407615601370024878114515956 : Int) * 114517371212080942063648616987304149308556273913398633548601770799553606508791272814002821999821478015301581793046585865109055 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G002082F01LogY ^ 2) * q11EdgeS001G002082F01LogH1)) = q11EdgeS001G002082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G002082F01LogY ^ 2) 0 5 q11EdgeS001G002082F01LogH1 q11EdgeS001G002082F01LogH0 q11EdgeS001G002082F01LogH1_exact hBridge32
theorem q11EdgeS001G002082F01LogP0_exact : (q11EdgeS001G002082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G002082F01LogP0 := by
  have hBridge1 : q11EdgeS001G002082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G002082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G002082F01LogP1_exact : (q11EdgeS001G002082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G002082F01LogP1 := by
  have hBridge1 : q11EdgeS001G002082F01LogP1 = N3.frac (2696745270411848153689) (4610008605805241464617561) := rfl
  have hBridge2 : q11EdgeS001G002082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G002082F01LogY = N3.frac (-51930196133) (2147093059419) := rfl
  have hInt4 : (2147093059419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2147093059419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4610008605805241464617561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51930196133 : Int) * (-51930196133 : Int) * (4610008605805241464617561 : Int) = (2696745270411848153689 : Int) * 2147093059419 * 2147093059419 := rfl
  have hBridge8 : (q11EdgeS001G002082F01LogY * q11EdgeS001G002082F01LogY) = N3.frac (2696745270411848153689) (4610008605805241464617561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082F01LogY ^ 2) = (q11EdgeS001G002082F01LogY * q11EdgeS001G002082F01LogY) := pow_two q11EdgeS001G002082F01LogY
  have hBridge10 : (q11EdgeS001G002082F01LogY ^ 2) = N3.frac (2696745270411848153689) (4610008605805241464617561) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4610008605805241464617561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4610008605805241464617561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2696745270411848153689 : Int) * (4610008605805241464617561 : Int) = (2696745270411848153689 : Int) * 1 * 4610008605805241464617561 := rfl
  have hBridge15 : (q11EdgeS001G002082F01LogP0 * (q11EdgeS001G002082F01LogY ^ 2)) = N3.frac (2696745270411848153689) (4610008605805241464617561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4610008605805241464617561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4610008605805241464617561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2696745270411848153689 : Int) * 4610008605805241464617561 = (2696745270411848153689 : Int) * 4610008605805241464617561 := rfl
  have hBridge19 : (q11EdgeS001G002082F01LogP0 * (q11EdgeS001G002082F01LogY ^ 2)) = q11EdgeS001G002082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082F01LogY ^ 2) 0 q11EdgeS001G002082F01LogP0 q11EdgeS001G002082F01LogP1 q11EdgeS001G002082F01LogP0_exact hBridge19
theorem q11EdgeS001G002082F01LogP2_exact : (q11EdgeS001G002082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G002082F01LogP2 := by
  have hBridge1 : q11EdgeS001G002082F01LogP2 = N3.frac (7272435053488672021007706503757038164308721) (21252179345598386187627932304564244743879989588721) := rfl
  have hBridge2 : q11EdgeS001G002082F01LogP1 = N3.frac (2696745270411848153689) (4610008605805241464617561) := rfl
  have hBridge3 : q11EdgeS001G002082F01LogY = N3.frac (-51930196133) (2147093059419) := rfl
  have hInt4 : (2147093059419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2147093059419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4610008605805241464617561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51930196133 : Int) * (-51930196133 : Int) * (4610008605805241464617561 : Int) = (2696745270411848153689 : Int) * 2147093059419 * 2147093059419 := rfl
  have hBridge8 : (q11EdgeS001G002082F01LogY * q11EdgeS001G002082F01LogY) = N3.frac (2696745270411848153689) (4610008605805241464617561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082F01LogY ^ 2) = (q11EdgeS001G002082F01LogY * q11EdgeS001G002082F01LogY) := pow_two q11EdgeS001G002082F01LogY
  have hBridge10 : (q11EdgeS001G002082F01LogY ^ 2) = N3.frac (2696745270411848153689) (4610008605805241464617561) := hBridge9.trans hBridge8
  have hInt11 : (4610008605805241464617561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4610008605805241464617561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21252179345598386187627932304564244743879989588721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2696745270411848153689 : Int) * (2696745270411848153689 : Int) * (21252179345598386187627932304564244743879989588721 : Int) = (7272435053488672021007706503757038164308721 : Int) * 4610008605805241464617561 * 4610008605805241464617561 := rfl
  have hBridge15 : (q11EdgeS001G002082F01LogP1 * (q11EdgeS001G002082F01LogY ^ 2)) = N3.frac (7272435053488672021007706503757038164308721) (21252179345598386187627932304564244743879989588721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21252179345598386187627932304564244743879989588721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21252179345598386187627932304564244743879989588721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7272435053488672021007706503757038164308721 : Int) * 21252179345598386187627932304564244743879989588721 = (7272435053488672021007706503757038164308721 : Int) * 21252179345598386187627932304564244743879989588721 := rfl
  have hBridge19 : (q11EdgeS001G002082F01LogP1 * (q11EdgeS001G002082F01LogY ^ 2)) = q11EdgeS001G002082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082F01LogY ^ 2) 1 q11EdgeS001G002082F01LogP1 q11EdgeS001G002082F01LogP2 q11EdgeS001G002082F01LogP1_exact hBridge19
theorem q11EdgeS001G002082F01LogP3_exact : (q11EdgeS001G002082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G002082F01LogP3 := by
  have hBridge1 : q11EdgeS001G002082F01LogP3 = N3.frac (19611904834872912220836346677683526043621759686309326560851021769) (97972729675324965221642636041008628913250672912869448349206726177944129481) := rfl
  have hBridge2 : q11EdgeS001G002082F01LogP2 = N3.frac (7272435053488672021007706503757038164308721) (21252179345598386187627932304564244743879989588721) := rfl
  have hBridge3 : q11EdgeS001G002082F01LogY = N3.frac (-51930196133) (2147093059419) := rfl
  have hInt4 : (2147093059419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2147093059419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4610008605805241464617561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51930196133 : Int) * (-51930196133 : Int) * (4610008605805241464617561 : Int) = (2696745270411848153689 : Int) * 2147093059419 * 2147093059419 := rfl
  have hBridge8 : (q11EdgeS001G002082F01LogY * q11EdgeS001G002082F01LogY) = N3.frac (2696745270411848153689) (4610008605805241464617561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082F01LogY ^ 2) = (q11EdgeS001G002082F01LogY * q11EdgeS001G002082F01LogY) := pow_two q11EdgeS001G002082F01LogY
  have hBridge10 : (q11EdgeS001G002082F01LogY ^ 2) = N3.frac (2696745270411848153689) (4610008605805241464617561) := hBridge9.trans hBridge8
  have hInt11 : (21252179345598386187627932304564244743879989588721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4610008605805241464617561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (97972729675324965221642636041008628913250672912869448349206726177944129481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7272435053488672021007706503757038164308721 : Int) * (2696745270411848153689 : Int) * (97972729675324965221642636041008628913250672912869448349206726177944129481 : Int) = (19611904834872912220836346677683526043621759686309326560851021769 : Int) * 21252179345598386187627932304564244743879989588721 * 4610008605805241464617561 := rfl
  have hBridge15 : (q11EdgeS001G002082F01LogP2 * (q11EdgeS001G002082F01LogY ^ 2)) = N3.frac (19611904834872912220836346677683526043621759686309326560851021769) (97972729675324965221642636041008628913250672912869448349206726177944129481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (97972729675324965221642636041008628913250672912869448349206726177944129481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (97972729675324965221642636041008628913250672912869448349206726177944129481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19611904834872912220836346677683526043621759686309326560851021769 : Int) * 97972729675324965221642636041008628913250672912869448349206726177944129481 = (19611904834872912220836346677683526043621759686309326560851021769 : Int) * 97972729675324965221642636041008628913250672912869448349206726177944129481 := rfl
  have hBridge19 : (q11EdgeS001G002082F01LogP2 * (q11EdgeS001G002082F01LogY ^ 2)) = q11EdgeS001G002082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082F01LogY ^ 2) 2 q11EdgeS001G002082F01LogP2 q11EdgeS001G002082F01LogP3 q11EdgeS001G002082F01LogP2_exact hBridge19
theorem q11EdgeS001G002082F01LogP4_exact : (q11EdgeS001G002082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G002082F01LogP4 := by
  have hBridge1 : q11EdgeS001G002082F01LogP4 = N3.frac (52888311607210783879232394666233277429686683483648328761332108084845244054151796655841) (451655126937478650179437340965780873747061200989228602867086190448533374934803494363663354730415841) := rfl
  have hBridge2 : q11EdgeS001G002082F01LogP3 = N3.frac (19611904834872912220836346677683526043621759686309326560851021769) (97972729675324965221642636041008628913250672912869448349206726177944129481) := rfl
  have hBridge3 : q11EdgeS001G002082F01LogY = N3.frac (-51930196133) (2147093059419) := rfl
  have hInt4 : (2147093059419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2147093059419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4610008605805241464617561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51930196133 : Int) * (-51930196133 : Int) * (4610008605805241464617561 : Int) = (2696745270411848153689 : Int) * 2147093059419 * 2147093059419 := rfl
  have hBridge8 : (q11EdgeS001G002082F01LogY * q11EdgeS001G002082F01LogY) = N3.frac (2696745270411848153689) (4610008605805241464617561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082F01LogY ^ 2) = (q11EdgeS001G002082F01LogY * q11EdgeS001G002082F01LogY) := pow_two q11EdgeS001G002082F01LogY
  have hBridge10 : (q11EdgeS001G002082F01LogY ^ 2) = N3.frac (2696745270411848153689) (4610008605805241464617561) := hBridge9.trans hBridge8
  have hInt11 : (97972729675324965221642636041008628913250672912869448349206726177944129481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4610008605805241464617561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (451655126937478650179437340965780873747061200989228602867086190448533374934803494363663354730415841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19611904834872912220836346677683526043621759686309326560851021769 : Int) * (2696745270411848153689 : Int) * (451655126937478650179437340965780873747061200989228602867086190448533374934803494363663354730415841 : Int) = (52888311607210783879232394666233277429686683483648328761332108084845244054151796655841 : Int) * 97972729675324965221642636041008628913250672912869448349206726177944129481 * 4610008605805241464617561 := rfl
  have hBridge15 : (q11EdgeS001G002082F01LogP3 * (q11EdgeS001G002082F01LogY ^ 2)) = N3.frac (52888311607210783879232394666233277429686683483648328761332108084845244054151796655841) (451655126937478650179437340965780873747061200989228602867086190448533374934803494363663354730415841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (451655126937478650179437340965780873747061200989228602867086190448533374934803494363663354730415841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (451655126937478650179437340965780873747061200989228602867086190448533374934803494363663354730415841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (52888311607210783879232394666233277429686683483648328761332108084845244054151796655841 : Int) * 451655126937478650179437340965780873747061200989228602867086190448533374934803494363663354730415841 = (52888311607210783879232394666233277429686683483648328761332108084845244054151796655841 : Int) * 451655126937478650179437340965780873747061200989228602867086190448533374934803494363663354730415841 := rfl
  have hBridge19 : (q11EdgeS001G002082F01LogP3 * (q11EdgeS001G002082F01LogY ^ 2)) = q11EdgeS001G002082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082F01LogY ^ 2) 3 q11EdgeS001G002082F01LogP3 q11EdgeS001G002082F01LogP4 q11EdgeS001G002082F01LogP3_exact hBridge19
theorem q11EdgeS001G002082F01LogP5_exact : (q11EdgeS001G002082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G002082F01LogP5 := by
  have hBridge1 : q11EdgeS001G002082F01LogP5 = N3.frac (142626304186813732806470481066650086518951667968103529041017616199060275635927185018636057209720280407547449) (2082134022037835310248156672496439078337386798425429700883668559991883754705295869345505854542208691187301487146301561183801) := rfl
  have hBridge2 : q11EdgeS001G002082F01LogP4 = N3.frac (52888311607210783879232394666233277429686683483648328761332108084845244054151796655841) (451655126937478650179437340965780873747061200989228602867086190448533374934803494363663354730415841) := rfl
  have hBridge3 : q11EdgeS001G002082F01LogY = N3.frac (-51930196133) (2147093059419) := rfl
  have hInt4 : (2147093059419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2147093059419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4610008605805241464617561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51930196133 : Int) * (-51930196133 : Int) * (4610008605805241464617561 : Int) = (2696745270411848153689 : Int) * 2147093059419 * 2147093059419 := rfl
  have hBridge8 : (q11EdgeS001G002082F01LogY * q11EdgeS001G002082F01LogY) = N3.frac (2696745270411848153689) (4610008605805241464617561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082F01LogY ^ 2) = (q11EdgeS001G002082F01LogY * q11EdgeS001G002082F01LogY) := pow_two q11EdgeS001G002082F01LogY
  have hBridge10 : (q11EdgeS001G002082F01LogY ^ 2) = N3.frac (2696745270411848153689) (4610008605805241464617561) := hBridge9.trans hBridge8
  have hInt11 : (451655126937478650179437340965780873747061200989228602867086190448533374934803494363663354730415841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4610008605805241464617561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2082134022037835310248156672496439078337386798425429700883668559991883754705295869345505854542208691187301487146301561183801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (52888311607210783879232394666233277429686683483648328761332108084845244054151796655841 : Int) * (2696745270411848153689 : Int) * (2082134022037835310248156672496439078337386798425429700883668559991883754705295869345505854542208691187301487146301561183801 : Int) = (142626304186813732806470481066650086518951667968103529041017616199060275635927185018636057209720280407547449 : Int) * 451655126937478650179437340965780873747061200989228602867086190448533374934803494363663354730415841 * 4610008605805241464617561 := rfl
  have hBridge15 : (q11EdgeS001G002082F01LogP4 * (q11EdgeS001G002082F01LogY ^ 2)) = N3.frac (142626304186813732806470481066650086518951667968103529041017616199060275635927185018636057209720280407547449) (2082134022037835310248156672496439078337386798425429700883668559991883754705295869345505854542208691187301487146301561183801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2082134022037835310248156672496439078337386798425429700883668559991883754705295869345505854542208691187301487146301561183801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2082134022037835310248156672496439078337386798425429700883668559991883754705295869345505854542208691187301487146301561183801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (142626304186813732806470481066650086518951667968103529041017616199060275635927185018636057209720280407547449 : Int) * 2082134022037835310248156672496439078337386798425429700883668559991883754705295869345505854542208691187301487146301561183801 = (142626304186813732806470481066650086518951667968103529041017616199060275635927185018636057209720280407547449 : Int) * 2082134022037835310248156672496439078337386798425429700883668559991883754705295869345505854542208691187301487146301561183801 := rfl
  have hBridge19 : (q11EdgeS001G002082F01LogP4 * (q11EdgeS001G002082F01LogY ^ 2)) = q11EdgeS001G002082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082F01LogY ^ 2) 4 q11EdgeS001G002082F01LogP4 q11EdgeS001G002082F01LogP5 q11EdgeS001G002082F01LogP4_exact hBridge19
theorem q11EdgeS001G002082F01LogP6_exact : (q11EdgeS001G002082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G002082F01LogP6 := by
  have hBridge1 : q11EdgeS001G002082F01LogP6 = N3.frac (384626811252111510363718021607208211545053145436636056372162293049839474747389870680901690637330925430993129941304007331311889361) (9598655760034301065252646482995578477288185255005412817051769001321596995797178739087594765341945480580266639795874580239642741624291628750893329361) := rfl
  have hBridge2 : q11EdgeS001G002082F01LogP5 = N3.frac (142626304186813732806470481066650086518951667968103529041017616199060275635927185018636057209720280407547449) (2082134022037835310248156672496439078337386798425429700883668559991883754705295869345505854542208691187301487146301561183801) := rfl
  have hBridge3 : q11EdgeS001G002082F01LogY = N3.frac (-51930196133) (2147093059419) := rfl
  have hInt4 : (2147093059419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2147093059419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4610008605805241464617561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51930196133 : Int) * (-51930196133 : Int) * (4610008605805241464617561 : Int) = (2696745270411848153689 : Int) * 2147093059419 * 2147093059419 := rfl
  have hBridge8 : (q11EdgeS001G002082F01LogY * q11EdgeS001G002082F01LogY) = N3.frac (2696745270411848153689) (4610008605805241464617561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082F01LogY ^ 2) = (q11EdgeS001G002082F01LogY * q11EdgeS001G002082F01LogY) := pow_two q11EdgeS001G002082F01LogY
  have hBridge10 : (q11EdgeS001G002082F01LogY ^ 2) = N3.frac (2696745270411848153689) (4610008605805241464617561) := hBridge9.trans hBridge8
  have hInt11 : (2082134022037835310248156672496439078337386798425429700883668559991883754705295869345505854542208691187301487146301561183801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4610008605805241464617561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9598655760034301065252646482995578477288185255005412817051769001321596995797178739087594765341945480580266639795874580239642741624291628750893329361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (142626304186813732806470481066650086518951667968103529041017616199060275635927185018636057209720280407547449 : Int) * (2696745270411848153689 : Int) * (9598655760034301065252646482995578477288185255005412817051769001321596995797178739087594765341945480580266639795874580239642741624291628750893329361 : Int) = (384626811252111510363718021607208211545053145436636056372162293049839474747389870680901690637330925430993129941304007331311889361 : Int) * 2082134022037835310248156672496439078337386798425429700883668559991883754705295869345505854542208691187301487146301561183801 * 4610008605805241464617561 := rfl
  have hBridge15 : (q11EdgeS001G002082F01LogP5 * (q11EdgeS001G002082F01LogY ^ 2)) = N3.frac (384626811252111510363718021607208211545053145436636056372162293049839474747389870680901690637330925430993129941304007331311889361) (9598655760034301065252646482995578477288185255005412817051769001321596995797178739087594765341945480580266639795874580239642741624291628750893329361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9598655760034301065252646482995578477288185255005412817051769001321596995797178739087594765341945480580266639795874580239642741624291628750893329361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9598655760034301065252646482995578477288185255005412817051769001321596995797178739087594765341945480580266639795874580239642741624291628750893329361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (384626811252111510363718021607208211545053145436636056372162293049839474747389870680901690637330925430993129941304007331311889361 : Int) * 9598655760034301065252646482995578477288185255005412817051769001321596995797178739087594765341945480580266639795874580239642741624291628750893329361 = (384626811252111510363718021607208211545053145436636056372162293049839474747389870680901690637330925430993129941304007331311889361 : Int) * 9598655760034301065252646482995578477288185255005412817051769001321596995797178739087594765341945480580266639795874580239642741624291628750893329361 := rfl
  have hBridge19 : (q11EdgeS001G002082F01LogP5 * (q11EdgeS001G002082F01LogY ^ 2)) = q11EdgeS001G002082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082F01LogY ^ 2) 5 q11EdgeS001G002082F01LogP5 q11EdgeS001G002082F01LogP6 q11EdgeS001G002082F01LogP5_exact hBridge19
def q11EdgeS001G002082F01LogPositive : QI := ⟨((2995296970165 : Rat) / 1099511627776), ((2995296970167 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G002082F01LogPositive_exact : logPos q11EdgeS001G002082F01LogArgument q11EdgeS001G002082F01LogK = q11EdgeS001G002082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G002082F01LogArgument q11EdgeS001G002082F01LogK q11EdgeS001G002082F01LogDown q11EdgeS001G002082F01LogUp q11EdgeS001G002082F01LogY q11EdgeS001G002082F01LogH0 q11EdgeS001G002082F01LogP6 q11EdgeS001G002082F01LogPositive
    q11EdgeS001G002082F01LogDown_exact q11EdgeS001G002082F01LogUp_exact q11EdgeS001G002082F01LogY_exact q11EdgeS001G002082F01LogH0_exact q11EdgeS001G002082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G002082F01LogDown = N3.frac (1047581431643) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G002082F01LogUp = N3.frac (261895357911) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G002082F01LogY = N3.frac (-51930196133) (2147093059419) := rfl
  have hBridge7 : q11EdgeS001G002082F01LogH0 = N3.frac (114539709031363513932860031249186567357300160529315059961127337643376276260305327228510790081413723407615601370024878114515956) (114517371212080942063648616987304149308556273913398633548601770799553606508791272814002821999821478015301581793046585865109055) := rfl
  have hBridge8 : q11EdgeS001G002082F01LogP6 = N3.frac (384626811252111510363718021607208211545053145436636056372162293049839474747389870680901690637330925430993129941304007331311889361) (9598655760034301065252646482995578477288185255005412817051769001321596995797178739087594765341945480580266639795874580239642741624291628750893329361) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1047581431643 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1047581431642 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G002082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2147093059419 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2147093059418 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-51930196133 : Int) * 1 < (0 : Int) * 2147093059419 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51930196132 rfl
  have hBridge16 : q11EdgeS001G002082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G002082F01LogY) = N3.frac (51930196133) (2147093059419) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-51930196133) (2147093059419))
  have hInt18 : (2147093059419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (114517371212080942063648616987304149308556273913398633548601770799553606508791272814002821999821478015301581793046585865109055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (245879452912368186188902996473059000619981263590646051962001428695694570798455925465904400431296377103700321347982461745909681746029939045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-51930196133 : Int) * (114539709031363513932860031249186567357300160529315059961127337643376276260305327228510790081413723407615601370024878114515956 : Int) * (245879452912368186188902996473059000619981263590646051962001428695694570798455925465904400431296377103700321347982461745909681746029939045 : Int) = (-5948069555015458726953499616406767439573612825639716159931997999608644034516847405441310638434605694475291285016135427576232829437998148 : Int) * 2147093059419 * 114517371212080942063648616987304149308556273913398633548601770799553606508791272814002821999821478015301581793046585865109055 := rfl
  have hBridge22 : (q11EdgeS001G002082F01LogY * q11EdgeS001G002082F01LogH0) = N3.frac (-5948069555015458726953499616406767439573612825639716159931997999608644034516847405441310638434605694475291285016135427576232829437998148) (245879452912368186188902996473059000619981263590646051962001428695694570798455925465904400431296377103700321347982461745909681746029939045) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (245879452912368186188902996473059000619981263590646051962001428695694570798455925465904400431296377103700321347982461745909681746029939045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (245879452912368186188902996473059000619981263590646051962001428695694570798455925465904400431296377103700321347982461745909681746029939045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-5948069555015458726953499616406767439573612825639716159931997999608644034516847405441310638434605694475291285016135427576232829437998148 : Int) * (245879452912368186188902996473059000619981263590646051962001428695694570798455925465904400431296377103700321347982461745909681746029939045 : Int) = (-11896139110030917453906999232813534879147225651279432319863995999217288069033694810882621276869211388950582570032270855152465658875996296 : Int) * 1 * 245879452912368186188902996473059000619981263590646051962001428695694570798455925465904400431296377103700321347982461745909681746029939045 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G002082F01LogY * q11EdgeS001G002082F01LogH0)) = N3.frac (-11896139110030917453906999232813534879147225651279432319863995999217288069033694810882621276869211388950582570032270855152465658875996296) (245879452912368186188902996473059000619981263590646051962001428695694570798455925465904400431296377103700321347982461745909681746029939045) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2147093059419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9598655760034301065252646482995578477288185255005412817051769001321596995797178739087594765341945480580266639795874580239642741624291628750893329361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20609207162121854182574635491361426952650399085712016488768758036753653948025123783716364605348127109588584951038107210141546936301657250623426099967028310301259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (51930196133 : Int) * (384626811252111510363718021607208211545053145436636056372162293049839474747389870680901690637330925430993129941304007331311889361 : Int) * (20609207162121854182574635491361426952650399085712016488768758036753653948025123783716364605348127109588584951038107210141546936301657250623426099967028310301259 : Int) = (19973745746332522043574739029169054312102764808433084331146032319385186667797656614276731052087884729257870794827471878493896326711526041013 : Int) * 2147093059419 * 9598655760034301065252646482995578477288185255005412817051769001321596995797178739087594765341945480580266639795874580239642741624291628750893329361 := rfl
  have hBridge32 : ((-q11EdgeS001G002082F01LogY) * q11EdgeS001G002082F01LogP6) = N3.frac (19973745746332522043574739029169054312102764808433084331146032319385186667797656614276731052087884729257870794827471878493896326711526041013) (20609207162121854182574635491361426952650399085712016488768758036753653948025123783716364605348127109588584951038107210141546936301657250623426099967028310301259) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2147093059419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2147093059419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4610008605805241464617561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-51930196133 : Int) * (-51930196133 : Int) * (4610008605805241464617561 : Int) = (2696745270411848153689 : Int) * 2147093059419 * 2147093059419 := rfl
  have hBridge37 : (q11EdgeS001G002082F01LogY * q11EdgeS001G002082F01LogY) = N3.frac (2696745270411848153689) (4610008605805241464617561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G002082F01LogY ^ 2) = (q11EdgeS001G002082F01LogY * q11EdgeS001G002082F01LogY) := pow_two q11EdgeS001G002082F01LogY
  have hBridge39 : (q11EdgeS001G002082F01LogY ^ 2) = N3.frac (2696745270411848153689) (4610008605805241464617561) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4610008605805241464617561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4610008605805241464617561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4610008605805241464617561 - (2696745270411848153689 : Int) * 1) * (4610008605805241464617561 : Int) = (4607311860534829616463872 : Int) * 1 * 4610008605805241464617561 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G002082F01LogY ^ 2)) = N3.frac (4607311860534829616463872) (4610008605805241464617561) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (20609207162121854182574635491361426952650399085712016488768758036753653948025123783716364605348127109588584951038107210141546936301657250623426099967028310301259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4610008605805241464617561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (20597151266635801789314355059841026406635297075379071020648680175158024783524052544939810867065027855236571313050915111988940382762547840563919843906093756448768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4607311860534829616463872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (19973745746332522043574739029169054312102764808433084331146032319385186667797656614276731052087884729257870794827471878493896326711526041013 : Int) * 4610008605805241464617561 * (20597151266635801789314355059841026406635297075379071020648680175158024783524052544939810867065027855236571313050915111988940382762547840563919843906093756448768 : Int) = (19973745746332522043574739029169054312102764808433084331146032319385186667797656614276731052087884729257870794827471878493896326711526041013 : Int) * 20609207162121854182574635491361426952650399085712016488768758036753653948025123783716364605348127109588584951038107210141546936301657250623426099967028310301259 * (4607311860534829616463872 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G002082F01LogY) * q11EdgeS001G002082F01LogP6) / ((1 : Rat) - (q11EdgeS001G002082F01LogY ^ 2))) = N3.frac (19973745746332522043574739029169054312102764808433084331146032319385186667797656614276731052087884729257870794827471878493896326711526041013) (20597151266635801789314355059841026406635297075379071020648680175158024783524052544939810867065027855236571313050915111988940382762547840563919843906093756448768) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (20597151266635801789314355059841026406635297075379071020648680175158024783524052544939810867065027855236571313050915111988940382762547840563919843906093756448768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (10298575633317900894657177529920513203317648537689535510324340087579012391762026272469905433532513927618285656525457555994470191381273920281959921953046878224384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (19973745746332522043574739029169054312102764808433084331146032319385186667797656614276731052087884729257870794827471878493896326711526041013 : Int) * (10298575633317900894657177529920513203317648537689535510324340087579012391762026272469905433532513927618285656525457555994470191381273920281959921953046878224384 : Int) = (19973745746332522043574739029169054312102764808433084331146032319385186667797656614276731052087884729257870794827471878493896326711526041013 : Int) * 1 * 20597151266635801789314355059841026406635297075379071020648680175158024783524052544939810867065027855236571313050915111988940382762547840563919843906093756448768 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G002082F01LogY) * q11EdgeS001G002082F01LogP6) / ((1 : Rat) - (q11EdgeS001G002082F01LogY ^ 2)))) = N3.frac (19973745746332522043574739029169054312102764808433084331146032319385186667797656614276731052087884729257870794827471878493896326711526041013) (10298575633317900894657177529920513203317648537689535510324340087579012391762026272469905433532513927618285656525457555994470191381273920281959921953046878224384) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS001G002082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS001G002082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G002082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G002082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((261895357911 : Int) * 1099511627776 - (1047581431643 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G002082F01LogUp - q11EdgeS001G002082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1047581431643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1047581431643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1047581431643 : Int) = (1 : Int) * 1099511627776 * (1047581431643 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G002082F01LogUp - q11EdgeS001G002082F01LogDown) / q11EdgeS001G002082F01LogDown) = N3.frac (1) (1047581431643) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (245879452912368186188902996473059000619981263590646051962001428695694570798455925465904400431296377103700321347982461745909681746029939045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (10298575633317900894657177529920513203317648537689535510324340087579012391762026272469905433532513927618285656525457555994470191381273920281959921953046878224384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (566421659832484549206144764145628226182470669572924453067838704816845681546911444985844798844288266019005711108900165579695860525970065615507795707417578302341120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-11896139110030917453906999232813534879147225651279432319863995999217288069033694810882621276869211388950582570032270855152465658875996296 : Int) * 10298575633317900894657177529920513203317648537689535510324340087579012391762026272469905433532513927618285656525457555994470191381273920281959921953046878224384 - (19973745746332522043574739029169054312102764808433084331146032319385186667797656614276731052087884729257870794827471878493896326711526041013 : Int) * 245879452912368186188902996473059000619981263590646051962001428695694570798455925465904400431296377103700321347982461745909681746029939045) * (566421659832484549206144764145628226182470669572924453067838704816845681546911444985844798844288266019005711108900165579695860525970065615507795707417578302341120 : Int) = (-27404611408108849235941268052849158841294302864792572914853458518377572147744187213801961474094973283312332875433885479108300046404154143211159898329748177164771 : Int) * 245879452912368186188902996473059000619981263590646051962001428695694570798455925465904400431296377103700321347982461745909681746029939045 * 10298575633317900894657177529920513203317648537689535510324340087579012391762026272469905433532513927618285656525457555994470191381273920281959921953046878224384 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G002082F01LogY * q11EdgeS001G002082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G002082F01LogY) * q11EdgeS001G002082F01LogP6) / ((1 : Rat) - (q11EdgeS001G002082F01LogY ^ 2))))) = N3.frac (-27404611408108849235941268052849158841294302864792572914853458518377572147744187213801961474094973283312332875433885479108300046404154143211159898329748177164771) (566421659832484549206144764145628226182470669572924453067838704816845681546911444985844798844288266019005711108900165579695860525970065615507795707417578302341120) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G002082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (566421659832484549206144764145628226182470669572924453067838704816845681546911444985844798844288266019005711108900165579695860525970065615507795707417578302341120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (54018178923843817635168529905855963342902247388164944941314573747334068445864815233787994274548365213299342261209503705949388554188734590101985522023923712000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-27404611408108849235941268052849158841294302864792572914853458518377572147744187213801961474094973283312332875433885479108300046404154143211159898329748177164771 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 566421659832484549206144764145628226182470669572924453067838704816845681546911444985844798844288266019005711108900165579695860525970065615507795707417578302341120) * (54018178923843817635168529905855963342902247388164944941314573747334068445864815233787994274548365213299342261209503705949388554188734590101985522023923712000000000000000000000 : Int) = (147156686275079298760305956351929289350004737506324251382385151835514467652359330164313716175597902851616160949449505238680035922139648820865550095819651664494057563999490361741 : Int) * 566421659832484549206144764145628226182470669572924453067838704816845681546911444985844798844288266019005711108900165579695860525970065615507795707417578302341120 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G002082F01LogY * q11EdgeS001G002082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G002082F01LogY) * q11EdgeS001G002082F01LogP6) / ((1 : Rat) - (q11EdgeS001G002082F01LogY ^ 2))))) + ((q11EdgeS001G002082F01LogK : Rat) * L2.lo)) = N3.frac (147156686275079298760305956351929289350004737506324251382385151835514467652359330164313716175597902851616160949449505238680035922139648820865550095819651664494057563999490361741) (54018178923843817635168529905855963342902247388164944941314573747334068445864815233787994274548365213299342261209503705949388554188734590101985522023923712000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (245879452912368186188902996473059000619981263590646051962001428695694570798455925465904400431296377103700321347982461745909681746029939045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (10298575633317900894657177529920513203317648537689535510324340087579012391762026272469905433532513927618285656525457555994470191381273920281959921953046878224384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (188807219944161516402048254715209408727490223190974817689279568272281893848970481661948266281429422006335237036300055193231953508656688538502598569139192767447040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-11896139110030917453906999232813534879147225651279432319863995999217288069033694810882621276869211388950582570032270855152465658875996296 : Int) * 10298575633317900894657177529920513203317648537689535510324340087579012391762026272469905433532513927618285656525457555994470191381273920281959921953046878224384 + (19973745746332522043574739029169054312102764808433084331146032319385186667797656614276731052087884729257870794827471878493896326711526041013 : Int) * 245879452912368186188902996473059000619981263590646051962001428695694570798455925465904400431296377103700321347982461745909681746029939045) * (188807219944161516402048254715209408727490223190974817689279568272281893848970481661948266281429422006335237036300055193231953508656688538502598569139192767447040 : Int) = (-9134870469369616411248052006917527138833693857194658980174051463149977623772707886223196980212410351913964153234739386296644752991044078858943767463826770884447 : Int) * 245879452912368186188902996473059000619981263590646051962001428695694570798455925465904400431296377103700321347982461745909681746029939045 * 10298575633317900894657177529920513203317648537689535510324340087579012391762026272469905433532513927618285656525457555994470191381273920281959921953046878224384 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G002082F01LogY * q11EdgeS001G002082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G002082F01LogY) * q11EdgeS001G002082F01LogP6) / ((1 : Rat) - (q11EdgeS001G002082F01LogY ^ 2))))) = N3.frac (-9134870469369616411248052006917527138833693857194658980174051463149977623772707886223196980212410351913964153234739386296644752991044078858943767463826770884447) (188807219944161516402048254715209408727490223190974817689279568272281893848970481661948266281429422006335237036300055193231953508656688538502598569139192767447040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (188807219944161516402048254715209408727490223190974817689279568272281893848970481661948266281429422006335237036300055193231953508656688538502598569139192767447040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1047581431643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (188807219944161516402048254715209408727490223190974817689279568272281893848970481661948266281429422006335237036300055193231953508656688538502598569139192767447040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-9134870469369616411248052006917527138833693857194658980174051463149977623772707886223196980212410351913964153234739386296644752991044078858943767463826770884447 : Int) * 1047581431643 + (1 : Int) * 188807219944161516402048254715209408727490223190974817689279568272281893848970481661948266281429422006335237036300055193231953508656688538502598569139192767447040) * (188807219944161516402048254715209408727490223190974817689279568272281893848970481661948266281429422006335237036300055193231953508656688538502598569139192767447040 : Int) = (-9134870469189384866242485148064462221847122464726816718626603087736505577530014063488839679788137632909820155872618668511168433625880875467973439393828098275167 : Int) * 188807219944161516402048254715209408727490223190974817689279568272281893848970481661948266281429422006335237036300055193231953508656688538502598569139192767447040 * 1047581431643 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G002082F01LogY * q11EdgeS001G002082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G002082F01LogY) * q11EdgeS001G002082F01LogP6) / ((1 : Rat) - (q11EdgeS001G002082F01LogY ^ 2))))) + ((q11EdgeS001G002082F01LogUp - q11EdgeS001G002082F01LogDown) / q11EdgeS001G002082F01LogDown)) = N3.frac (-9134870469189384866242485148064462221847122464726816718626603087736505577530014063488839679788137632909820155872618668511168433625880875467973439393828098275167) (188807219944161516402048254715209408727490223190974817689279568272281893848970481661948266281429422006335237036300055193231953508656688538502598569139192767447040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G002082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (188807219944161516402048254715209408727490223190974817689279568272281893848970481661948266281429422006335237036300055193231953508656688538502598569139192767447040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (18006059641281272545056176635285321114300749129388314980438191249111356148621605077929331424849455071099780753736501235316462851396244863367328507341307904000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-9134870469189384866242485148064462221847122464726816718626603087736505577530014063488839679788137632909820155872618668511168433625880875467973439393828098275167 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 188807219944161516402048254715209408727490223190974817689279568272281893848970481661948266281429422006335237036300055193231953508656688538502598569139192767447040) * (18006059641281272545056176635285321114300749129388314980438191249111356148621605077929331424849455071099780753736501235316462851396244863367328507341307904000000000000000000000 : Int) = (49052228758376954473124989958597557559562784540860151222199200364565020801475171079837704267068089547789539573685100129101829244642167288430696283817100994818576502008850300113 : Int) * 188807219944161516402048254715209408727490223190974817689279568272281893848970481661948266281429422006335237036300055193231953508656688538502598569139192767447040 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G002082F01LogY * q11EdgeS001G002082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G002082F01LogY) * q11EdgeS001G002082F01LogP6) / ((1 : Rat) - (q11EdgeS001G002082F01LogY ^ 2))))) + ((q11EdgeS001G002082F01LogUp - q11EdgeS001G002082F01LogDown) / q11EdgeS001G002082F01LogDown)) + ((q11EdgeS001G002082F01LogK : Rat) * L2.hi)) = N3.frac (49052228758376954473124989958597557559562784540860151222199200364565020801475171079837704267068089547789539573685100129101829244642167288430696283817100994818576502008850300113) (18006059641281272545056176635285321114300749129388314980438191249111356148621605077929331424849455071099780753736501235316462851396244863367328507341307904000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (54018178923843817635168529905855963342902247388164944941314573747334068445864815233787994274548365213299342261209503705949388554188734590101985522023923712000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2995296970165 : Int) * 54018178923843817635168529905855963342902247388164944941314573747334068445864815233787994274548365213299342261209503705949388554188734590101985522023923712000000000000000000000 ≤ (147156686275079298760305956351929289350004737506324251382385151835514467652359330164313716175597902851616160949449505238680035922139648820865550095819651664494057563999490361741 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14350645137527948130619959382203369350432469927330030491241072862093002882876231648226117282993479689064697365383073190071834511069586627383401358469003192124944472269983318016 rfl
  have hInt115 : (147156686275079298760305956351929289350004737506324251382385151835514467652359330164313716175597902851616160949449505238680035922139648820865550095819651664494057563999490361741 : Int) * 1099511627776 < ((2995296970165 : Int)+1) * 54018178923843817635168529905855963342902247388164944941314573747334068445864815233787994274548365213299342261209503705949388554188734590101985522023923712000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39667533786315869504548570523652593992469777460834914450073500885241065562988583585561876991554885524234644895826430515877554043119147962718584163554920519875055527730016681983 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G002082F01LogY * q11EdgeS001G002082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G002082F01LogY) * q11EdgeS001G002082F01LogP6) / ((1 : Rat) - (q11EdgeS001G002082F01LogY ^ 2))))) + ((q11EdgeS001G002082F01LogK : Rat) * L2.lo))) = N3.frac (2995296970165) 1099511627776 := root129_rdn_cert (2995296970165 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (18006059641281272545056176635285321114300749129388314980438191249111356148621605077929331424849455071099780753736501235316462851396244863367328507341307904000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2995296970167 : Int)-1) * 18006059641281272545056176635285321114300749129388314980438191249111356148621605077929331424849455071099780753736501235316462851396244863367328507341307904000000000000000000000 < (49052228758376954473124989958597557559562784540860151222199200364565020801475171079837704267068089547789539573685100129101829244642167288430696283817100994818576502008850300113 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5676136147456556947012617813310464431431483703174851871958639711617008910907138669311672575290998194251604121382646668444539996935241231795948571453999462935127435550746738687 rfl
  have hInt119 : (49052228758376954473124989958597557559562784540860151222199200364565020801475171079837704267068089547789539573685100129101829244642167288430696283817100994818576502008850300113 : Int) * 1099511627776 ≤ (2995296970167 : Int) * 18006059641281272545056176635285321114300749129388314980438191249111356148621605077929331424849455071099780753736501235316462851396244863367328507341307904000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12329923493824715598043558821974856682869265426213463108479551537494347237714466408617658849558456876848176632353854566871922854461003631571379935887308441064872564449253261312 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G002082F01LogY * q11EdgeS001G002082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G002082F01LogY) * q11EdgeS001G002082F01LogP6) / ((1 : Rat) - (q11EdgeS001G002082F01LogY ^ 2))))) + ((q11EdgeS001G002082F01LogUp - q11EdgeS001G002082F01LogDown) / q11EdgeS001G002082F01LogDown)) + ((q11EdgeS001G002082F01LogK : Rat) * L2.hi))) = N3.frac (2995296970167) 1099511627776 := root129_rup_cert (2995296970167 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G002082F01LogPositive.lo = N3.frac (2995296970165) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G002082F01LogPositive.hi = N3.frac (2995296970167) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2995296970165 : Int) * 1099511627776 = (2995296970165 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G002082F01LogY * q11EdgeS001G002082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G002082F01LogY) * q11EdgeS001G002082F01LogP6) / ((1 : Rat) - (q11EdgeS001G002082F01LogY ^ 2))))) + ((q11EdgeS001G002082F01LogK : Rat) * L2.lo))) = q11EdgeS001G002082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2995296970167 : Int) * 1099511627776 = (2995296970167 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G002082F01LogY * q11EdgeS001G002082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G002082F01LogY) * q11EdgeS001G002082F01LogP6) / ((1 : Rat) - (q11EdgeS001G002082F01LogY ^ 2))))) + ((q11EdgeS001G002082F01LogUp - q11EdgeS001G002082F01LogDown) / q11EdgeS001G002082F01LogDown)) + ((q11EdgeS001G002082F01LogK : Rat) * L2.hi))) = q11EdgeS001G002082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G002082F01LogValue : QI := ⟨((2995296970165 : Rat) / 1099511627776), ((2995296970167 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G002082F01LogValue_exact : logI q11EdgeS001G002082F01LogArgument = q11EdgeS001G002082F01LogValue := by
  refine q11LogI082_exact q11EdgeS001G002082F01LogArgument q11EdgeS001G002082F01LogK q11EdgeS001G002082F01LogPositive q11EdgeS001G002082F01LogValue q11EdgeS001G002082F01LogK_exact q11EdgeS001G002082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G002082F01LogArgument = N3.frac (23869926100748142359133722655677061315092681) (1565824652692350529045644796730592025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1565824652692350529045644796730592025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1565824652692350529045644796730592024999999 rfl
  have hInt7 : (0 : Int) * 1565824652692350529045644796730592025000000 < (23869926100748142359133722655677061315092681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23869926100748142359133722655677061315092680 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G002082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G002082F01LogPositive.lo = N3.frac (2995296970165) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G002082F01LogPositive.hi = N3.frac (2995296970167) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G002082F01LogValue.lo = N3.frac (2995296970165) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G002082F01LogValue.hi = N3.frac (2995296970167) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2995296970165 : Int) * 1099511627776 = (2995296970165 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G002082F01LogPositive.lo = q11EdgeS001G002082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2995296970167 : Int) * 1099511627776 = (2995296970167 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G002082F01LogPositive.hi = q11EdgeS001G002082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G002082F01AtanMagnitude : Rat := ((4884794092631196255709 : Rat) / 93342237725000000000)
def q11EdgeS001G002082F01AtanReduced : Rat := ((93342237725000000000 : Rat) / 4884794092631196255709)
def q11EdgeS001G002082F01AtanRatio : Rat := ((93342237725000000000 : Rat) / 4884794092631196255709)
def q11EdgeS001G002082F01AtanDown : Rat := ((21010276747 : Rat) / 1099511627776)
def q11EdgeS001G002082F01AtanUp : Rat := ((5252569187 : Rat) / 274877906944)
def q11EdgeS001G002082F01AtanIndex : Nat := 0
theorem q11EdgeS001G002082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G002082F01AtanArgument = q11EdgeS001G002082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS001G002082F01AtanArgument = N3.frac (4884794092631196255709) (93342237725000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (93342237725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93342237724999999999 rfl
  have hInt5 : (0 : Int) * 93342237725000000000 ≤ (4884794092631196255709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4884794092631196255709 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G002082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G002082F01AtanMagnitude = N3.frac (4884794092631196255709) (93342237725000000000) := rfl
  have hInt8 : (93342237725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (93342237725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4884794092631196255709 : Int) * 93342237725000000000 = (4884794092631196255709 : Int) * 93342237725000000000 := rfl
  have hBridge11 : q11EdgeS001G002082F01AtanArgument = q11EdgeS001G002082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G002082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS001G002082F01AtanMagnitude = q11EdgeS001G002082F01AtanReduced := by
  have hBridge1 : q11EdgeS001G002082F01AtanMagnitude = N3.frac (4884794092631196255709) (93342237725000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (93342237725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93342237724999999999 rfl
  have hInt5 : (1 : Int) * 93342237725000000000 < (4884794092631196255709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4791451854906196255708 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G002082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (93342237725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4884794092631196255709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4884794092631196255709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 93342237725000000000 * (4884794092631196255709 : Int) = (93342237725000000000 : Int) * 1 * (4884794092631196255709 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G002082F01AtanMagnitude) = N3.frac (93342237725000000000) (4884794092631196255709) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G002082F01AtanReduced = N3.frac (93342237725000000000) (4884794092631196255709) := rfl
  have hInt14 : (4884794092631196255709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4884794092631196255709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (93342237725000000000 : Int) * 4884794092631196255709 = (93342237725000000000 : Int) * 4884794092631196255709 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G002082F01AtanMagnitude) = q11EdgeS001G002082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G002082F01AtanIndex_exact : atIdx q11EdgeS001G002082F01AtanReduced = q11EdgeS001G002082F01AtanIndex := by
  have hBridge1 : q11EdgeS001G002082F01AtanReduced = N3.frac (93342237725000000000) (4884794092631196255709) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (4884794092631196255709 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4884794092631196255708 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (93342237725000000000 : Int) * 8 < (1 : Int) * 4884794092631196255709 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4138056190831196255708 rfl
  have hBridge13 : q11EdgeS001G002082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G002082F01AtanIndex]
theorem q11EdgeS001G002082F01AtanRatio_exact : (q11EdgeS001G002082F01AtanReduced - (q11EdgeS001G002082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS001G002082F01AtanReduced * ((q11EdgeS001G002082F01AtanIndex : Rat) / 4)) = q11EdgeS001G002082F01AtanRatio := by
  have hBridge1 : q11EdgeS001G002082F01AtanReduced = N3.frac (93342237725000000000) (4884794092631196255709) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G002082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G002082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G002082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G002082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (4884794092631196255709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4884794092631196255709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((93342237725000000000 : Int) * 1 - (0 : Int) * 4884794092631196255709) * (4884794092631196255709 : Int) = (93342237725000000000 : Int) * 4884794092631196255709 * 1 := rfl
  have hBridge16 : (q11EdgeS001G002082F01AtanReduced - ((q11EdgeS001G002082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (93342237725000000000) (4884794092631196255709) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (4884794092631196255709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (93342237725000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4884794092631196255709 * 1 := rfl
  have hBridge22 : (q11EdgeS001G002082F01AtanReduced * ((q11EdgeS001G002082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G002082F01AtanReduced * ((q11EdgeS001G002082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (4884794092631196255709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4884794092631196255709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (93342237725000000000 : Int) * 1 * (4884794092631196255709 : Int) = (93342237725000000000 : Int) * 4884794092631196255709 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G002082F01AtanReduced - ((q11EdgeS001G002082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G002082F01AtanReduced * ((q11EdgeS001G002082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (93342237725000000000) (4884794092631196255709) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G002082F01AtanRatio = N3.frac (93342237725000000000) (4884794092631196255709) := rfl
  have hInt35 : (4884794092631196255709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (4884794092631196255709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (93342237725000000000 : Int) * 4884794092631196255709 = (93342237725000000000 : Int) * 4884794092631196255709 := rfl
  have hBridge38 : ((q11EdgeS001G002082F01AtanReduced - ((q11EdgeS001G002082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G002082F01AtanReduced * ((q11EdgeS001G002082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G002082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G002082F01AtanDown_exact : rdn q11EdgeS001G002082F01AtanRatio = q11EdgeS001G002082F01AtanDown := by
  have hBridge1 : q11EdgeS001G002082F01AtanRatio = N3.frac (93342237725000000000) (4884794092631196255709) := rfl
  have hInt2 : 0 < (4884794092631196255709 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (21010276747 : Int) * 4884794092631196255709 ≤ (93342237725000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2976918311483731301377 rfl
  have hInt4 : (93342237725000000000 : Int) * 1099511627776 < ((21010276747 : Int)+1) * 4884794092631196255709 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1907875781147464954331 rfl
  have hBridge5 : (rdn q11EdgeS001G002082F01AtanRatio) = N3.frac (21010276747) 1099511627776 := root129_rdn_cert (21010276747 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G002082F01AtanDown = N3.frac (21010276747) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (21010276747 : Int) * 1099511627776 = (21010276747 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G002082F01AtanRatio) = q11EdgeS001G002082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G002082F01AtanUp_exact : rup q11EdgeS001G002082F01AtanRatio = q11EdgeS001G002082F01AtanUp := by
  have hBridge1 : q11EdgeS001G002082F01AtanRatio = N3.frac (93342237725000000000) (4884794092631196255709) := rfl
  have hInt2 : 0 < (4884794092631196255709 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((21010276748 : Int)-1) * 4884794092631196255709 < (93342237725000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2976918311483731301376 rfl
  have hInt4 : (93342237725000000000 : Int) * 1099511627776 ≤ (21010276748 : Int) * 4884794092631196255709 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1907875781147464954332 rfl
  have hBridge5 : (rup q11EdgeS001G002082F01AtanRatio) = N3.frac (21010276748) 1099511627776 := root129_rup_cert (21010276748 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G002082F01AtanUp = N3.frac (5252569187) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (21010276748 : Int) * 274877906944 = (5252569187 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G002082F01AtanRatio) = q11EdgeS001G002082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G002082F01AtanH0 : Rat := ((8946407025322636356731250348672559773320562267498359447127363777578507181447552345003697007086648298547981120008406580542973 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G002082F01AtanH1 : Rat := ((2466524667368438634976983436240020343448664719535608943292332218985255911457729620751975565457308763 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G002082F01AtanH2 : Rat := ((1224105755728819265751359796408666209207474990815755053127625689562371945613 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G002082F01AtanH3 : Rat := ((144647582689526468806087416735613828019967873343759 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G002082F01AtanH4 : Rat := ((13294211130200051161649855 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G002082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G002082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G002082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G002082F01AtanP1 : Rat := ((441431728985528902009 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G002082F01AtanP2 : Rat := ((194861971355153437386818299799065124236081 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G002082F01AtanP3 : Rat := ((86018256928833988243756583433876539787028752991038082831186729 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G002082F01AtanP4 : Rat := ((37971187880416638759374970723102134617902399529293759053748126462861563133822238561 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G002082F01AtanP5 : Rat := ((16761687117686677307267127516229591656724643459907991241542997132720101527929079244255727308408790169049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G002082F01AtanP6 : Rat := ((7399140525074896427237466107804045587291482975697348405058316031038338428981850618583688494861379629378544074898934465719441 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G002082F01AtanH6_exact : hsum (-q11EdgeS001G002082F01AtanDown ^ 2) 6 0 = q11EdgeS001G002082F01AtanH6 := by
  have hBridge1 : q11EdgeS001G002082F01AtanDown = N3.frac (21010276747) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21010276747 : Int) * (21010276747 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (441431728985528902009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G002082F01AtanDown * q11EdgeS001G002082F01AtanDown) = N3.frac (441431728985528902009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082F01AtanDown ^ 2) = (q11EdgeS001G002082F01AtanDown * q11EdgeS001G002082F01AtanDown) := pow_two q11EdgeS001G002082F01AtanDown
  have hBridge8 : (q11EdgeS001G002082F01AtanDown ^ 2) = N3.frac (441431728985528902009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G002082F01AtanDown ^ 2)) = N3.frac (-441431728985528902009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (441431728985528902009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G002082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G002082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G002082F01AtanH5_exact : hsum (-q11EdgeS001G002082F01AtanDown ^ 2) 5 1 = q11EdgeS001G002082F01AtanH5 := by
  have hBridge1 : q11EdgeS001G002082F01AtanDown = N3.frac (21010276747) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21010276747 : Int) * (21010276747 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (441431728985528902009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G002082F01AtanDown * q11EdgeS001G002082F01AtanDown) = N3.frac (441431728985528902009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082F01AtanDown ^ 2) = (q11EdgeS001G002082F01AtanDown * q11EdgeS001G002082F01AtanDown) := pow_two q11EdgeS001G002082F01AtanDown
  have hBridge8 : (q11EdgeS001G002082F01AtanDown ^ 2) = N3.frac (441431728985528902009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G002082F01AtanDown ^ 2)) = N3.frac (-441431728985528902009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (441431728985528902009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G002082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G002082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-441431728985528902009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G002082F01AtanDown ^ 2)) * q11EdgeS001G002082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G002082F01AtanDown ^ 2)) * q11EdgeS001G002082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G002082F01AtanDown ^ 2)) * q11EdgeS001G002082F01AtanH6)) = q11EdgeS001G002082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G002082F01AtanDown ^ 2) 5 0 q11EdgeS001G002082F01AtanH6 q11EdgeS001G002082F01AtanH5 q11EdgeS001G002082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_62f7bdddf609fe35 : q11EdgeS001G002082F01AtanH4 = N3.frac (13294211130200051161649855) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G002082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082F01AtanH4_exact : hsum (-q11EdgeS001G002082F01AtanDown ^ 2) 4 2 = q11EdgeS001G002082F01AtanH4 := by
  have hBridge1 : q11EdgeS001G002082F01AtanDown = N3.frac (21010276747) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21010276747 : Int) * (21010276747 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (441431728985528902009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G002082F01AtanDown * q11EdgeS001G002082F01AtanDown) = N3.frac (441431728985528902009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082F01AtanDown ^ 2) = (q11EdgeS001G002082F01AtanDown * q11EdgeS001G002082F01AtanDown) := pow_two q11EdgeS001G002082F01AtanDown
  have hBridge8 : (q11EdgeS001G002082F01AtanDown ^ 2) = N3.frac (441431728985528902009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G002082F01AtanDown ^ 2)) = N3.frac (-441431728985528902009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (441431728985528902009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G002082F01AtanH4 = N3.frac (13294211130200051161649855) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_62f7bdddf609fe35
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G002082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-441431728985528902009 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-441431728985528902009 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G002082F01AtanDown ^ 2)) * q11EdgeS001G002082F01AtanH5) = N3.frac (-441431728985528902009) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-441431728985528902009 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13294211130200051161649855 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G002082F01AtanDown ^ 2)) * q11EdgeS001G002082F01AtanH5)) = N3.frac (13294211130200051161649855) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13294211130200051161649855 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13294211130200051161649855 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G002082F01AtanDown ^ 2)) * q11EdgeS001G002082F01AtanH5)) = q11EdgeS001G002082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G002082F01AtanDown ^ 2) 4 1 q11EdgeS001G002082F01AtanH5 q11EdgeS001G002082F01AtanH4 q11EdgeS001G002082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c8895c3db03a25b0 : q11EdgeS001G002082F01AtanH3 = N3.frac (144647582689526468806087416735613828019967873343759) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G002082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082F01AtanH3_exact : hsum (-q11EdgeS001G002082F01AtanDown ^ 2) 3 3 = q11EdgeS001G002082F01AtanH3 := by
  have hBridge1 : q11EdgeS001G002082F01AtanDown = N3.frac (21010276747) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21010276747 : Int) * (21010276747 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (441431728985528902009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G002082F01AtanDown * q11EdgeS001G002082F01AtanDown) = N3.frac (441431728985528902009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082F01AtanDown ^ 2) = (q11EdgeS001G002082F01AtanDown * q11EdgeS001G002082F01AtanDown) := pow_two q11EdgeS001G002082F01AtanDown
  have hBridge8 : (q11EdgeS001G002082F01AtanDown ^ 2) = N3.frac (441431728985528902009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G002082F01AtanDown ^ 2)) = N3.frac (-441431728985528902009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (441431728985528902009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G002082F01AtanH3 = N3.frac (144647582689526468806087416735613828019967873343759) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c8895c3db03a25b0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G002082F01AtanH4 = N3.frac (13294211130200051161649855) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_62f7bdddf609fe35
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-441431728985528902009 : Int) * (13294211130200051161649855 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-5868486604702870868197386185455846567064058695 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G002082F01AtanDown ^ 2)) * q11EdgeS001G002082F01AtanH4) = N3.frac (-5868486604702870868197386185455846567064058695) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-5868486604702870868197386185455846567064058695 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144647582689526468806087416735613828019967873343759 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G002082F01AtanDown ^ 2)) * q11EdgeS001G002082F01AtanH4)) = N3.frac (144647582689526468806087416735613828019967873343759) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144647582689526468806087416735613828019967873343759 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144647582689526468806087416735613828019967873343759 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G002082F01AtanDown ^ 2)) * q11EdgeS001G002082F01AtanH4)) = q11EdgeS001G002082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G002082F01AtanDown ^ 2) 3 2 q11EdgeS001G002082F01AtanH4 q11EdgeS001G002082F01AtanH3 q11EdgeS001G002082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f5f2dfc6a7ea6190 : q11EdgeS001G002082F01AtanH2 = N3.frac (1224105755728819265751359796408666209207474990815755053127625689562371945613) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G002082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082F01AtanH2_exact : hsum (-q11EdgeS001G002082F01AtanDown ^ 2) 2 4 = q11EdgeS001G002082F01AtanH2 := by
  have hBridge1 : q11EdgeS001G002082F01AtanDown = N3.frac (21010276747) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21010276747 : Int) * (21010276747 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (441431728985528902009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G002082F01AtanDown * q11EdgeS001G002082F01AtanDown) = N3.frac (441431728985528902009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082F01AtanDown ^ 2) = (q11EdgeS001G002082F01AtanDown * q11EdgeS001G002082F01AtanDown) := pow_two q11EdgeS001G002082F01AtanDown
  have hBridge8 : (q11EdgeS001G002082F01AtanDown ^ 2) = N3.frac (441431728985528902009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G002082F01AtanDown ^ 2)) = N3.frac (-441431728985528902009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (441431728985528902009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G002082F01AtanH2 = N3.frac (1224105755728819265751359796408666209207474990815755053127625689562371945613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f5f2dfc6a7ea6190
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G002082F01AtanH3 = N3.frac (144647582689526468806087416735613828019967873343759) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c8895c3db03a25b0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-441431728985528902009 : Int) * (144647582689526468806087416735613828019967873343759 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-63852032520214929973074321235264452194269943809776970129481586682711831 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G002082F01AtanDown ^ 2)) * q11EdgeS001G002082F01AtanH3) = N3.frac (-63852032520214929973074321235264452194269943809776970129481586682711831) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-63852032520214929973074321235264452194269943809776970129481586682711831 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224105755728819265751359796408666209207474990815755053127625689562371945613 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G002082F01AtanDown ^ 2)) * q11EdgeS001G002082F01AtanH3)) = N3.frac (1224105755728819265751359796408666209207474990815755053127625689562371945613) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224105755728819265751359796408666209207474990815755053127625689562371945613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224105755728819265751359796408666209207474990815755053127625689562371945613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G002082F01AtanDown ^ 2)) * q11EdgeS001G002082F01AtanH3)) = q11EdgeS001G002082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G002082F01AtanDown ^ 2) 2 3 q11EdgeS001G002082F01AtanH3 q11EdgeS001G002082F01AtanH2 q11EdgeS001G002082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_8af38eb581187ccb : q11EdgeS001G002082F01AtanH1 = N3.frac (2466524667368438634976983436240020343448664719535608943292332218985255911457729620751975565457308763) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G002082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082F01AtanH1_exact : hsum (-q11EdgeS001G002082F01AtanDown ^ 2) 1 5 = q11EdgeS001G002082F01AtanH1 := by
  have hBridge1 : q11EdgeS001G002082F01AtanDown = N3.frac (21010276747) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21010276747 : Int) * (21010276747 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (441431728985528902009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G002082F01AtanDown * q11EdgeS001G002082F01AtanDown) = N3.frac (441431728985528902009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082F01AtanDown ^ 2) = (q11EdgeS001G002082F01AtanDown * q11EdgeS001G002082F01AtanDown) := pow_two q11EdgeS001G002082F01AtanDown
  have hBridge8 : (q11EdgeS001G002082F01AtanDown ^ 2) = N3.frac (441431728985528902009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G002082F01AtanDown ^ 2)) = N3.frac (-441431728985528902009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (441431728985528902009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G002082F01AtanH1 = N3.frac (2466524667368438634976983436240020343448664719535608943292332218985255911457729620751975565457308763) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8af38eb581187ccb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G002082F01AtanH2 = N3.frac (1224105755728819265751359796408666209207474990815755053127625689562371945613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f5f2dfc6a7ea6190
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-441431728985528902009 : Int) * (1224105755728819265751359796408666209207474990815755053127625689562371945613 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-540359120212510189266634385812348917459003786325005996500838049407871818910214524545644954436517 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G002082F01AtanDown ^ 2)) * q11EdgeS001G002082F01AtanH2) = N3.frac (-540359120212510189266634385812348917459003786325005996500838049407871818910214524545644954436517) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-540359120212510189266634385812348917459003786325005996500838049407871818910214524545644954436517 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466524667368438634976983436240020343448664719535608943292332218985255911457729620751975565457308763 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G002082F01AtanDown ^ 2)) * q11EdgeS001G002082F01AtanH2)) = N3.frac (2466524667368438634976983436240020343448664719535608943292332218985255911457729620751975565457308763) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466524667368438634976983436240020343448664719535608943292332218985255911457729620751975565457308763 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466524667368438634976983436240020343448664719535608943292332218985255911457729620751975565457308763 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G002082F01AtanDown ^ 2)) * q11EdgeS001G002082F01AtanH2)) = q11EdgeS001G002082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G002082F01AtanDown ^ 2) 1 4 q11EdgeS001G002082F01AtanH2 q11EdgeS001G002082F01AtanH1 q11EdgeS001G002082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_750669b43cfec156 : q11EdgeS001G002082F01AtanH0 = N3.frac (8946407025322636356731250348672559773320562267498359447127363777578507181447552345003697007086648298547981120008406580542973) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G002082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082F01AtanH0_exact : hsum (-q11EdgeS001G002082F01AtanDown ^ 2) 0 6 = q11EdgeS001G002082F01AtanH0 := by
  have hBridge1 : q11EdgeS001G002082F01AtanDown = N3.frac (21010276747) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21010276747 : Int) * (21010276747 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (441431728985528902009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G002082F01AtanDown * q11EdgeS001G002082F01AtanDown) = N3.frac (441431728985528902009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082F01AtanDown ^ 2) = (q11EdgeS001G002082F01AtanDown * q11EdgeS001G002082F01AtanDown) := pow_two q11EdgeS001G002082F01AtanDown
  have hBridge8 : (q11EdgeS001G002082F01AtanDown ^ 2) = N3.frac (441431728985528902009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G002082F01AtanDown ^ 2)) = N3.frac (-441431728985528902009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (441431728985528902009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G002082F01AtanH0 = N3.frac (8946407025322636356731250348672559773320562267498359447127363777578507181447552345003697007086648298547981120008406580542973) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_750669b43cfec156
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G002082F01AtanH1 = N3.frac (2466524667368438634976983436240020343448664719535608943292332218985255911457729620751975565457308763) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8af38eb581187ccb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-441431728985528902009 : Int) * (2466524667368438634976983436240020343448664719535608943292332218985255911457729620751975565457308763 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-1088802248501906426509582317876371231868304654900024830870892834836828840802394388024142029029287377423370877163484004867 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G002082F01AtanDown ^ 2)) * q11EdgeS001G002082F01AtanH1) = N3.frac (-1088802248501906426509582317876371231868304654900024830870892834836828840802394388024142029029287377423370877163484004867) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-1088802248501906426509582317876371231868304654900024830870892834836828840802394388024142029029287377423370877163484004867 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8946407025322636356731250348672559773320562267498359447127363777578507181447552345003697007086648298547981120008406580542973 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G002082F01AtanDown ^ 2)) * q11EdgeS001G002082F01AtanH1)) = N3.frac (8946407025322636356731250348672559773320562267498359447127363777578507181447552345003697007086648298547981120008406580542973) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8946407025322636356731250348672559773320562267498359447127363777578507181447552345003697007086648298547981120008406580542973 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8946407025322636356731250348672559773320562267498359447127363777578507181447552345003697007086648298547981120008406580542973 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G002082F01AtanDown ^ 2)) * q11EdgeS001G002082F01AtanH1)) = q11EdgeS001G002082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G002082F01AtanDown ^ 2) 0 5 q11EdgeS001G002082F01AtanH1 q11EdgeS001G002082F01AtanH0 q11EdgeS001G002082F01AtanH1_exact hBridge33
theorem q11EdgeS001G002082F01AtanP0_exact : (q11EdgeS001G002082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G002082F01AtanP0 := by
  have hBridge1 : q11EdgeS001G002082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G002082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_508170b1097c76f6 : q11EdgeS001G002082F01AtanP1 = N3.frac (441431728985528902009) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G002082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082F01AtanP1_exact : (q11EdgeS001G002082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G002082F01AtanP1 := by
  have hBridge1 : q11EdgeS001G002082F01AtanP1 = N3.frac (441431728985528902009) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_508170b1097c76f6
  have hBridge2 : q11EdgeS001G002082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G002082F01AtanDown = N3.frac (21010276747) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21010276747 : Int) * (21010276747 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (441431728985528902009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G002082F01AtanDown * q11EdgeS001G002082F01AtanDown) = N3.frac (441431728985528902009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082F01AtanDown ^ 2) = (q11EdgeS001G002082F01AtanDown * q11EdgeS001G002082F01AtanDown) := pow_two q11EdgeS001G002082F01AtanDown
  have hBridge10 : (q11EdgeS001G002082F01AtanDown ^ 2) = N3.frac (441431728985528902009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (441431728985528902009 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (441431728985528902009 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G002082F01AtanP0 * (q11EdgeS001G002082F01AtanDown ^ 2)) = N3.frac (441431728985528902009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (441431728985528902009 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (441431728985528902009 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G002082F01AtanP0 * (q11EdgeS001G002082F01AtanDown ^ 2)) = q11EdgeS001G002082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082F01AtanDown ^ 2) 0 q11EdgeS001G002082F01AtanP0 q11EdgeS001G002082F01AtanP1 q11EdgeS001G002082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_0b1c6c2074ffd45d : q11EdgeS001G002082F01AtanP2 = N3.frac (194861971355153437386818299799065124236081) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G002082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082F01AtanP2_exact : (q11EdgeS001G002082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G002082F01AtanP2 := by
  have hBridge1 : q11EdgeS001G002082F01AtanP2 = N3.frac (194861971355153437386818299799065124236081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0b1c6c2074ffd45d
  have hBridge2 : q11EdgeS001G002082F01AtanP1 = N3.frac (441431728985528902009) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_508170b1097c76f6
  have hBridge3 : q11EdgeS001G002082F01AtanDown = N3.frac (21010276747) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21010276747 : Int) * (21010276747 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (441431728985528902009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G002082F01AtanDown * q11EdgeS001G002082F01AtanDown) = N3.frac (441431728985528902009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082F01AtanDown ^ 2) = (q11EdgeS001G002082F01AtanDown * q11EdgeS001G002082F01AtanDown) := pow_two q11EdgeS001G002082F01AtanDown
  have hBridge10 : (q11EdgeS001G002082F01AtanDown ^ 2) = N3.frac (441431728985528902009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (441431728985528902009 : Int) * (441431728985528902009 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (194861971355153437386818299799065124236081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G002082F01AtanP1 * (q11EdgeS001G002082F01AtanDown ^ 2)) = N3.frac (194861971355153437386818299799065124236081) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (194861971355153437386818299799065124236081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (194861971355153437386818299799065124236081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G002082F01AtanP1 * (q11EdgeS001G002082F01AtanDown ^ 2)) = q11EdgeS001G002082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082F01AtanDown ^ 2) 1 q11EdgeS001G002082F01AtanP1 q11EdgeS001G002082F01AtanP2 q11EdgeS001G002082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f33238c7c75176b0 : q11EdgeS001G002082F01AtanP3 = N3.frac (86018256928833988243756583433876539787028752991038082831186729) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G002082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082F01AtanP3_exact : (q11EdgeS001G002082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G002082F01AtanP3 := by
  have hBridge1 : q11EdgeS001G002082F01AtanP3 = N3.frac (86018256928833988243756583433876539787028752991038082831186729) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f33238c7c75176b0
  have hBridge2 : q11EdgeS001G002082F01AtanP2 = N3.frac (194861971355153437386818299799065124236081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0b1c6c2074ffd45d
  have hBridge3 : q11EdgeS001G002082F01AtanDown = N3.frac (21010276747) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21010276747 : Int) * (21010276747 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (441431728985528902009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G002082F01AtanDown * q11EdgeS001G002082F01AtanDown) = N3.frac (441431728985528902009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082F01AtanDown ^ 2) = (q11EdgeS001G002082F01AtanDown * q11EdgeS001G002082F01AtanDown) := pow_two q11EdgeS001G002082F01AtanDown
  have hBridge10 : (q11EdgeS001G002082F01AtanDown ^ 2) = N3.frac (441431728985528902009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (194861971355153437386818299799065124236081 : Int) * (441431728985528902009 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (86018256928833988243756583433876539787028752991038082831186729 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G002082F01AtanP2 * (q11EdgeS001G002082F01AtanDown ^ 2)) = N3.frac (86018256928833988243756583433876539787028752991038082831186729) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (86018256928833988243756583433876539787028752991038082831186729 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (86018256928833988243756583433876539787028752991038082831186729 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G002082F01AtanP2 * (q11EdgeS001G002082F01AtanDown ^ 2)) = q11EdgeS001G002082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082F01AtanDown ^ 2) 2 q11EdgeS001G002082F01AtanP2 q11EdgeS001G002082F01AtanP3 q11EdgeS001G002082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_90fbc9646024f6cd : q11EdgeS001G002082F01AtanP4 = N3.frac (37971187880416638759374970723102134617902399529293759053748126462861563133822238561) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G002082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082F01AtanP4_exact : (q11EdgeS001G002082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G002082F01AtanP4 := by
  have hBridge1 : q11EdgeS001G002082F01AtanP4 = N3.frac (37971187880416638759374970723102134617902399529293759053748126462861563133822238561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_90fbc9646024f6cd
  have hBridge2 : q11EdgeS001G002082F01AtanP3 = N3.frac (86018256928833988243756583433876539787028752991038082831186729) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f33238c7c75176b0
  have hBridge3 : q11EdgeS001G002082F01AtanDown = N3.frac (21010276747) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21010276747 : Int) * (21010276747 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (441431728985528902009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G002082F01AtanDown * q11EdgeS001G002082F01AtanDown) = N3.frac (441431728985528902009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082F01AtanDown ^ 2) = (q11EdgeS001G002082F01AtanDown * q11EdgeS001G002082F01AtanDown) := pow_two q11EdgeS001G002082F01AtanDown
  have hBridge10 : (q11EdgeS001G002082F01AtanDown ^ 2) = N3.frac (441431728985528902009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (86018256928833988243756583433876539787028752991038082831186729 : Int) * (441431728985528902009 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (37971187880416638759374970723102134617902399529293759053748126462861563133822238561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G002082F01AtanP3 * (q11EdgeS001G002082F01AtanDown ^ 2)) = N3.frac (37971187880416638759374970723102134617902399529293759053748126462861563133822238561) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (37971187880416638759374970723102134617902399529293759053748126462861563133822238561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (37971187880416638759374970723102134617902399529293759053748126462861563133822238561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G002082F01AtanP3 * (q11EdgeS001G002082F01AtanDown ^ 2)) = q11EdgeS001G002082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082F01AtanDown ^ 2) 3 q11EdgeS001G002082F01AtanP3 q11EdgeS001G002082F01AtanP4 q11EdgeS001G002082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1f758f2fb554fcb0 : q11EdgeS001G002082F01AtanP5 = N3.frac (16761687117686677307267127516229591656724643459907991241542997132720101527929079244255727308408790169049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G002082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082F01AtanP5_exact : (q11EdgeS001G002082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G002082F01AtanP5 := by
  have hBridge1 : q11EdgeS001G002082F01AtanP5 = N3.frac (16761687117686677307267127516229591656724643459907991241542997132720101527929079244255727308408790169049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1f758f2fb554fcb0
  have hBridge2 : q11EdgeS001G002082F01AtanP4 = N3.frac (37971187880416638759374970723102134617902399529293759053748126462861563133822238561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_90fbc9646024f6cd
  have hBridge3 : q11EdgeS001G002082F01AtanDown = N3.frac (21010276747) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21010276747 : Int) * (21010276747 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (441431728985528902009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G002082F01AtanDown * q11EdgeS001G002082F01AtanDown) = N3.frac (441431728985528902009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082F01AtanDown ^ 2) = (q11EdgeS001G002082F01AtanDown * q11EdgeS001G002082F01AtanDown) := pow_two q11EdgeS001G002082F01AtanDown
  have hBridge10 : (q11EdgeS001G002082F01AtanDown ^ 2) = N3.frac (441431728985528902009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (37971187880416638759374970723102134617902399529293759053748126462861563133822238561 : Int) * (441431728985528902009 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (16761687117686677307267127516229591656724643459907991241542997132720101527929079244255727308408790169049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G002082F01AtanP4 * (q11EdgeS001G002082F01AtanDown ^ 2)) = N3.frac (16761687117686677307267127516229591656724643459907991241542997132720101527929079244255727308408790169049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16761687117686677307267127516229591656724643459907991241542997132720101527929079244255727308408790169049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (16761687117686677307267127516229591656724643459907991241542997132720101527929079244255727308408790169049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G002082F01AtanP4 * (q11EdgeS001G002082F01AtanDown ^ 2)) = q11EdgeS001G002082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082F01AtanDown ^ 2) 4 q11EdgeS001G002082F01AtanP4 q11EdgeS001G002082F01AtanP5 q11EdgeS001G002082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b7db9b0d1cd4adb1 : q11EdgeS001G002082F01AtanP6 = N3.frac (7399140525074896427237466107804045587291482975697348405058316031038338428981850618583688494861379629378544074898934465719441) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G002082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082F01AtanP6_exact : (q11EdgeS001G002082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G002082F01AtanP6 := by
  have hBridge1 : q11EdgeS001G002082F01AtanP6 = N3.frac (7399140525074896427237466107804045587291482975697348405058316031038338428981850618583688494861379629378544074898934465719441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_b7db9b0d1cd4adb1
  have hBridge2 : q11EdgeS001G002082F01AtanP5 = N3.frac (16761687117686677307267127516229591656724643459907991241542997132720101527929079244255727308408790169049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1f758f2fb554fcb0
  have hBridge3 : q11EdgeS001G002082F01AtanDown = N3.frac (21010276747) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21010276747 : Int) * (21010276747 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (441431728985528902009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G002082F01AtanDown * q11EdgeS001G002082F01AtanDown) = N3.frac (441431728985528902009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082F01AtanDown ^ 2) = (q11EdgeS001G002082F01AtanDown * q11EdgeS001G002082F01AtanDown) := pow_two q11EdgeS001G002082F01AtanDown
  have hBridge10 : (q11EdgeS001G002082F01AtanDown ^ 2) = N3.frac (441431728985528902009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16761687117686677307267127516229591656724643459907991241542997132720101527929079244255727308408790169049 : Int) * (441431728985528902009 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (7399140525074896427237466107804045587291482975697348405058316031038338428981850618583688494861379629378544074898934465719441 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G002082F01AtanP5 * (q11EdgeS001G002082F01AtanDown ^ 2)) = N3.frac (7399140525074896427237466107804045587291482975697348405058316031038338428981850618583688494861379629378544074898934465719441) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7399140525074896427237466107804045587291482975697348405058316031038338428981850618583688494861379629378544074898934465719441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (7399140525074896427237466107804045587291482975697348405058316031038338428981850618583688494861379629378544074898934465719441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G002082F01AtanP5 * (q11EdgeS001G002082F01AtanDown ^ 2)) = q11EdgeS001G002082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082F01AtanDown ^ 2) 5 q11EdgeS001G002082F01AtanP5 q11EdgeS001G002082F01AtanP6 q11EdgeS001G002082F01AtanP5_exact hBridge19
def q11EdgeS001G002082F01AtanSeries : QI := ⟨((2954088019388496885989664777728595950254838438593710043858208332872675681321247392213577758812445667267139350125021220274390877385841172874047486161823661793773 : Rat) / (45045 * 2 ^ 520)), ((2954088019529116049439725971662723839086063256367626779018801881913211208299131437310901402946633336116105375070563171277523856227444943443139688509731702070803 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G002082F01AtanShifted : QI := ⟨((2954088019388496885989664777728595950254838438593710043858208332872675681321247392213577758812445667267139350125021220274390877385841172874047486161823661793773 : Rat) / (45045 * 2 ^ 520)), ((2954088019529116049439725971662723839086063256367626779018801881913211208299131437310901402946633336116105375070563171277523856227444943443139688509731702070803 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G002082F01AtanPositive : QI := ⟨((4575929838239532933025238600686324247067381022770828465359088717037533776137631335516859331115854977771927471540540407027539849130088719812256865683608050053237637175188968057 : Rat) / (859165191650390625 * 2 ^ 520)), ((4575929838242215030731520705568289620590323072207597381085566298667819487567099834917853739263181565659092880103763864403552913699717948570015914187894360837165049070195780999 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G002082F01AtanValue : QI := ⟨((1706101106127 : Rat) / 1099511627776), ((1706101106129 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_a05fa9480dd9f7e0 : q11EdgeS001G002082F01AtanSeries.lo = N3.frac (2954088019388496885989664777728595950254838438593710043858208332872675681321247392213577758812445667267139350125021220274390877385841172874047486161823661793773) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G002082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7e608e764f4c4a9d : q11EdgeS001G002082F01AtanSeries.hi = N3.frac (2954088019529116049439725971662723839086063256367626779018801881913211208299131437310901402946633336116105375070563171277523856227444943443139688509731702070803) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G002082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082F01AtanSeries_exact : atser q11EdgeS001G002082F01AtanRatio = q11EdgeS001G002082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G002082F01AtanRatio q11EdgeS001G002082F01AtanDown q11EdgeS001G002082F01AtanUp q11EdgeS001G002082F01AtanH0 q11EdgeS001G002082F01AtanP6 q11EdgeS001G002082F01AtanSeries
    q11EdgeS001G002082F01AtanDown_exact q11EdgeS001G002082F01AtanUp_exact q11EdgeS001G002082F01AtanH0_exact q11EdgeS001G002082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G002082F01AtanDown = N3.frac (21010276747) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G002082F01AtanUp = N3.frac (5252569187) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G002082F01AtanH0 = N3.frac (8946407025322636356731250348672559773320562267498359447127363777578507181447552345003697007086648298547981120008406580542973) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_750669b43cfec156
  have hBridge7 : q11EdgeS001G002082F01AtanP6 = N3.frac (7399140525074896427237466107804045587291482975697348405058316031038338428981850618583688494861379629378544074898934465719441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_b7db9b0d1cd4adb1
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (21010276747 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21010276747 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G002082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (21010276747 : Int) * (8946407025322636356731250348672559773320562267498359447127363777578507181447552345003697007086648298547981120008406580542973 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (187966487493333626818567386128950724922364600385786375352627827123467789401340018834296496857026100961149761589507641223703808256148831 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G002082F01AtanDown * q11EdgeS001G002082F01AtanH0) = N3.frac (187966487493333626818567386128950724922364600385786375352627827123467789401340018834296496857026100961149761589507641223703808256148831) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (21010276747 : Int) * (7399140525074896427237466107804045587291482975697348405058316031038338428981850618583688494861379629378544074898934465719441 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (155457990121766466838620711611995934235198203475440365304354274485902132159953886936656436457077473415471502637563709180182039868138427 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G002082F01AtanDown * q11EdgeS001G002082F01AtanP6) = N3.frac (155457990121766466838620711611995934235198203475440365304354274485902132159953886936656436457077473415471502637563709180182039868138427) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (155457990121766466838620711611995934235198203475440365304354274485902132159953886936656436457077473415471502637563709180182039868138427 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (155457990121766466838620711611995934235198203475440365304354274485902132159953886936656436457077473415471502637563709180182039868138427 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G002082F01AtanDown * q11EdgeS001G002082F01AtanP6) / (13 : Rat)) = N3.frac (155457990121766466838620711611995934235198203475440365304354274485902132159953886936656436457077473415471502637563709180182039868138427) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((187966487493333626818567386128950724922364600385786375352627827123467789401340018834296496857026100961149761589507641223703808256148831 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (155457990121766466838620711611995934235198203475440365304354274485902132159953886936656436457077473415471502637563709180182039868138427 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2954088019388496885989664777728595950254838438593710043858208332872675681321247392213577758812445667267139350125021220274390877385841172874047486161823661793773 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G002082F01AtanDown * q11EdgeS001G002082F01AtanH0) - ((q11EdgeS001G002082F01AtanDown * q11EdgeS001G002082F01AtanP6) / (13 : Rat))) = N3.frac (2954088019388496885989664777728595950254838438593710043858208332872675681321247392213577758812445667267139350125021220274390877385841172874047486161823661793773) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((187966487493333626818567386128950724922364600385786375352627827123467789401340018834296496857026100961149761589507641223703808256148831 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (155457990121766466838620711611995934235198203475440365304354274485902132159953886936656436457077473415471502637563709180182039868138427 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2954088019388496885990742101600139791870030080125181175682458256422760483052806567335765060588314147703610379229668767165160094899119489378666147698109861092883 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G002082F01AtanDown * q11EdgeS001G002082F01AtanH0) + ((q11EdgeS001G002082F01AtanDown * q11EdgeS001G002082F01AtanP6) / (13 : Rat))) = N3.frac (2954088019388496885990742101600139791870030080125181175682458256422760483052806567335765060588314147703610379229668767165160094899119489378666147698109861092883) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((5252569187 : Int) * 1099511627776 - (21010276747 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G002082F01AtanUp - q11EdgeS001G002082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((2954088019388496885990742101600139791870030080125181175682458256422760483052806567335765060588314147703610379229668767165160094899119489378666147698109861092883 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2954088019529116049439725971662723839086063256367626779018801881913211208299131437310901402946633336116105375070563171277523856227444943443139688509731702070803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G002082F01AtanDown * q11EdgeS001G002082F01AtanH0) + ((q11EdgeS001G002082F01AtanDown * q11EdgeS001G002082F01AtanP6) / (13 : Rat))) + (q11EdgeS001G002082F01AtanUp - q11EdgeS001G002082F01AtanDown)) = N3.frac (2954088019529116049439725971662723839086063256367626779018801881913211208299131437310901402946633336116105375070563171277523856227444943443139688509731702070803) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G002082F01AtanSeries.lo = N3.frac (2954088019388496885989664777728595950254838438593710043858208332872675681321247392213577758812445667267139350125021220274390877385841172874047486161823661793773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a05fa9480dd9f7e0
  have hBridge52 : q11EdgeS001G002082F01AtanSeries.hi = N3.frac (2954088019529116049439725971662723839086063256367626779018801881913211208299131437310901402946633336116105375070563171277523856227444943443139688509731702070803) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7e608e764f4c4a9d
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (2954088019388496885989664777728595950254838438593710043858208332872675681321247392213577758812445667267139350125021220274390877385841172874047486161823661793773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2954088019388496885989664777728595950254838438593710043858208332872675681321247392213577758812445667267139350125021220274390877385841172874047486161823661793773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G002082F01AtanDown * q11EdgeS001G002082F01AtanH0) - ((q11EdgeS001G002082F01AtanDown * q11EdgeS001G002082F01AtanP6) / (13 : Rat))) = q11EdgeS001G002082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (2954088019529116049439725971662723839086063256367626779018801881913211208299131437310901402946633336116105375070563171277523856227444943443139688509731702070803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2954088019529116049439725971662723839086063256367626779018801881913211208299131437310901402946633336116105375070563171277523856227444943443139688509731702070803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G002082F01AtanDown * q11EdgeS001G002082F01AtanH0) + ((q11EdgeS001G002082F01AtanDown * q11EdgeS001G002082F01AtanP6) / (13 : Rat))) + (q11EdgeS001G002082F01AtanUp - q11EdgeS001G002082F01AtanDown)) = q11EdgeS001G002082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_4005affbe32856ac : q11EdgeS001G002082F01AtanShifted.lo = N3.frac (2954088019388496885989664777728595950254838438593710043858208332872675681321247392213577758812445667267139350125021220274390877385841172874047486161823661793773) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G002082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_399cabb665d5fe0a : q11EdgeS001G002082F01AtanShifted.hi = N3.frac (2954088019529116049439725971662723839086063256367626779018801881913211208299131437310901402946633336116105375070563171277523856227444943443139688509731702070803) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G002082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082F01AtanShifted_exact : atanS q11EdgeS001G002082F01AtanReduced = q11EdgeS001G002082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G002082F01AtanReduced q11EdgeS001G002082F01AtanRatio q11EdgeS001G002082F01AtanIndex q11EdgeS001G002082F01AtanSeries q11EdgeS001G002082F01AtanShifted
    q11EdgeS001G002082F01AtanIndex_exact q11EdgeS001G002082F01AtanRatio_exact q11EdgeS001G002082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G002082F01AtanSeries.lo = N3.frac (2954088019388496885989664777728595950254838438593710043858208332872675681321247392213577758812445667267139350125021220274390877385841172874047486161823661793773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a05fa9480dd9f7e0
  have hBridge5 : q11EdgeS001G002082F01AtanSeries.hi = N3.frac (2954088019529116049439725971662723839086063256367626779018801881913211208299131437310901402946633336116105375070563171277523856227444943443139688509731702070803) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7e608e764f4c4a9d
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (2954088019388496885989664777728595950254838438593710043858208332872675681321247392213577758812445667267139350125021220274390877385841172874047486161823661793773 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2954088019388496885989664777728595950254838438593710043858208332872675681321247392213577758812445667267139350125021220274390877385841172874047486161823661793773 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G002082F01AtanSeries.lo) = N3.frac (2954088019388496885989664777728595950254838438593710043858208332872675681321247392213577758812445667267139350125021220274390877385841172874047486161823661793773) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (2954088019529116049439725971662723839086063256367626779018801881913211208299131437310901402946633336116105375070563171277523856227444943443139688509731702070803 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2954088019529116049439725971662723839086063256367626779018801881913211208299131437310901402946633336116105375070563171277523856227444943443139688509731702070803 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G002082F01AtanSeries.hi) = N3.frac (2954088019529116049439725971662723839086063256367626779018801881913211208299131437310901402946633336116105375070563171277523856227444943443139688509731702070803) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G002082F01AtanShifted.lo = N3.frac (2954088019388496885989664777728595950254838438593710043858208332872675681321247392213577758812445667267139350125021220274390877385841172874047486161823661793773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4005affbe32856ac
  have hBridge17 : q11EdgeS001G002082F01AtanShifted.hi = N3.frac (2954088019529116049439725971662723839086063256367626779018801881913211208299131437310901402946633336116105375070563171277523856227444943443139688509731702070803) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_399cabb665d5fe0a
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (2954088019388496885989664777728595950254838438593710043858208332872675681321247392213577758812445667267139350125021220274390877385841172874047486161823661793773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2954088019388496885989664777728595950254838438593710043858208332872675681321247392213577758812445667267139350125021220274390877385841172874047486161823661793773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G002082F01AtanSeries.lo) = q11EdgeS001G002082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (2954088019529116049439725971662723839086063256367626779018801881913211208299131437310901402946633336116105375070563171277523856227444943443139688509731702070803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2954088019529116049439725971662723839086063256367626779018801881913211208299131437310901402946633336116105375070563171277523856227444943443139688509731702070803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G002082F01AtanSeries.hi) = q11EdgeS001G002082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G002082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_06963df4c9d83691 : q11EdgeS001G002082F01AtanPositive.lo = N3.frac (4575929838239532933025238600686324247067381022770828465359088717037533776137631335516859331115854977771927471540540407027539849130088719812256865683608050053237637175188968057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G002082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_474fed60011b23ba : q11EdgeS001G002082F01AtanPositive.hi = N3.frac (4575929838242215030731520705568289620590323072207597381085566298667819487567099834917853739263181565659092880103763864403552913699717948570015914187894360837165049070195780999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G002082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082F01AtanPositive_exact : atanP q11EdgeS001G002082F01AtanMagnitude = q11EdgeS001G002082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G002082F01AtanMagnitude q11EdgeS001G002082F01AtanReduced q11EdgeS001G002082F01AtanShifted q11EdgeS001G002082F01AtanPositive
    q11EdgeS001G002082F01AtanReduced_exact q11EdgeS001G002082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G002082F01AtanMagnitude = N3.frac (4884794092631196255709) (93342237725000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (93342237725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93342237724999999999 rfl
  have hInt7 : (1 : Int) * 93342237725000000000 < (4884794092631196255709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4791451854906196255708 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G002082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G002082F01AtanShifted.lo = N3.frac (2954088019388496885989664777728595950254838438593710043858208332872675681321247392213577758812445667267139350125021220274390877385841172874047486161823661793773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4005affbe32856ac
  have hBridge24 : q11EdgeS001G002082F01AtanShifted.hi = N3.frac (2954088019529116049439725971662723839086063256367626779018801881913211208299131437310901402946633336116105375070563171277523856227444943443139688509731702070803) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_399cabb665d5fe0a
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (2954088019529116049439725971662723839086063256367626779018801881913211208299131437310901402946633336116105375070563171277523856227444943443139688509731702070803 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4575929838239532933025238600686324247067381022770828465359088717037533776137631335516859331115854977771927471540540407027539849130088719812256865683608050053237637175188968057 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G002082F01AtanShifted.hi) = N3.frac (4575929838239532933025238600686324247067381022770828465359088717037533776137631335516859331115854977771927471540540407027539849130088719812256865683608050053237637175188968057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (2954088019388496885989664777728595950254838438593710043858208332872675681321247392213577758812445667267139350125021220274390877385841172874047486161823661793773 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4575929838242215030731520705568289620590323072207597381085566298667819487567099834917853739263181565659092880103763864403552913699717948570015914187894360837165049070195780999 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G002082F01AtanShifted.lo) = N3.frac (4575929838242215030731520705568289620590323072207597381085566298667819487567099834917853739263181565659092880103763864403552913699717948570015914187894360837165049070195780999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G002082F01AtanPositive.lo = N3.frac (4575929838239532933025238600686324247067381022770828465359088717037533776137631335516859331115854977771927471540540407027539849130088719812256865683608050053237637175188968057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_06963df4c9d83691
  have hBridge46 : q11EdgeS001G002082F01AtanPositive.hi = N3.frac (4575929838242215030731520705568289620590323072207597381085566298667819487567099834917853739263181565659092880103763864403552913699717948570015914187894360837165049070195780999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_474fed60011b23ba
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4575929838239532933025238600686324247067381022770828465359088717037533776137631335516859331115854977771927471540540407027539849130088719812256865683608050053237637175188968057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4575929838239532933025238600686324247067381022770828465359088717037533776137631335516859331115854977771927471540540407027539849130088719812256865683608050053237637175188968057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G002082F01AtanShifted.hi) = q11EdgeS001G002082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4575929838242215030731520705568289620590323072207597381085566298667819487567099834917853739263181565659092880103763864403552913699717948570015914187894360837165049070195780999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4575929838242215030731520705568289620590323072207597381085566298667819487567099834917853739263181565659092880103763864403552913699717948570015914187894360837165049070195780999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G002082F01AtanShifted.lo) = q11EdgeS001G002082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G002082F01AtanValue_exact : atanI q11EdgeS001G002082F01AtanArgument = q11EdgeS001G002082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G002082F01AtanArgument q11EdgeS001G002082F01AtanMagnitude q11EdgeS001G002082F01AtanPositive q11EdgeS001G002082F01AtanValue
    q11EdgeS001G002082F01AtanMagnitude_exact q11EdgeS001G002082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G002082F01AtanArgument = N3.frac (4884794092631196255709) (93342237725000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (93342237725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93342237724999999999 rfl
  have hInt7 : (0 : Int) * 93342237725000000000 ≤ (4884794092631196255709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4884794092631196255709 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G002082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G002082F01AtanPositive.lo = N3.frac (4575929838239532933025238600686324247067381022770828465359088717037533776137631335516859331115854977771927471540540407027539849130088719812256865683608050053237637175188968057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_06963df4c9d83691
  have hBridge10 : q11EdgeS001G002082F01AtanPositive.hi = N3.frac (4575929838242215030731520705568289620590323072207597381085566298667819487567099834917853739263181565659092880103763864403552913699717948570015914187894360837165049070195780999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_474fed60011b23ba
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1706101106127 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4575929838239532933025238600686324247067381022770828465359088717037533776137631335516859331115854977771927471540540407027539849130088719812256865683608050053237637175188968057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2685092569551908403613474871694585482622436651201730901929636893977866736888360324202315783478940276806576360531107428932193262723190600055491939068185032640112748749737951232 rfl
  have hInt13 : (4575929838239532933025238600686324247067381022770828465359088717037533776137631335516859331115854977771927471540540407027539849130088719812256865683608050053237637175188968057 : Int) * 1099511627776 < ((1706101106127 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 263905029101725807081407726177398593609536168078466166915860299539940200292610982292022242697466778370657453199411439040010563698997550546251731437083805759887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G002082F01AtanPositive.lo) = N3.frac (1706101106127) 1099511627776 := root129_rdn_cert (1706101106127 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1706101106129 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4575929838242215030731520705568289620590323072207597381085566298667819487567099834917853739263181565659092880103763864403552913699717948570015914187894360837165049070195780999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2685092585786787272747896462100465863129718348299465194171498094229177390610831672848750827803696209539255575927266882955215640532124260394527951752767465145878453218101428223 rfl
  have hInt17 : (4575929838242215030731520705568289620590323072207597381085566298667819487567099834917853739263181565659092880103763864403552913699717948570015914187894360837165049070195780999 : Int) * 1099511627776 ≤ (1706101106129 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 263905012866846937946986135771518213102254470980731874673999099288629546570139633645587198372710845637978237803251985016988185890063890207215718752501373254121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G002082F01AtanPositive.hi) = N3.frac (1706101106129) 1099511627776 := root129_rup_cert (1706101106129 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G002082F01AtanValue.lo = N3.frac (1706101106127) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G002082F01AtanValue.hi = N3.frac (1706101106129) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1706101106127 : Int) * 1099511627776 = (1706101106127 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G002082F01AtanPositive.lo) = q11EdgeS001G002082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1706101106129 : Int) * 1099511627776 = (1706101106129 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G002082F01AtanPositive.hi) = q11EdgeS001G002082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G002082F01 : EV := ⟨⟨((840733174095 : Rat) / 549755813888), ((1681466348195 : Rat) / 1099511627776)⟩, ⟨((2995296970165 : Rat) / 2199023255552), ((2995296970167 : Rat) / 2199023255552)⟩, ⟨((1706101106127 : Rat) / 1099511627776), ((1706101106129 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G002082F01AtU_exact : edge q11EdgeS001G002082F01U q11EdgeS001G002082Y = q11EdgeS001G002082F01 := by
  refine q11Edge082_exact q11EdgeS001G002082F01U q11EdgeS001G002082Y q11EdgeS001G002082F01LogArgument q11EdgeS001G002082F01AtanArgument q11EdgeS001G002082F01LogValue q11EdgeS001G002082F01AtanValue q11EdgeS001G002082F01
    q11EdgeS001G002082F01LogArgument_exact q11EdgeS001G002082F01AtanArgument_exact q11EdgeS001G002082F01LogValue_exact q11EdgeS001G002082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G002082F01U = N3.frac (4884794092631196255709) (1251329154416355205000) := rfl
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
  have hInt18 : (0 : Int) * 1251329154416355205000 ≤ (4884794092631196255709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4884794092631196255709 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G002082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250265830883271041 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250265830883271040 rfl
  have hInt22 : (0 : Int) * 250265830883271041 ≤ (18668447545000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18668447545000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G002082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G002082F01LogValue.lo = N3.frac (2995296970165) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G002082F01LogValue.hi = N3.frac (2995296970167) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2995296970165 : Int) * (2199023255552 : Int) = (2995296970165 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082F01LogValue.lo) = N3.frac (2995296970165) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2995296970167 : Int) * (2199023255552 : Int) = (2995296970167 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082F01LogValue.hi) = N3.frac (2995296970167) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G002082F01AtanValue.lo = N3.frac (1706101106127) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G002082F01AtanValue.hi = N3.frac (1706101106129) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2995296970165 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (796273714613 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082F01LogValue.lo) - (1 : Rat)) = N3.frac (796273714613) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1251329154416355205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2751701910911784741373120348160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4884794092631196255709 : Int) * (796273714613 : Int) * (2751701910911784741373120348160000 : Int) = (3889633137259081453579222437975617 : Int) * 1251329154416355205000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G002082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082F01LogValue.lo) - (1 : Rat))) = N3.frac (3889633137259081453579222437975617) (2751701910911784741373120348160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250265830883271041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4299534235799663658395500544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (18668447545000000 : Int) * (1706101106127 : Int) * (4299534235799663658395500544 : Int) = (497660296971849650128359375 : Int) * 250265830883271041 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G002082Y * q11EdgeS001G002082F01AtanValue.lo) = N3.frac (497660296971849650128359375) (4299534235799663658395500544) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2751701910911784741373120348160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4299534235799663658395500544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2751701910911784741373120348160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((3889633137259081453579222437975617 : Int) * 4299534235799663658395500544 + (497660296971849650128359375 : Int) * 2751701910911784741373120348160000) * (2751701910911784741373120348160000 : Int) = (4208135727321065229661372437975617 : Int) * 2751701910911784741373120348160000 * 4299534235799663658395500544 := rfl
  have hBridge57 : ((q11EdgeS001G002082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G002082Y * q11EdgeS001G002082F01AtanValue.lo)) = N3.frac (4208135727321065229661372437975617) (2751701910911784741373120348160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2995296970167 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (796273714615 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082F01LogValue.hi) - (1 : Rat)) = N3.frac (796273714615) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1251329154416355205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (550340382182356948274624069632000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (4884794092631196255709 : Int) * (796273714615 : Int) * (550340382182356948274624069632000 : Int) = (777926627453770208352896966097407 : Int) * 1251329154416355205000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G002082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082F01LogValue.hi) - (1 : Rat))) = N3.frac (777926627453770208352896966097407) (550340382182356948274624069632000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250265830883271041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4299534235799663658395500544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (18668447545000000 : Int) * (1706101106129 : Int) * (4299534235799663658395500544 : Int) = (497660296972433039114140625 : Int) * 250265830883271041 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G002082Y * q11EdgeS001G002082F01AtanValue.hi) = N3.frac (497660296972433039114140625) (4299534235799663658395500544) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (550340382182356948274624069632000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4299534235799663658395500544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (550340382182356948274624069632000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((777926627453770208352896966097407 : Int) * 4299534235799663658395500544 + (497660296972433039114140625 : Int) * 550340382182356948274624069632000) * (550340382182356948274624069632000 : Int) = (841627145466241637359506966097407 : Int) * 550340382182356948274624069632000 * 4299534235799663658395500544 := rfl
  have hBridge77 : ((q11EdgeS001G002082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G002082Y * q11EdgeS001G002082F01AtanValue.hi)) = N3.frac (841627145466241637359506966097407) (550340382182356948274624069632000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2751701910911784741373120348160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1681466348190 : Int) * 2751701910911784741373120348160000 ≤ (4208135727321065229661372437975617 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 842704127226608502775660037537792 rfl
  have hInt80 : (4208135727321065229661372437975617 : Int) * 1099511627776 < ((1681466348190 : Int)+1) * 2751701910911784741373120348160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1908997783685176238597460310622207 rfl
  have hBridge81 : (rdn ((q11EdgeS001G002082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G002082Y * q11EdgeS001G002082F01AtanValue.lo))) = N3.frac (1681466348190) 1099511627776 := root129_rdn_cert (1681466348190 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (550340382182356948274624069632000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1681466348195 : Int)-1) * 550340382182356948274624069632000 < (841627145466241637359506966097407 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 197639158964715400277403298168831 rfl
  have hInt84 : (841627145466241637359506966097407 : Int) * 1099511627776 ≤ (1681466348195 : Int) * 550340382182356948274624069632000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 352701223217641547997220771463168 rfl
  have hBridge85 : (rup ((q11EdgeS001G002082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G002082Y * q11EdgeS001G002082F01AtanValue.hi))) = N3.frac (1681466348195) 1099511627776 := root129_rup_cert (1681466348195 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G002082F01.g.lo = N3.frac (840733174095) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1681466348190 : Int) * 549755813888 = (840733174095 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G002082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G002082Y * q11EdgeS001G002082F01AtanValue.lo))) = q11EdgeS001G002082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G002082F01.g.hi = N3.frac (1681466348195) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1681466348195 : Int) * 1099511627776 = (1681466348195 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G002082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G002082Y * q11EdgeS001G002082F01AtanValue.hi))) = q11EdgeS001G002082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G002082F01.l.lo = N3.frac (2995296970165) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2995296970165 : Int) * 2199023255552 = (2995296970165 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082F01LogValue.lo) = q11EdgeS001G002082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G002082F01.l.hi = N3.frac (2995296970167) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2995296970167 : Int) * 2199023255552 = (2995296970167 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082F01LogValue.hi) = q11EdgeS001G002082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G002082F01.a.lo = N3.frac (1706101106127) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1706101106127 : Int) * 1099511627776 = (1706101106127 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G002082F01AtanValue.lo = q11EdgeS001G002082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G002082F01.a.hi = N3.frac (1706101106129) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1706101106129 : Int) * 1099511627776 = (1706101106129 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G002082F01AtanValue.hi = q11EdgeS001G002082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G002082F01_exact : edge (q11EdgeS001G002082X + frequencyEdge 1) q11EdgeS001G002082Y = q11EdgeS001G002082F01 := by
  rw [q11EdgeS001G002082F01U_exact]
  exact q11EdgeS001G002082F01AtU_exact

end Li2Lean.P0.Q11Data
end
