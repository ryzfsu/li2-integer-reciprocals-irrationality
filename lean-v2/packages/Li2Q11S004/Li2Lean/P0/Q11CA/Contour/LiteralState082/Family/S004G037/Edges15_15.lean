/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G037.Coordinates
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
def q11EdgeS004G037082E2U : Rat := ((-2163307026868609268279 : Rat) / 6951124093976657645000)
def q11EdgeS004G037082E2LogArgument : Rat := ((55839346598614053523310341317448179795621841 : Rat) / 48318126169862809623498142125536946025000000)
def q11EdgeS004G037082E2AtanArgument : Rat := ((-2163307026868609268279 : Rat) / 7152583400850000000000)
theorem q11EdgeS004G037082E2U_exact : q11EdgeS004G037082X - 2 = q11EdgeS004G037082E2U := by
  have hBridge1 : q11EdgeS004G037082X = N3.frac (11738941161084706021721) (6951124093976657645000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (6951124093976657645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6951124093976657645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11738941161084706021721 : Int) * 1 - (2 : Int) * 6951124093976657645000) * (6951124093976657645000 : Int) = (-2163307026868609268279 : Int) * 6951124093976657645000 * 1 := rfl
  have hBridge7 : (q11EdgeS004G037082X - (2 : Rat)) = N3.frac (-2163307026868609268279) (6951124093976657645000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G037082E2U = N3.frac (-2163307026868609268279) (6951124093976657645000) := rfl
  have hInt9 : (6951124093976657645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6951124093976657645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (-2163307026868609268279 : Int) * 6951124093976657645000 = (-2163307026868609268279 : Int) * 6951124093976657645000 := rfl
  have hBridge12 : (q11EdgeS004G037082X - (2 : Rat)) = q11EdgeS004G037082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G037082E2LogArgument_exact : q11EdgeS004G037082E2U ^ 2 + q11EdgeS004G037082Y ^ 2 = q11EdgeS004G037082E2LogArgument := by
  have hBridge1 : q11EdgeS004G037082E2U = N3.frac (-2163307026868609268279) (6951124093976657645000) := rfl
  have hInt2 : (6951124093976657645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (6951124093976657645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (48318126169862809623498142125536946025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-2163307026868609268279 : Int) * (-2163307026868609268279 : Int) * (48318126169862809623498142125536946025000000 : Int) = (4679897292499101742587841317448179795621841 : Int) * 6951124093976657645000 * 6951124093976657645000 := rfl
  have hBridge6 : (q11EdgeS004G037082E2U * q11EdgeS004G037082E2U) = N3.frac (4679897292499101742587841317448179795621841) (48318126169862809623498142125536946025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082E2U ^ 2) = (q11EdgeS004G037082E2U * q11EdgeS004G037082E2U) := pow_two q11EdgeS004G037082E2U
  have hBridge8 : (q11EdgeS004G037082E2U ^ 2) = N3.frac (4679897292499101742587841317448179795621841) (48318126169862809623498142125536946025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082Y = N3.frac (1430516680170000000) (1390224818795331529) := rfl
  have hInt10 : (1390224818795331529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1390224818795331529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1932725046794512384939925685021477841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1430516680170000000 : Int) * (1430516680170000000 : Int) * (1932725046794512384939925685021477841 : Int) = (2046377972244598071228900000000000000 : Int) * 1390224818795331529 * 1390224818795331529 := rfl
  have hBridge14 : (q11EdgeS004G037082Y * q11EdgeS004G037082Y) = N3.frac (2046377972244598071228900000000000000) (1932725046794512384939925685021477841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G037082Y ^ 2) = (q11EdgeS004G037082Y * q11EdgeS004G037082Y) := pow_two q11EdgeS004G037082Y
  have hBridge16 : (q11EdgeS004G037082Y ^ 2) = N3.frac (2046377972244598071228900000000000000) (1932725046794512384939925685021477841) := hBridge15.trans hBridge14
  have hInt17 : (48318126169862809623498142125536946025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1932725046794512384939925685021477841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (48318126169862809623498142125536946025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((4679897292499101742587841317448179795621841 : Int) * 1932725046794512384939925685021477841 + (2046377972244598071228900000000000000 : Int) * 48318126169862809623498142125536946025000000) * (48318126169862809623498142125536946025000000 : Int) = (55839346598614053523310341317448179795621841 : Int) * 48318126169862809623498142125536946025000000 * 1932725046794512384939925685021477841 := rfl
  have hBridge21 : ((q11EdgeS004G037082E2U ^ 2) + (q11EdgeS004G037082Y ^ 2)) = N3.frac (55839346598614053523310341317448179795621841) (48318126169862809623498142125536946025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G037082E2LogArgument = N3.frac (55839346598614053523310341317448179795621841) (48318126169862809623498142125536946025000000) := rfl
  have hInt23 : (48318126169862809623498142125536946025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (48318126169862809623498142125536946025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (55839346598614053523310341317448179795621841 : Int) * 48318126169862809623498142125536946025000000 = (55839346598614053523310341317448179795621841 : Int) * 48318126169862809623498142125536946025000000 := rfl
  have hBridge26 : ((q11EdgeS004G037082E2U ^ 2) + (q11EdgeS004G037082Y ^ 2)) = q11EdgeS004G037082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G037082E2AtanArgument_exact : q11EdgeS004G037082E2U / q11EdgeS004G037082Y = q11EdgeS004G037082E2AtanArgument := by
  have hBridge1 : q11EdgeS004G037082E2U = N3.frac (-2163307026868609268279) (6951124093976657645000) := rfl
  have hBridge2 : q11EdgeS004G037082Y = N3.frac (1430516680170000000) (1390224818795331529) := rfl
  have hInt3 : (6951124093976657645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1390224818795331529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7152583400850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1430516680170000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-2163307026868609268279 : Int) * 1390224818795331529 * (7152583400850000000000 : Int) = (-2163307026868609268279 : Int) * 6951124093976657645000 * (1430516680170000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G037082E2U / q11EdgeS004G037082Y) = N3.frac (-2163307026868609268279) (7152583400850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G037082E2AtanArgument = N3.frac (-2163307026868609268279) (7152583400850000000000) := rfl
  have hInt10 : (7152583400850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7152583400850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (-2163307026868609268279 : Int) * 7152583400850000000000 = (-2163307026868609268279 : Int) * 7152583400850000000000 := rfl
  have hBridge13 : (q11EdgeS004G037082E2U / q11EdgeS004G037082Y) = q11EdgeS004G037082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G037082E2LogK : Int := 0
def q11EdgeS004G037082E2LogDown : Rat := ((1270662083557 : Rat) / 1099511627776)
def q11EdgeS004G037082E2LogUp : Rat := ((635331041779 : Rat) / 549755813888)
def q11EdgeS004G037082E2LogY : Rat := ((171150455781 : Rat) / 2370173711333)
theorem q11EdgeS004G037082E2LogK_exact : logRed q11EdgeS004G037082E2LogArgument = q11EdgeS004G037082E2LogK := by
  have hBridge1 : q11EdgeS004G037082E2LogArgument = N3.frac (55839346598614053523310341317448179795621841) (48318126169862809623498142125536946025000000) := rfl
  have hInt2 : (48318126169862809623498142125536946025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (22320468984961813044016340489698484109819761 : Int) * 55839346598614053523310341317448179795621841 + (-25794882846104309112344437404956731511269657 : Int) * 48318126169862809623498142125536946025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G037082E2LogArgument.num = (55839346598614053523310341317448179795621841 : Int) ∧ q11EdgeS004G037082E2LogArgument.den = (48318126169862809623498142125536946025000000 : Nat) := N3.canonical hInt2 (22320468984961813044016340489698484109819761) (-25794882846104309112344437404956731511269657) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 55839346598614053523310341317448179795621841 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (55839346598614053523310341317448179795621841 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 55839346598614053523310341317448179795621841 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 145 ≤ 48318126169862809623498142125536946025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (48318126169862809623498142125536946025000000 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 48318126169862809623498142125536946025000000 = 145 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (48318126169862809623498142125536946025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (48318126169862809623498142125536946025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (55839346598614053523310341317448179795621841 : Int) * 1 * (48318126169862809623498142125536946025000000 : Int) = (55839346598614053523310341317448179795621841 : Int) * 48318126169862809623498142125536946025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS004G037082E2LogArgument / pow2z (0 : Int)) = N3.frac (55839346598614053523310341317448179795621841) (48318126169862809623498142125536946025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (48318126169862809623498142125536946025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48318126169862809623498142125536946024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (55839346598614053523310341317448179795621841 : Int) * 3 ≤ (4 : Int) * 48318126169862809623498142125536946025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25754464883609077924061544549803244713134477 rfl
  have hBridge42 : (q11EdgeS004G037082E2LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (48318126169862809623498142125536946025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48318126169862809623498142125536946024999999 rfl
  have hInt45 : (2 : Int) * 48318126169862809623498142125536946025000000 ≤ (55839346598614053523310341317448179795621841 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 70881787456116541322934739701270647336865523 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G037082E2LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 145 = 0 := rfl
  have he : (Nat.log2 q11EdgeS004G037082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G037082E2LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 55839346598614053523310341317448179795621841 : Int) - (Nat.log2 48318126169862809623498142125536946025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G037082E2LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS004G037082E2LogDown_exact : rdn (q11EdgeS004G037082E2LogArgument / pow2z q11EdgeS004G037082E2LogK) = q11EdgeS004G037082E2LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G037082E2LogK = pow2z (0 : Int) := by simp only [q11EdgeS004G037082E2LogK]
  have hBridge8 : pow2z q11EdgeS004G037082E2LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082E2LogArgument = N3.frac (55839346598614053523310341317448179795621841) (48318126169862809623498142125536946025000000) := rfl
  have hInt10 : (48318126169862809623498142125536946025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (48318126169862809623498142125536946025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (55839346598614053523310341317448179795621841 : Int) * 1 * (48318126169862809623498142125536946025000000 : Int) = (55839346598614053523310341317448179795621841 : Int) * 48318126169862809623498142125536946025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS004G037082E2LogArgument / pow2z q11EdgeS004G037082E2LogK) = N3.frac (55839346598614053523310341317448179795621841) (48318126169862809623498142125536946025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (48318126169862809623498142125536946025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1270662083557 : Int) * 48318126169862809623498142125536946025000000 ≤ (55839346598614053523310341317448179795621841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22501117964361361808308024103336385122855616 rfl
  have hInt18 : (55839346598614053523310341317448179795621841 : Int) * 1099511627776 < ((1270662083557 : Int)+1) * 48318126169862809623498142125536946025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25817008205501447815190118022200560902144383 rfl
  have hBridge19 : (rdn (q11EdgeS004G037082E2LogArgument / pow2z q11EdgeS004G037082E2LogK)) = N3.frac (1270662083557) 1099511627776 := root129_rdn_cert (1270662083557 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G037082E2LogDown = N3.frac (1270662083557) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1270662083557 : Int) * 1099511627776 = (1270662083557 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G037082E2LogArgument / pow2z q11EdgeS004G037082E2LogK)) = q11EdgeS004G037082E2LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G037082E2LogUp_exact : rup (q11EdgeS004G037082E2LogArgument / pow2z q11EdgeS004G037082E2LogK) = q11EdgeS004G037082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G037082E2LogK = pow2z (0 : Int) := by simp only [q11EdgeS004G037082E2LogK]
  have hBridge8 : pow2z q11EdgeS004G037082E2LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082E2LogArgument = N3.frac (55839346598614053523310341317448179795621841) (48318126169862809623498142125536946025000000) := rfl
  have hInt10 : (48318126169862809623498142125536946025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (48318126169862809623498142125536946025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (55839346598614053523310341317448179795621841 : Int) * 1 * (48318126169862809623498142125536946025000000 : Int) = (55839346598614053523310341317448179795621841 : Int) * 48318126169862809623498142125536946025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS004G037082E2LogArgument / pow2z q11EdgeS004G037082E2LogK) = N3.frac (55839346598614053523310341317448179795621841) (48318126169862809623498142125536946025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (48318126169862809623498142125536946025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1270662083558 : Int)-1) * 48318126169862809623498142125536946025000000 < (55839346598614053523310341317448179795621841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22501117964361361808308024103336385122855615 rfl
  have hInt18 : (55839346598614053523310341317448179795621841 : Int) * 1099511627776 ≤ (1270662083558 : Int) * 48318126169862809623498142125536946025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25817008205501447815190118022200560902144384 rfl
  have hBridge19 : (rup (q11EdgeS004G037082E2LogArgument / pow2z q11EdgeS004G037082E2LogK)) = N3.frac (1270662083558) 1099511627776 := root129_rup_cert (1270662083558 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G037082E2LogUp = N3.frac (635331041779) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1270662083558 : Int) * 549755813888 = (635331041779 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G037082E2LogArgument / pow2z q11EdgeS004G037082E2LogK)) = q11EdgeS004G037082E2LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G037082E2LogY_exact : logCoordinate q11EdgeS004G037082E2LogDown = q11EdgeS004G037082E2LogY := by
  have hBridge1 : q11EdgeS004G037082E2LogDown = N3.frac (1270662083557) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1270662083557 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (171150455781 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G037082E2LogDown - (1 : Rat)) = N3.frac (171150455781) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1270662083557 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2370173711333 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G037082E2LogDown + (1 : Rat)) = N3.frac (2370173711333) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2370173711333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2370173711333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (171150455781 : Int) * 1099511627776 * (2370173711333 : Int) = (171150455781 : Int) * 1099511627776 * (2370173711333 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G037082E2LogDown - (1 : Rat)) / (q11EdgeS004G037082E2LogDown + (1 : Rat))) = N3.frac (171150455781) (2370173711333) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G037082E2LogDown = ((q11EdgeS004G037082E2LogDown - (1 : Rat)) / (q11EdgeS004G037082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G037082E2LogDown = N3.frac (171150455781) (2370173711333) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G037082E2LogY = N3.frac (171150455781) (2370173711333) := rfl
  have hInt23 : (2370173711333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2370173711333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (171150455781 : Int) * 2370173711333 = (171150455781 : Int) * 2370173711333 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G037082E2LogDown = q11EdgeS004G037082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G037082E2LogH0 : Rat := ((2157839088685682094506193852720883556172058329664396956195008634345415722775024703003694104972828546361199995431615607300116908 : Rat) / 2154083321369774278671309166928933142139095389373641403059590488218499405615836592192718020083726007287347642683689788326327865)
def q11EdgeS004G037082E2LogH1 : Rat := ((384648296057345672009747595748778170183471597011534738611251227684071961685675560550489350967891874689 : Rat) / 1150332524190117342047088366648485106265708806616265861297764805245015273020577700987710341006291992355)
def q11EdgeS004G037082E2LogH2 : Rat := ((13702281135972066370004038450712583698711065738534254158665418308886828187488 : Rat) / 68256150389254788664124689788299516510759499652029801188834333836219879397065)
def q11EdgeS004G037082E2LogH3 : Rat := ((348560864159259381204307019302046336167533580470215 : Rat) / 2430028866257066164368690521815731303278967397070717)
def q11EdgeS004G037082E2LogH4 : Rat := ((62058589947460915665885428 : Rat) / 556154618767510674051052011)
def q11EdgeS004G037082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G037082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G037082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G037082E2LogP1 : Rat := ((29292478514044036319961 : Rat) / 5617723421894047212636889)
def q11EdgeS004G037082E2LogP2 : Rat := ((858049297495731514108588382833383707567041521 : Rat) / 31558816444896963173619357426178328614012563598321)
def q11EdgeS004G037082E2LogP3 : Rat := ((25134390610884294717145346376003935479549721413137086491276928100681 : Rat) / 177288702309752697828895298151427315612362336758518964126842425548623063369)
def q11EdgeS004G037082E2LogP4 : Rat := ((736248596932918363608989421185497079679708382004376474886646382622606222909332780537993441 : Rat) / 995958895402698997443366551210809615814466499234862217573822342203476426857643031158190771434019041)
def q11EdgeS004G037082E2LogP5 : Rat := ((21566546206652579144117737433642847611774792522982508894293268085438925396565757361928795297782223546884795375801 : Rat) / 5595021613947465658886517316698527641919728284087380267687248021346751702898276862838228623594093525421682188788804645003449)
def q11EdgeS004G037082E2LogP6 : Rat := ((631737591380508589770963177063232858634372606829504272458515900815237265118530115316323736359956202808100150448745995173688786072663761 : Rat) / 31431283966676111574112864818618014417634973793551893711840382832389280316387927063208689567048937755864916259100136193378444270292525310385789630161)
theorem q11EdgeS004G037082E2LogH6_exact : hsum (q11EdgeS004G037082E2LogY ^ 2) 6 0 = q11EdgeS004G037082E2LogH6 := by
  have hBridge1 : q11EdgeS004G037082E2LogY = N3.frac (171150455781) (2370173711333) := rfl
  have hInt2 : (2370173711333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2370173711333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5617723421894047212636889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (171150455781 : Int) * (171150455781 : Int) * (5617723421894047212636889 : Int) = (29292478514044036319961 : Int) * 2370173711333 * 2370173711333 := rfl
  have hBridge6 : (q11EdgeS004G037082E2LogY * q11EdgeS004G037082E2LogY) = N3.frac (29292478514044036319961) (5617723421894047212636889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082E2LogY ^ 2) = (q11EdgeS004G037082E2LogY * q11EdgeS004G037082E2LogY) := pow_two q11EdgeS004G037082E2LogY
  have hBridge8 : (q11EdgeS004G037082E2LogY ^ 2) = N3.frac (29292478514044036319961) (5617723421894047212636889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G037082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G037082E2LogH5_exact : hsum (q11EdgeS004G037082E2LogY ^ 2) 5 1 = q11EdgeS004G037082E2LogH5 := by
  have hBridge1 : q11EdgeS004G037082E2LogY = N3.frac (171150455781) (2370173711333) := rfl
  have hInt2 : (2370173711333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2370173711333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5617723421894047212636889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (171150455781 : Int) * (171150455781 : Int) * (5617723421894047212636889 : Int) = (29292478514044036319961 : Int) * 2370173711333 * 2370173711333 := rfl
  have hBridge6 : (q11EdgeS004G037082E2LogY * q11EdgeS004G037082E2LogY) = N3.frac (29292478514044036319961) (5617723421894047212636889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082E2LogY ^ 2) = (q11EdgeS004G037082E2LogY * q11EdgeS004G037082E2LogY) := pow_two q11EdgeS004G037082E2LogY
  have hBridge8 : (q11EdgeS004G037082E2LogY ^ 2) = N3.frac (29292478514044036319961) (5617723421894047212636889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G037082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5617723421894047212636889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29292478514044036319961 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5617723421894047212636889 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G037082E2LogY ^ 2) * q11EdgeS004G037082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G037082E2LogY ^ 2) * q11EdgeS004G037082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G037082E2LogY ^ 2) * q11EdgeS004G037082E2LogH6)) = q11EdgeS004G037082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G037082E2LogY ^ 2) 5 0 q11EdgeS004G037082E2LogH6 q11EdgeS004G037082E2LogH5 q11EdgeS004G037082E2LogH6_exact hBridge32
theorem q11EdgeS004G037082E2LogH4_exact : hsum (q11EdgeS004G037082E2LogY ^ 2) 4 2 = q11EdgeS004G037082E2LogH4 := by
  have hBridge1 : q11EdgeS004G037082E2LogY = N3.frac (171150455781) (2370173711333) := rfl
  have hInt2 : (2370173711333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2370173711333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5617723421894047212636889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (171150455781 : Int) * (171150455781 : Int) * (5617723421894047212636889 : Int) = (29292478514044036319961 : Int) * 2370173711333 * 2370173711333 := rfl
  have hBridge6 : (q11EdgeS004G037082E2LogY * q11EdgeS004G037082E2LogY) = N3.frac (29292478514044036319961) (5617723421894047212636889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082E2LogY ^ 2) = (q11EdgeS004G037082E2LogY * q11EdgeS004G037082E2LogY) := pow_two q11EdgeS004G037082E2LogY
  have hBridge8 : (q11EdgeS004G037082E2LogY ^ 2) = N3.frac (29292478514044036319961) (5617723421894047212636889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082E2LogH4 = N3.frac (62058589947460915665885428) (556154618767510674051052011) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G037082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5617723421894047212636889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (61794957640834519339005779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29292478514044036319961 : Int) * (1 : Int) * (61794957640834519339005779 : Int) = (29292478514044036319961 : Int) * 5617723421894047212636889 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G037082E2LogY ^ 2) * q11EdgeS004G037082E2LogH5) = N3.frac (29292478514044036319961) (61794957640834519339005779) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (61794957640834519339005779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (556154618767510674051052011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 61794957640834519339005779 + (29292478514044036319961 : Int) * 9) * (556154618767510674051052011 : Int) = (62058589947460915665885428 : Int) * 9 * 61794957640834519339005779 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G037082E2LogY ^ 2) * q11EdgeS004G037082E2LogH5)) = N3.frac (62058589947460915665885428) (556154618767510674051052011) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (556154618767510674051052011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (556154618767510674051052011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (62058589947460915665885428 : Int) * 556154618767510674051052011 = (62058589947460915665885428 : Int) * 556154618767510674051052011 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G037082E2LogY ^ 2) * q11EdgeS004G037082E2LogH5)) = q11EdgeS004G037082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G037082E2LogY ^ 2) 4 1 q11EdgeS004G037082E2LogH5 q11EdgeS004G037082E2LogH4 q11EdgeS004G037082E2LogH5_exact hBridge32
theorem q11EdgeS004G037082E2LogH3_exact : hsum (q11EdgeS004G037082E2LogY ^ 2) 3 3 = q11EdgeS004G037082E2LogH3 := by
  have hBridge1 : q11EdgeS004G037082E2LogY = N3.frac (171150455781) (2370173711333) := rfl
  have hInt2 : (2370173711333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2370173711333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5617723421894047212636889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (171150455781 : Int) * (171150455781 : Int) * (5617723421894047212636889 : Int) = (29292478514044036319961 : Int) * 2370173711333 * 2370173711333 := rfl
  have hBridge6 : (q11EdgeS004G037082E2LogY * q11EdgeS004G037082E2LogY) = N3.frac (29292478514044036319961) (5617723421894047212636889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082E2LogY ^ 2) = (q11EdgeS004G037082E2LogY * q11EdgeS004G037082E2LogY) := pow_two q11EdgeS004G037082E2LogY
  have hBridge8 : (q11EdgeS004G037082E2LogY ^ 2) = N3.frac (29292478514044036319961) (5617723421894047212636889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082E2LogH3 = N3.frac (348560864159259381204307019302046336167533580470215) (2430028866257066164368690521815731303278967397070717) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G037082E2LogH4 = N3.frac (62058589947460915665885428) (556154618767510674051052011) := rfl
  have hInt19 : (5617723421894047212636889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (556154618767510674051052011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (347146980893866594909812931687961614754138199581531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29292478514044036319961 : Int) * (62058589947460915665885428 : Int) * (347146980893866594909812931687961614754138199581531 : Int) = (201983323627540899213441087726388773342197269812 : Int) * 5617723421894047212636889 * 556154618767510674051052011 := rfl
  have hBridge23 : ((q11EdgeS004G037082E2LogY ^ 2) * q11EdgeS004G037082E2LogH4) = N3.frac (201983323627540899213441087726388773342197269812) (347146980893866594909812931687961614754138199581531) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (347146980893866594909812931687961614754138199581531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2430028866257066164368690521815731303278967397070717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 347146980893866594909812931687961614754138199581531 + (201983323627540899213441087726388773342197269812 : Int) * 7) * (2430028866257066164368690521815731303278967397070717 : Int) = (348560864159259381204307019302046336167533580470215 : Int) * 7 * 347146980893866594909812931687961614754138199581531 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G037082E2LogY ^ 2) * q11EdgeS004G037082E2LogH4)) = N3.frac (348560864159259381204307019302046336167533580470215) (2430028866257066164368690521815731303278967397070717) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2430028866257066164368690521815731303278967397070717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2430028866257066164368690521815731303278967397070717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (348560864159259381204307019302046336167533580470215 : Int) * 2430028866257066164368690521815731303278967397070717 = (348560864159259381204307019302046336167533580470215 : Int) * 2430028866257066164368690521815731303278967397070717 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G037082E2LogY ^ 2) * q11EdgeS004G037082E2LogH4)) = q11EdgeS004G037082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G037082E2LogY ^ 2) 3 2 q11EdgeS004G037082E2LogH4 q11EdgeS004G037082E2LogH3 q11EdgeS004G037082E2LogH4_exact hBridge32
theorem q11EdgeS004G037082E2LogH2_exact : hsum (q11EdgeS004G037082E2LogY ^ 2) 2 4 = q11EdgeS004G037082E2LogH2 := by
  have hBridge1 : q11EdgeS004G037082E2LogY = N3.frac (171150455781) (2370173711333) := rfl
  have hInt2 : (2370173711333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2370173711333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5617723421894047212636889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (171150455781 : Int) * (171150455781 : Int) * (5617723421894047212636889 : Int) = (29292478514044036319961 : Int) * 2370173711333 * 2370173711333 := rfl
  have hBridge6 : (q11EdgeS004G037082E2LogY * q11EdgeS004G037082E2LogY) = N3.frac (29292478514044036319961) (5617723421894047212636889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082E2LogY ^ 2) = (q11EdgeS004G037082E2LogY * q11EdgeS004G037082E2LogY) := pow_two q11EdgeS004G037082E2LogY
  have hBridge8 : (q11EdgeS004G037082E2LogY ^ 2) = N3.frac (29292478514044036319961) (5617723421894047212636889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082E2LogH2 = N3.frac (13702281135972066370004038450712583698711065738534254158665418308886828187488) (68256150389254788664124689788299516510759499652029801188834333836219879397065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G037082E2LogH3 = N3.frac (348560864159259381204307019302046336167533580470215) (2430028866257066164368690521815731303278967397070717) := rfl
  have hInt19 : (5617723421894047212636889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2430028866257066164368690521815731303278967397070717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13651230077850957732824937957659903302151899930405960237766866767243975879413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29292478514044036319961 : Int) * (348560864159259381204307019302046336167533580470215 : Int) * (13651230077850957732824937957659903302151899930405960237766866767243975879413 : Int) = (10210211624221727435820098610536079311833161625658784179710308328570461615 : Int) * 5617723421894047212636889 * 2430028866257066164368690521815731303278967397070717 := rfl
  have hBridge23 : ((q11EdgeS004G037082E2LogY ^ 2) * q11EdgeS004G037082E2LogH3) = N3.frac (10210211624221727435820098610536079311833161625658784179710308328570461615) (13651230077850957732824937957659903302151899930405960237766866767243975879413) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13651230077850957732824937957659903302151899930405960237766866767243975879413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (68256150389254788664124689788299516510759499652029801188834333836219879397065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13651230077850957732824937957659903302151899930405960237766866767243975879413 + (10210211624221727435820098610536079311833161625658784179710308328570461615 : Int) * 5) * (68256150389254788664124689788299516510759499652029801188834333836219879397065 : Int) = (13702281135972066370004038450712583698711065738534254158665418308886828187488 : Int) * 5 * 13651230077850957732824937957659903302151899930405960237766866767243975879413 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G037082E2LogY ^ 2) * q11EdgeS004G037082E2LogH3)) = N3.frac (13702281135972066370004038450712583698711065738534254158665418308886828187488) (68256150389254788664124689788299516510759499652029801188834333836219879397065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (68256150389254788664124689788299516510759499652029801188834333836219879397065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (68256150389254788664124689788299516510759499652029801188834333836219879397065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13702281135972066370004038450712583698711065738534254158665418308886828187488 : Int) * 68256150389254788664124689788299516510759499652029801188834333836219879397065 = (13702281135972066370004038450712583698711065738534254158665418308886828187488 : Int) * 68256150389254788664124689788299516510759499652029801188834333836219879397065 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G037082E2LogY ^ 2) * q11EdgeS004G037082E2LogH3)) = q11EdgeS004G037082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G037082E2LogY ^ 2) 2 3 q11EdgeS004G037082E2LogH3 q11EdgeS004G037082E2LogH2 q11EdgeS004G037082E2LogH3_exact hBridge32
theorem q11EdgeS004G037082E2LogH1_exact : hsum (q11EdgeS004G037082E2LogY ^ 2) 1 5 = q11EdgeS004G037082E2LogH1 := by
  have hBridge1 : q11EdgeS004G037082E2LogY = N3.frac (171150455781) (2370173711333) := rfl
  have hInt2 : (2370173711333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2370173711333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5617723421894047212636889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (171150455781 : Int) * (171150455781 : Int) * (5617723421894047212636889 : Int) = (29292478514044036319961 : Int) * 2370173711333 * 2370173711333 := rfl
  have hBridge6 : (q11EdgeS004G037082E2LogY * q11EdgeS004G037082E2LogY) = N3.frac (29292478514044036319961) (5617723421894047212636889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082E2LogY ^ 2) = (q11EdgeS004G037082E2LogY * q11EdgeS004G037082E2LogY) := pow_two q11EdgeS004G037082E2LogY
  have hBridge8 : (q11EdgeS004G037082E2LogY ^ 2) = N3.frac (29292478514044036319961) (5617723421894047212636889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082E2LogH1 = N3.frac (384648296057345672009747595748778170183471597011534738611251227684071961685675560550489350967891874689) (1150332524190117342047088366648485106265708806616265861297764805245015273020577700987710341006291992355) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G037082E2LogH2 = N3.frac (13702281135972066370004038450712583698711065738534254158665418308886828187488) (68256150389254788664124689788299516510759499652029801188834333836219879397065) := rfl
  have hInt19 : (5617723421894047212636889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (68256150389254788664124689788299516510759499652029801188834333836219879397065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (383444174730039114015696122216161702088569602205421953765921601748338424340192566995903447002097330785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29292478514044036319961 : Int) * (13702281135972066370004038450712583698711065738534254158665418308886828187488 : Int) * (383444174730039114015696122216161702088569602205421953765921601748338424340192566995903447002097330785 : Int) = (401373775768852664683824510872156031633998268704261615109875311911179115160997851528634655264847968 : Int) * 5617723421894047212636889 * 68256150389254788664124689788299516510759499652029801188834333836219879397065 := rfl
  have hBridge23 : ((q11EdgeS004G037082E2LogY ^ 2) * q11EdgeS004G037082E2LogH2) = N3.frac (401373775768852664683824510872156031633998268704261615109875311911179115160997851528634655264847968) (383444174730039114015696122216161702088569602205421953765921601748338424340192566995903447002097330785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (383444174730039114015696122216161702088569602205421953765921601748338424340192566995903447002097330785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1150332524190117342047088366648485106265708806616265861297764805245015273020577700987710341006291992355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 383444174730039114015696122216161702088569602205421953765921601748338424340192566995903447002097330785 + (401373775768852664683824510872156031633998268704261615109875311911179115160997851528634655264847968 : Int) * 3) * (1150332524190117342047088366648485106265708806616265861297764805245015273020577700987710341006291992355 : Int) = (384648296057345672009747595748778170183471597011534738611251227684071961685675560550489350967891874689 : Int) * 3 * 383444174730039114015696122216161702088569602205421953765921601748338424340192566995903447002097330785 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G037082E2LogY ^ 2) * q11EdgeS004G037082E2LogH2)) = N3.frac (384648296057345672009747595748778170183471597011534738611251227684071961685675560550489350967891874689) (1150332524190117342047088366648485106265708806616265861297764805245015273020577700987710341006291992355) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1150332524190117342047088366648485106265708806616265861297764805245015273020577700987710341006291992355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1150332524190117342047088366648485106265708806616265861297764805245015273020577700987710341006291992355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (384648296057345672009747595748778170183471597011534738611251227684071961685675560550489350967891874689 : Int) * 1150332524190117342047088366648485106265708806616265861297764805245015273020577700987710341006291992355 = (384648296057345672009747595748778170183471597011534738611251227684071961685675560550489350967891874689 : Int) * 1150332524190117342047088366648485106265708806616265861297764805245015273020577700987710341006291992355 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G037082E2LogY ^ 2) * q11EdgeS004G037082E2LogH2)) = q11EdgeS004G037082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G037082E2LogY ^ 2) 1 4 q11EdgeS004G037082E2LogH2 q11EdgeS004G037082E2LogH1 q11EdgeS004G037082E2LogH2_exact hBridge32
theorem q11EdgeS004G037082E2LogH0_exact : hsum (q11EdgeS004G037082E2LogY ^ 2) 0 6 = q11EdgeS004G037082E2LogH0 := by
  have hBridge1 : q11EdgeS004G037082E2LogY = N3.frac (171150455781) (2370173711333) := rfl
  have hInt2 : (2370173711333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2370173711333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5617723421894047212636889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (171150455781 : Int) * (171150455781 : Int) * (5617723421894047212636889 : Int) = (29292478514044036319961 : Int) * 2370173711333 * 2370173711333 := rfl
  have hBridge6 : (q11EdgeS004G037082E2LogY * q11EdgeS004G037082E2LogY) = N3.frac (29292478514044036319961) (5617723421894047212636889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082E2LogY ^ 2) = (q11EdgeS004G037082E2LogY * q11EdgeS004G037082E2LogY) := pow_two q11EdgeS004G037082E2LogY
  have hBridge8 : (q11EdgeS004G037082E2LogY ^ 2) = N3.frac (29292478514044036319961) (5617723421894047212636889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082E2LogH0 = N3.frac (2157839088685682094506193852720883556172058329664396956195008634345415722775024703003694104972828546361199995431615607300116908) (2154083321369774278671309166928933142139095389373641403059590488218499405615836592192718020083726007287347642683689788326327865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G037082E2LogH1 = N3.frac (384648296057345672009747595748778170183471597011534738611251227684071961685675560550489350967891874689) (1150332524190117342047088366648485106265708806616265861297764805245015273020577700987710341006291992355) := rfl
  have hInt19 : (5617723421894047212636889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1150332524190117342047088366648485106265708806616265861297764805245015273020577700987710341006291992355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2154083321369774278671309166928933142139095389373641403059590488218499405615836592192718020083726007287347642683689788326327865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29292478514044036319961 : Int) * (384648296057345672009747595748778170183471597011534738611251227684071961685675560550489350967891874689 : Int) * (2154083321369774278671309166928933142139095389373641403059590488218499405615836592192718020083726007287347642683689788326327865 : Int) = (3755767315907815834884685791950414032962940290755553135418146126916317159188110810976084889102539073852352747925818973789043 : Int) * 5617723421894047212636889 * 1150332524190117342047088366648485106265708806616265861297764805245015273020577700987710341006291992355 := rfl
  have hBridge23 : ((q11EdgeS004G037082E2LogY ^ 2) * q11EdgeS004G037082E2LogH1) = N3.frac (3755767315907815834884685791950414032962940290755553135418146126916317159188110810976084889102539073852352747925818973789043) (2154083321369774278671309166928933142139095389373641403059590488218499405615836592192718020083726007287347642683689788326327865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2154083321369774278671309166928933142139095389373641403059590488218499405615836592192718020083726007287347642683689788326327865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2154083321369774278671309166928933142139095389373641403059590488218499405615836592192718020083726007287347642683689788326327865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2154083321369774278671309166928933142139095389373641403059590488218499405615836592192718020083726007287347642683689788326327865 + (3755767315907815834884685791950414032962940290755553135418146126916317159188110810976084889102539073852352747925818973789043 : Int) * 1) * (2154083321369774278671309166928933142139095389373641403059590488218499405615836592192718020083726007287347642683689788326327865 : Int) = (2157839088685682094506193852720883556172058329664396956195008634345415722775024703003694104972828546361199995431615607300116908 : Int) * 1 * 2154083321369774278671309166928933142139095389373641403059590488218499405615836592192718020083726007287347642683689788326327865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G037082E2LogY ^ 2) * q11EdgeS004G037082E2LogH1)) = N3.frac (2157839088685682094506193852720883556172058329664396956195008634345415722775024703003694104972828546361199995431615607300116908) (2154083321369774278671309166928933142139095389373641403059590488218499405615836592192718020083726007287347642683689788326327865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2154083321369774278671309166928933142139095389373641403059590488218499405615836592192718020083726007287347642683689788326327865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2154083321369774278671309166928933142139095389373641403059590488218499405615836592192718020083726007287347642683689788326327865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2157839088685682094506193852720883556172058329664396956195008634345415722775024703003694104972828546361199995431615607300116908 : Int) * 2154083321369774278671309166928933142139095389373641403059590488218499405615836592192718020083726007287347642683689788326327865 = (2157839088685682094506193852720883556172058329664396956195008634345415722775024703003694104972828546361199995431615607300116908 : Int) * 2154083321369774278671309166928933142139095389373641403059590488218499405615836592192718020083726007287347642683689788326327865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G037082E2LogY ^ 2) * q11EdgeS004G037082E2LogH1)) = q11EdgeS004G037082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G037082E2LogY ^ 2) 0 5 q11EdgeS004G037082E2LogH1 q11EdgeS004G037082E2LogH0 q11EdgeS004G037082E2LogH1_exact hBridge32
theorem q11EdgeS004G037082E2LogP0_exact : (q11EdgeS004G037082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G037082E2LogP0 := by
  have hBridge1 : q11EdgeS004G037082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G037082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G037082E2LogP1_exact : (q11EdgeS004G037082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G037082E2LogP1 := by
  have hBridge1 : q11EdgeS004G037082E2LogP1 = N3.frac (29292478514044036319961) (5617723421894047212636889) := rfl
  have hBridge2 : q11EdgeS004G037082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G037082E2LogY = N3.frac (171150455781) (2370173711333) := rfl
  have hInt4 : (2370173711333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2370173711333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5617723421894047212636889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (171150455781 : Int) * (171150455781 : Int) * (5617723421894047212636889 : Int) = (29292478514044036319961 : Int) * 2370173711333 * 2370173711333 := rfl
  have hBridge8 : (q11EdgeS004G037082E2LogY * q11EdgeS004G037082E2LogY) = N3.frac (29292478514044036319961) (5617723421894047212636889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082E2LogY ^ 2) = (q11EdgeS004G037082E2LogY * q11EdgeS004G037082E2LogY) := pow_two q11EdgeS004G037082E2LogY
  have hBridge10 : (q11EdgeS004G037082E2LogY ^ 2) = N3.frac (29292478514044036319961) (5617723421894047212636889) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5617723421894047212636889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5617723421894047212636889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (29292478514044036319961 : Int) * (5617723421894047212636889 : Int) = (29292478514044036319961 : Int) * 1 * 5617723421894047212636889 := rfl
  have hBridge15 : (q11EdgeS004G037082E2LogP0 * (q11EdgeS004G037082E2LogY ^ 2)) = N3.frac (29292478514044036319961) (5617723421894047212636889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5617723421894047212636889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5617723421894047212636889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29292478514044036319961 : Int) * 5617723421894047212636889 = (29292478514044036319961 : Int) * 5617723421894047212636889 := rfl
  have hBridge19 : (q11EdgeS004G037082E2LogP0 * (q11EdgeS004G037082E2LogY ^ 2)) = q11EdgeS004G037082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082E2LogY ^ 2) 0 q11EdgeS004G037082E2LogP0 q11EdgeS004G037082E2LogP1 q11EdgeS004G037082E2LogP0_exact hBridge19
theorem q11EdgeS004G037082E2LogP2_exact : (q11EdgeS004G037082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G037082E2LogP2 := by
  have hBridge1 : q11EdgeS004G037082E2LogP2 = N3.frac (858049297495731514108588382833383707567041521) (31558816444896963173619357426178328614012563598321) := rfl
  have hBridge2 : q11EdgeS004G037082E2LogP1 = N3.frac (29292478514044036319961) (5617723421894047212636889) := rfl
  have hBridge3 : q11EdgeS004G037082E2LogY = N3.frac (171150455781) (2370173711333) := rfl
  have hInt4 : (2370173711333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2370173711333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5617723421894047212636889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (171150455781 : Int) * (171150455781 : Int) * (5617723421894047212636889 : Int) = (29292478514044036319961 : Int) * 2370173711333 * 2370173711333 := rfl
  have hBridge8 : (q11EdgeS004G037082E2LogY * q11EdgeS004G037082E2LogY) = N3.frac (29292478514044036319961) (5617723421894047212636889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082E2LogY ^ 2) = (q11EdgeS004G037082E2LogY * q11EdgeS004G037082E2LogY) := pow_two q11EdgeS004G037082E2LogY
  have hBridge10 : (q11EdgeS004G037082E2LogY ^ 2) = N3.frac (29292478514044036319961) (5617723421894047212636889) := hBridge9.trans hBridge8
  have hInt11 : (5617723421894047212636889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5617723421894047212636889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (31558816444896963173619357426178328614012563598321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29292478514044036319961 : Int) * (29292478514044036319961 : Int) * (31558816444896963173619357426178328614012563598321 : Int) = (858049297495731514108588382833383707567041521 : Int) * 5617723421894047212636889 * 5617723421894047212636889 := rfl
  have hBridge15 : (q11EdgeS004G037082E2LogP1 * (q11EdgeS004G037082E2LogY ^ 2)) = N3.frac (858049297495731514108588382833383707567041521) (31558816444896963173619357426178328614012563598321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (31558816444896963173619357426178328614012563598321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (31558816444896963173619357426178328614012563598321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (858049297495731514108588382833383707567041521 : Int) * 31558816444896963173619357426178328614012563598321 = (858049297495731514108588382833383707567041521 : Int) * 31558816444896963173619357426178328614012563598321 := rfl
  have hBridge19 : (q11EdgeS004G037082E2LogP1 * (q11EdgeS004G037082E2LogY ^ 2)) = q11EdgeS004G037082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082E2LogY ^ 2) 1 q11EdgeS004G037082E2LogP1 q11EdgeS004G037082E2LogP2 q11EdgeS004G037082E2LogP1_exact hBridge19
theorem q11EdgeS004G037082E2LogP3_exact : (q11EdgeS004G037082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G037082E2LogP3 := by
  have hBridge1 : q11EdgeS004G037082E2LogP3 = N3.frac (25134390610884294717145346376003935479549721413137086491276928100681) (177288702309752697828895298151427315612362336758518964126842425548623063369) := rfl
  have hBridge2 : q11EdgeS004G037082E2LogP2 = N3.frac (858049297495731514108588382833383707567041521) (31558816444896963173619357426178328614012563598321) := rfl
  have hBridge3 : q11EdgeS004G037082E2LogY = N3.frac (171150455781) (2370173711333) := rfl
  have hInt4 : (2370173711333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2370173711333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5617723421894047212636889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (171150455781 : Int) * (171150455781 : Int) * (5617723421894047212636889 : Int) = (29292478514044036319961 : Int) * 2370173711333 * 2370173711333 := rfl
  have hBridge8 : (q11EdgeS004G037082E2LogY * q11EdgeS004G037082E2LogY) = N3.frac (29292478514044036319961) (5617723421894047212636889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082E2LogY ^ 2) = (q11EdgeS004G037082E2LogY * q11EdgeS004G037082E2LogY) := pow_two q11EdgeS004G037082E2LogY
  have hBridge10 : (q11EdgeS004G037082E2LogY ^ 2) = N3.frac (29292478514044036319961) (5617723421894047212636889) := hBridge9.trans hBridge8
  have hInt11 : (31558816444896963173619357426178328614012563598321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5617723421894047212636889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (177288702309752697828895298151427315612362336758518964126842425548623063369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (858049297495731514108588382833383707567041521 : Int) * (29292478514044036319961 : Int) * (177288702309752697828895298151427315612362336758518964126842425548623063369 : Int) = (25134390610884294717145346376003935479549721413137086491276928100681 : Int) * 31558816444896963173619357426178328614012563598321 * 5617723421894047212636889 := rfl
  have hBridge15 : (q11EdgeS004G037082E2LogP2 * (q11EdgeS004G037082E2LogY ^ 2)) = N3.frac (25134390610884294717145346376003935479549721413137086491276928100681) (177288702309752697828895298151427315612362336758518964126842425548623063369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (177288702309752697828895298151427315612362336758518964126842425548623063369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (177288702309752697828895298151427315612362336758518964126842425548623063369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (25134390610884294717145346376003935479549721413137086491276928100681 : Int) * 177288702309752697828895298151427315612362336758518964126842425548623063369 = (25134390610884294717145346376003935479549721413137086491276928100681 : Int) * 177288702309752697828895298151427315612362336758518964126842425548623063369 := rfl
  have hBridge19 : (q11EdgeS004G037082E2LogP2 * (q11EdgeS004G037082E2LogY ^ 2)) = q11EdgeS004G037082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082E2LogY ^ 2) 2 q11EdgeS004G037082E2LogP2 q11EdgeS004G037082E2LogP3 q11EdgeS004G037082E2LogP2_exact hBridge19
theorem q11EdgeS004G037082E2LogP4_exact : (q11EdgeS004G037082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G037082E2LogP4 := by
  have hBridge1 : q11EdgeS004G037082E2LogP4 = N3.frac (736248596932918363608989421185497079679708382004376474886646382622606222909332780537993441) (995958895402698997443366551210809615814466499234862217573822342203476426857643031158190771434019041) := rfl
  have hBridge2 : q11EdgeS004G037082E2LogP3 = N3.frac (25134390610884294717145346376003935479549721413137086491276928100681) (177288702309752697828895298151427315612362336758518964126842425548623063369) := rfl
  have hBridge3 : q11EdgeS004G037082E2LogY = N3.frac (171150455781) (2370173711333) := rfl
  have hInt4 : (2370173711333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2370173711333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5617723421894047212636889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (171150455781 : Int) * (171150455781 : Int) * (5617723421894047212636889 : Int) = (29292478514044036319961 : Int) * 2370173711333 * 2370173711333 := rfl
  have hBridge8 : (q11EdgeS004G037082E2LogY * q11EdgeS004G037082E2LogY) = N3.frac (29292478514044036319961) (5617723421894047212636889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082E2LogY ^ 2) = (q11EdgeS004G037082E2LogY * q11EdgeS004G037082E2LogY) := pow_two q11EdgeS004G037082E2LogY
  have hBridge10 : (q11EdgeS004G037082E2LogY ^ 2) = N3.frac (29292478514044036319961) (5617723421894047212636889) := hBridge9.trans hBridge8
  have hInt11 : (177288702309752697828895298151427315612362336758518964126842425548623063369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5617723421894047212636889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (995958895402698997443366551210809615814466499234862217573822342203476426857643031158190771434019041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25134390610884294717145346376003935479549721413137086491276928100681 : Int) * (29292478514044036319961 : Int) * (995958895402698997443366551210809615814466499234862217573822342203476426857643031158190771434019041 : Int) = (736248596932918363608989421185497079679708382004376474886646382622606222909332780537993441 : Int) * 177288702309752697828895298151427315612362336758518964126842425548623063369 * 5617723421894047212636889 := rfl
  have hBridge15 : (q11EdgeS004G037082E2LogP3 * (q11EdgeS004G037082E2LogY ^ 2)) = N3.frac (736248596932918363608989421185497079679708382004376474886646382622606222909332780537993441) (995958895402698997443366551210809615814466499234862217573822342203476426857643031158190771434019041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (995958895402698997443366551210809615814466499234862217573822342203476426857643031158190771434019041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (995958895402698997443366551210809615814466499234862217573822342203476426857643031158190771434019041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (736248596932918363608989421185497079679708382004376474886646382622606222909332780537993441 : Int) * 995958895402698997443366551210809615814466499234862217573822342203476426857643031158190771434019041 = (736248596932918363608989421185497079679708382004376474886646382622606222909332780537993441 : Int) * 995958895402698997443366551210809615814466499234862217573822342203476426857643031158190771434019041 := rfl
  have hBridge19 : (q11EdgeS004G037082E2LogP3 * (q11EdgeS004G037082E2LogY ^ 2)) = q11EdgeS004G037082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082E2LogY ^ 2) 3 q11EdgeS004G037082E2LogP3 q11EdgeS004G037082E2LogP4 q11EdgeS004G037082E2LogP3_exact hBridge19
theorem q11EdgeS004G037082E2LogP5_exact : (q11EdgeS004G037082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G037082E2LogP5 := by
  have hBridge1 : q11EdgeS004G037082E2LogP5 = N3.frac (21566546206652579144117737433642847611774792522982508894293268085438925396565757361928795297782223546884795375801) (5595021613947465658886517316698527641919728284087380267687248021346751702898276862838228623594093525421682188788804645003449) := rfl
  have hBridge2 : q11EdgeS004G037082E2LogP4 = N3.frac (736248596932918363608989421185497079679708382004376474886646382622606222909332780537993441) (995958895402698997443366551210809615814466499234862217573822342203476426857643031158190771434019041) := rfl
  have hBridge3 : q11EdgeS004G037082E2LogY = N3.frac (171150455781) (2370173711333) := rfl
  have hInt4 : (2370173711333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2370173711333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5617723421894047212636889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (171150455781 : Int) * (171150455781 : Int) * (5617723421894047212636889 : Int) = (29292478514044036319961 : Int) * 2370173711333 * 2370173711333 := rfl
  have hBridge8 : (q11EdgeS004G037082E2LogY * q11EdgeS004G037082E2LogY) = N3.frac (29292478514044036319961) (5617723421894047212636889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082E2LogY ^ 2) = (q11EdgeS004G037082E2LogY * q11EdgeS004G037082E2LogY) := pow_two q11EdgeS004G037082E2LogY
  have hBridge10 : (q11EdgeS004G037082E2LogY ^ 2) = N3.frac (29292478514044036319961) (5617723421894047212636889) := hBridge9.trans hBridge8
  have hInt11 : (995958895402698997443366551210809615814466499234862217573822342203476426857643031158190771434019041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5617723421894047212636889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5595021613947465658886517316698527641919728284087380267687248021346751702898276862838228623594093525421682188788804645003449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (736248596932918363608989421185497079679708382004376474886646382622606222909332780537993441 : Int) * (29292478514044036319961 : Int) * (5595021613947465658886517316698527641919728284087380267687248021346751702898276862838228623594093525421682188788804645003449 : Int) = (21566546206652579144117737433642847611774792522982508894293268085438925396565757361928795297782223546884795375801 : Int) * 995958895402698997443366551210809615814466499234862217573822342203476426857643031158190771434019041 * 5617723421894047212636889 := rfl
  have hBridge15 : (q11EdgeS004G037082E2LogP4 * (q11EdgeS004G037082E2LogY ^ 2)) = N3.frac (21566546206652579144117737433642847611774792522982508894293268085438925396565757361928795297782223546884795375801) (5595021613947465658886517316698527641919728284087380267687248021346751702898276862838228623594093525421682188788804645003449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5595021613947465658886517316698527641919728284087380267687248021346751702898276862838228623594093525421682188788804645003449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5595021613947465658886517316698527641919728284087380267687248021346751702898276862838228623594093525421682188788804645003449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (21566546206652579144117737433642847611774792522982508894293268085438925396565757361928795297782223546884795375801 : Int) * 5595021613947465658886517316698527641919728284087380267687248021346751702898276862838228623594093525421682188788804645003449 = (21566546206652579144117737433642847611774792522982508894293268085438925396565757361928795297782223546884795375801 : Int) * 5595021613947465658886517316698527641919728284087380267687248021346751702898276862838228623594093525421682188788804645003449 := rfl
  have hBridge19 : (q11EdgeS004G037082E2LogP4 * (q11EdgeS004G037082E2LogY ^ 2)) = q11EdgeS004G037082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082E2LogY ^ 2) 4 q11EdgeS004G037082E2LogP4 q11EdgeS004G037082E2LogP5 q11EdgeS004G037082E2LogP4_exact hBridge19
theorem q11EdgeS004G037082E2LogP6_exact : (q11EdgeS004G037082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G037082E2LogP6 := by
  have hBridge1 : q11EdgeS004G037082E2LogP6 = N3.frac (631737591380508589770963177063232858634372606829504272458515900815237265118530115316323736359956202808100150448745995173688786072663761) (31431283966676111574112864818618014417634973793551893711840382832389280316387927063208689567048937755864916259100136193378444270292525310385789630161) := rfl
  have hBridge2 : q11EdgeS004G037082E2LogP5 = N3.frac (21566546206652579144117737433642847611774792522982508894293268085438925396565757361928795297782223546884795375801) (5595021613947465658886517316698527641919728284087380267687248021346751702898276862838228623594093525421682188788804645003449) := rfl
  have hBridge3 : q11EdgeS004G037082E2LogY = N3.frac (171150455781) (2370173711333) := rfl
  have hInt4 : (2370173711333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2370173711333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5617723421894047212636889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (171150455781 : Int) * (171150455781 : Int) * (5617723421894047212636889 : Int) = (29292478514044036319961 : Int) * 2370173711333 * 2370173711333 := rfl
  have hBridge8 : (q11EdgeS004G037082E2LogY * q11EdgeS004G037082E2LogY) = N3.frac (29292478514044036319961) (5617723421894047212636889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082E2LogY ^ 2) = (q11EdgeS004G037082E2LogY * q11EdgeS004G037082E2LogY) := pow_two q11EdgeS004G037082E2LogY
  have hBridge10 : (q11EdgeS004G037082E2LogY ^ 2) = N3.frac (29292478514044036319961) (5617723421894047212636889) := hBridge9.trans hBridge8
  have hInt11 : (5595021613947465658886517316698527641919728284087380267687248021346751702898276862838228623594093525421682188788804645003449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5617723421894047212636889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (31431283966676111574112864818618014417634973793551893711840382832389280316387927063208689567048937755864916259100136193378444270292525310385789630161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (21566546206652579144117737433642847611774792522982508894293268085438925396565757361928795297782223546884795375801 : Int) * (29292478514044036319961 : Int) * (31431283966676111574112864818618014417634973793551893711840382832389280316387927063208689567048937755864916259100136193378444270292525310385789630161 : Int) = (631737591380508589770963177063232858634372606829504272458515900815237265118530115316323736359956202808100150448745995173688786072663761 : Int) * 5595021613947465658886517316698527641919728284087380267687248021346751702898276862838228623594093525421682188788804645003449 * 5617723421894047212636889 := rfl
  have hBridge15 : (q11EdgeS004G037082E2LogP5 * (q11EdgeS004G037082E2LogY ^ 2)) = N3.frac (631737591380508589770963177063232858634372606829504272458515900815237265118530115316323736359956202808100150448745995173688786072663761) (31431283966676111574112864818618014417634973793551893711840382832389280316387927063208689567048937755864916259100136193378444270292525310385789630161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (31431283966676111574112864818618014417634973793551893711840382832389280316387927063208689567048937755864916259100136193378444270292525310385789630161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (31431283966676111574112864818618014417634973793551893711840382832389280316387927063208689567048937755864916259100136193378444270292525310385789630161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (631737591380508589770963177063232858634372606829504272458515900815237265118530115316323736359956202808100150448745995173688786072663761 : Int) * 31431283966676111574112864818618014417634973793551893711840382832389280316387927063208689567048937755864916259100136193378444270292525310385789630161 = (631737591380508589770963177063232858634372606829504272458515900815237265118530115316323736359956202808100150448745995173688786072663761 : Int) * 31431283966676111574112864818618014417634973793551893711840382832389280316387927063208689567048937755864916259100136193378444270292525310385789630161 := rfl
  have hBridge19 : (q11EdgeS004G037082E2LogP5 * (q11EdgeS004G037082E2LogY ^ 2)) = q11EdgeS004G037082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082E2LogY ^ 2) 5 q11EdgeS004G037082E2LogP5 q11EdgeS004G037082E2LogP6 q11EdgeS004G037082E2LogP5_exact hBridge19
def q11EdgeS004G037082E2LogPositive : QI := ⟨((79534264197 : Rat) / 549755813888), ((39767132099 : Rat) / 274877906944)⟩
theorem q11EdgeS004G037082E2LogPositive_exact : logPos q11EdgeS004G037082E2LogArgument q11EdgeS004G037082E2LogK = q11EdgeS004G037082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G037082E2LogArgument q11EdgeS004G037082E2LogK q11EdgeS004G037082E2LogDown q11EdgeS004G037082E2LogUp q11EdgeS004G037082E2LogY q11EdgeS004G037082E2LogH0 q11EdgeS004G037082E2LogP6 q11EdgeS004G037082E2LogPositive
    q11EdgeS004G037082E2LogDown_exact q11EdgeS004G037082E2LogUp_exact q11EdgeS004G037082E2LogY_exact q11EdgeS004G037082E2LogH0_exact q11EdgeS004G037082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G037082E2LogDown = N3.frac (1270662083557) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G037082E2LogUp = N3.frac (635331041779) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G037082E2LogY = N3.frac (171150455781) (2370173711333) := rfl
  have hBridge7 : q11EdgeS004G037082E2LogH0 = N3.frac (2157839088685682094506193852720883556172058329664396956195008634345415722775024703003694104972828546361199995431615607300116908) (2154083321369774278671309166928933142139095389373641403059590488218499405615836592192718020083726007287347642683689788326327865) := rfl
  have hBridge8 : q11EdgeS004G037082E2LogP6 = N3.frac (631737591380508589770963177063232858634372606829504272458515900815237265118530115316323736359956202808100150448745995173688786072663761) (31431283966676111574112864818618014417634973793551893711840382832389280316387927063208689567048937755864916259100136193378444270292525310385789630161) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1270662083557 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1270662083556 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G037082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2370173711333 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2370173711332 rfl
  have hInt15 : (0 : Int) * 2370173711333 ≤ (171150455781 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 171150455781 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G037082E2LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2370173711333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2154083321369774278671309166928933142139095389373641403059590488218499405615836592192718020083726007287347642683689788326327865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (5105551660331513251326859832205813891362044933547032374534418928819986147636541958157081682038592502087346566033389789783885694302424194045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (171150455781 : Int) * (2157839088685682094506193852720883556172058329664396956195008634345415722775024703003694104972828546361199995431615607300116908 : Int) * (5105551660331513251326859832205813891362044933547032374534418928819986147636541958157081682038592502087346566033389789783885694302424194045 : Int) = (369315143530612170723605794020719607615875898778979091821284819285448271540869020042616405792802464330487068272216129006608119658784445148 : Int) * 2370173711333 * 2154083321369774278671309166928933142139095389373641403059590488218499405615836592192718020083726007287347642683689788326327865 := rfl
  have hBridge21 : (q11EdgeS004G037082E2LogY * q11EdgeS004G037082E2LogH0) = N3.frac (369315143530612170723605794020719607615875898778979091821284819285448271540869020042616405792802464330487068272216129006608119658784445148) (5105551660331513251326859832205813891362044933547032374534418928819986147636541958157081682038592502087346566033389789783885694302424194045) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (5105551660331513251326859832205813891362044933547032374534418928819986147636541958157081682038592502087346566033389789783885694302424194045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5105551660331513251326859832205813891362044933547032374534418928819986147636541958157081682038592502087346566033389789783885694302424194045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (369315143530612170723605794020719607615875898778979091821284819285448271540869020042616405792802464330487068272216129006608119658784445148 : Int) * (5105551660331513251326859832205813891362044933547032374534418928819986147636541958157081682038592502087346566033389789783885694302424194045 : Int) = (738630287061224341447211588041439215231751797557958183642569638570896543081738040085232811585604928660974136544432258013216239317568890296 : Int) * 1 * 5105551660331513251326859832205813891362044933547032374534418928819986147636541958157081682038592502087346566033389789783885694302424194045 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G037082E2LogY * q11EdgeS004G037082E2LogH0)) = N3.frac (738630287061224341447211588041439215231751797557958183642569638570896543081738040085232811585604928660974136544432258013216239317568890296) (5105551660331513251326859832205813891362044933547032374534418928819986147636541958157081682038592502087346566033389789783885694302424194045) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2370173711333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (31431283966676111574112864818618014417634973793551893711840382832389280316387927063208689567048937755864916259100136193378444270292525310385789630161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (74497602971258137265568285494164785108297188480723086063323065423547639007298057548359851030627857745253656857238624436345546235920943712485924777742482844314613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (171150455781 : Int) * (631737591380508589770963177063232858634372606829504272458515900815237265118530115316323736359956202808100150448745995173688786072663761 : Int) * (74497602971258137265568285494164785108297188480723086063323065423547639007298057548359851030627857745253656857238624436345546235920943712485924777742482844314613 : Int) = (108122176698765182138885902153740108812608412891850769589561801839363647394692362225163296467355385987804412827997548753875261995385007679911652341 : Int) * 2370173711333 * 31431283966676111574112864818618014417634973793551893711840382832389280316387927063208689567048937755864916259100136193378444270292525310385789630161 := rfl
  have hBridge31 : (q11EdgeS004G037082E2LogY * q11EdgeS004G037082E2LogP6) = N3.frac (108122176698765182138885902153740108812608412891850769589561801839363647394692362225163296467355385987804412827997548753875261995385007679911652341) (74497602971258137265568285494164785108297188480723086063323065423547639007298057548359851030627857745253656857238624436345546235920943712485924777742482844314613) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2370173711333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2370173711333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5617723421894047212636889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (171150455781 : Int) * (171150455781 : Int) * (5617723421894047212636889 : Int) = (29292478514044036319961 : Int) * 2370173711333 * 2370173711333 := rfl
  have hBridge36 : (q11EdgeS004G037082E2LogY * q11EdgeS004G037082E2LogY) = N3.frac (29292478514044036319961) (5617723421894047212636889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G037082E2LogY ^ 2) = (q11EdgeS004G037082E2LogY * q11EdgeS004G037082E2LogY) := pow_two q11EdgeS004G037082E2LogY
  have hBridge38 : (q11EdgeS004G037082E2LogY ^ 2) = N3.frac (29292478514044036319961) (5617723421894047212636889) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5617723421894047212636889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5617723421894047212636889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5617723421894047212636889 - (29292478514044036319961 : Int) * 1) * (5617723421894047212636889 : Int) = (5588430943380003176316928 : Int) * 1 * 5617723421894047212636889 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G037082E2LogY ^ 2)) = N3.frac (5588430943380003176316928) (5617723421894047212636889) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (74497602971258137265568285494164785108297188480723086063323065423547639007298057548359851030627857745253656857238624436345546235920943712485924777742482844314613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5617723421894047212636889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (74109150341874753609105713813814537862463500570582947255156060739583427675184349057490384244254705908087310459932191276403772757034766864066046644143425926987776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5588430943380003176316928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (108122176698765182138885902153740108812608412891850769589561801839363647394692362225163296467355385987804412827997548753875261995385007679911652341 : Int) * 5617723421894047212636889 * (74109150341874753609105713813814537862463500570582947255156060739583427675184349057490384244254705908087310459932191276403772757034766864066046644143425926987776 : Int) = (108122176698765182138885902153740108812608412891850769589561801839363647394692362225163296467355385987804412827997548753875261995385007679911652341 : Int) * 74497602971258137265568285494164785108297188480723086063323065423547639007298057548359851030627857745253656857238624436345546235920943712485924777742482844314613 * (5588430943380003176316928 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G037082E2LogY * q11EdgeS004G037082E2LogP6) / ((1 : Rat) - (q11EdgeS004G037082E2LogY ^ 2))) = N3.frac (108122176698765182138885902153740108812608412891850769589561801839363647394692362225163296467355385987804412827997548753875261995385007679911652341) (74109150341874753609105713813814537862463500570582947255156060739583427675184349057490384244254705908087310459932191276403772757034766864066046644143425926987776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (74109150341874753609105713813814537862463500570582947255156060739583427675184349057490384244254705908087310459932191276403772757034766864066046644143425926987776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (37054575170937376804552856906907268931231750285291473627578030369791713837592174528745192122127352954043655229966095638201886378517383432033023322071712963493888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (108122176698765182138885902153740108812608412891850769589561801839363647394692362225163296467355385987804412827997548753875261995385007679911652341 : Int) * (37054575170937376804552856906907268931231750285291473627578030369791713837592174528745192122127352954043655229966095638201886378517383432033023322071712963493888 : Int) = (108122176698765182138885902153740108812608412891850769589561801839363647394692362225163296467355385987804412827997548753875261995385007679911652341 : Int) * 1 * 74109150341874753609105713813814537862463500570582947255156060739583427675184349057490384244254705908087310459932191276403772757034766864066046644143425926987776 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G037082E2LogY * q11EdgeS004G037082E2LogP6) / ((1 : Rat) - (q11EdgeS004G037082E2LogY ^ 2)))) = N3.frac (108122176698765182138885902153740108812608412891850769589561801839363647394692362225163296467355385987804412827997548753875261995385007679911652341) (37054575170937376804552856906907268931231750285291473627578030369791713837592174528745192122127352954043655229966095638201886378517383432033023322071712963493888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS004G037082E2LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS004G037082E2LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS004G037082E2LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G037082E2LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((635331041779 : Int) * 1099511627776 - (1270662083557 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS004G037082E2LogUp - q11EdgeS004G037082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1270662083557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1270662083557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1270662083557 : Int) = (1 : Int) * 1099511627776 * (1270662083557 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G037082E2LogUp - q11EdgeS004G037082E2LogDown) / q11EdgeS004G037082E2LogDown) = N3.frac (1) (1270662083557) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (5105551660331513251326859832205813891362044933547032374534418928819986147636541958157081682038592502087346566033389789783885694302424194045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (37054575170937376804552856906907268931231750285291473627578030369791713837592174528745192122127352954043655229966095638201886378517383432033023322071712963493888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (14266011440810890069752849909159298538524223859837217346617541692369809827472987193566898967019030887306807263536946820707726255729192621332713978997609490945146880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((738630287061224341447211588041439215231751797557958183642569638570896543081738040085232811585604928660974136544432258013216239317568890296 : Int) * 37054575170937376804552856906907268931231750285291473627578030369791713837592174528745192122127352954043655229966095638201886378517383432033023322071712963493888 - (108122176698765182138885902153740108812608412891850769589561801839363647394692362225163296467355385987804412827997548753875261995385007679911652341 : Int) * 5105551660331513251326859832205813891362044933547032374534418928819986147636541958157081682038592502087346566033389789783885694302424194045) * (14266011440810890069752849909159298538524223859837217346617541692369809827472987193566898967019030887306807263536946820707726255729192621332713978997609490945146880 : Int) = (2063892175965258623169743083152444641198016338629395073805493841342578430352943114687736935471591476817043845411513956810973455474241076847833614938900260693714059 : Int) * 5105551660331513251326859832205813891362044933547032374534418928819986147636541958157081682038592502087346566033389789783885694302424194045 * 37054575170937376804552856906907268931231750285291473627578030369791713837592174528745192122127352954043655229966095638201886378517383432033023322071712963493888 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G037082E2LogY * q11EdgeS004G037082E2LogH0)) - ((2 : Rat) * ((q11EdgeS004G037082E2LogY * q11EdgeS004G037082E2LogP6) / ((1 : Rat) - (q11EdgeS004G037082E2LogY ^ 2))))) = N3.frac (2063892175965258623169743083152444641198016338629395073805493841342578430352943114687736935471591476817043845411513956810973455474241076847833614938900260693714059) (14266011440810890069752849909159298538524223859837217346617541692369809827472987193566898967019030887306807263536946820707726255729192621332713978997609490945146880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G037082E2LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (14266011440810890069752849909159298538524223859837217346617541692369809827472987193566898967019030887306807263536946820707726255729192621332713978997609490945146880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (14266011440810890069752849909159298538524223859837217346617541692369809827472987193566898967019030887306807263536946820707726255729192621332713978997609490945146880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((2063892175965258623169743083152444641198016338629395073805493841342578430352943114687736935471591476817043845411513956810973455474241076847833614938900260693714059 : Int) * 1 + (0 : Int) * 14266011440810890069752849909159298538524223859837217346617541692369809827472987193566898967019030887306807263536946820707726255729192621332713978997609490945146880) * (14266011440810890069752849909159298538524223859837217346617541692369809827472987193566898967019030887306807263536946820707726255729192621332713978997609490945146880 : Int) = (2063892175965258623169743083152444641198016338629395073805493841342578430352943114687736935471591476817043845411513956810973455474241076847833614938900260693714059 : Int) * 14266011440810890069752849909159298538524223859837217346617541692369809827472987193566898967019030887306807263536946820707726255729192621332713978997609490945146880 * 1 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G037082E2LogY * q11EdgeS004G037082E2LogH0)) - ((2 : Rat) * ((q11EdgeS004G037082E2LogY * q11EdgeS004G037082E2LogP6) / ((1 : Rat) - (q11EdgeS004G037082E2LogY ^ 2))))) + ((q11EdgeS004G037082E2LogK : Rat) * L2.lo)) = N3.frac (2063892175965258623169743083152444641198016338629395073805493841342578430352943114687736935471591476817043845411513956810973455474241076847833614938900260693714059) (14266011440810890069752849909159298538524223859837217346617541692369809827472987193566898967019030887306807263536946820707726255729192621332713978997609490945146880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (5105551660331513251326859832205813891362044933547032374534418928819986147636541958157081682038592502087346566033389789783885694302424194045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (37054575170937376804552856906907268931231750285291473627578030369791713837592174528745192122127352954043655229966095638201886378517383432033023322071712963493888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (14266011440810890069752849909159298538524223859837217346617541692369809827472987193566898967019030887306807263536946820707726255729192621332713978997609490945146880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((738630287061224341447211588041439215231751797557958183642569638570896543081738040085232811585604928660974136544432258013216239317568890296 : Int) * 37054575170937376804552856906907268931231750285291473627578030369791713837592174528745192122127352954043655229966095638201886378517383432033023322071712963493888 + (108122176698765182138885902153740108812608412891850769589561801839363647394692362225163296467355385987804412827997548753875261995385007679911652341 : Int) * 5105551660331513251326859832205813891362044933547032374534418928819986147636541958157081682038592502087346566033389789783885694302424194045) * (14266011440810890069752849909159298538524223859837217346617541692369809827472987193566898967019030887306807263536946820707726255729192621332713978997609490945146880 : Int) = (2063892175965341877245801132342691583342674718513180782283420566435162392940359424696230848590504852555323709058724566208851013586781560799570061394813792666016629 : Int) * 5105551660331513251326859832205813891362044933547032374534418928819986147636541958157081682038592502087346566033389789783885694302424194045 * 37054575170937376804552856906907268931231750285291473627578030369791713837592174528745192122127352954043655229966095638201886378517383432033023322071712963493888 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G037082E2LogY * q11EdgeS004G037082E2LogH0)) + ((2 : Rat) * ((q11EdgeS004G037082E2LogY * q11EdgeS004G037082E2LogP6) / ((1 : Rat) - (q11EdgeS004G037082E2LogY ^ 2))))) = N3.frac (2063892175965341877245801132342691583342674718513180782283420566435162392940359424696230848590504852555323709058724566208851013586781560799570061394813792666016629) (14266011440810890069752849909159298538524223859837217346617541692369809827472987193566898967019030887306807263536946820707726255729192621332713978997609490945146880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (14266011440810890069752849909159298538524223859837217346617541692369809827472987193566898967019030887306807263536946820707726255729192621332713978997609490945146880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1270662083557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (14266011440810890069752849909159298538524223859837217346617541692369809827472987193566898967019030887306807263536946820707726255729192621332713978997609490945146880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((2063892175965341877245801132342691583342674718513180782283420566435162392940359424696230848590504852555323709058724566208851013586781560799570061394813792666016629 : Int) * 1270662083557 + (1 : Int) * 14266011440810890069752849909159298538524223859837217346617541692369809827472987193566898967019030887306807263536946820707726255729192621332713978997609490945146880) * (14266011440810890069752849909159298538524223859837217346617541692369809827472987193566898967019030887306807263536946820707726255729192621332713978997609490945146880 : Int) = (2063892175976569104079292255508203003034553127833865571984677269066319411833489763192370099997770883277963798866768580409955046145446318029563618103648318337604469 : Int) * 14266011440810890069752849909159298538524223859837217346617541692369809827472987193566898967019030887306807263536946820707726255729192621332713978997609490945146880 * 1270662083557 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G037082E2LogY * q11EdgeS004G037082E2LogH0)) + ((2 : Rat) * ((q11EdgeS004G037082E2LogY * q11EdgeS004G037082E2LogP6) / ((1 : Rat) - (q11EdgeS004G037082E2LogY ^ 2))))) + ((q11EdgeS004G037082E2LogUp - q11EdgeS004G037082E2LogDown) / q11EdgeS004G037082E2LogDown)) = N3.frac (2063892175976569104079292255508203003034553127833865571984677269066319411833489763192370099997770883277963798866768580409955046145446318029563618103648318337604469) (14266011440810890069752849909159298538524223859837217346617541692369809827472987193566898967019030887306807263536946820707726255729192621332713978997609490945146880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G037082E2LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (14266011440810890069752849909159298538524223859837217346617541692369809827472987193566898967019030887306807263536946820707726255729192621332713978997609490945146880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (14266011440810890069752849909159298538524223859837217346617541692369809827472987193566898967019030887306807263536946820707726255729192621332713978997609490945146880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((2063892175976569104079292255508203003034553127833865571984677269066319411833489763192370099997770883277963798866768580409955046145446318029563618103648318337604469 : Int) * 1 + (0 : Int) * 14266011440810890069752849909159298538524223859837217346617541692369809827472987193566898967019030887306807263536946820707726255729192621332713978997609490945146880) * (14266011440810890069752849909159298538524223859837217346617541692369809827472987193566898967019030887306807263536946820707726255729192621332713978997609490945146880 : Int) = (2063892175976569104079292255508203003034553127833865571984677269066319411833489763192370099997770883277963798866768580409955046145446318029563618103648318337604469 : Int) * 14266011440810890069752849909159298538524223859837217346617541692369809827472987193566898967019030887306807263536946820707726255729192621332713978997609490945146880 * 1 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G037082E2LogY * q11EdgeS004G037082E2LogH0)) + ((2 : Rat) * ((q11EdgeS004G037082E2LogY * q11EdgeS004G037082E2LogP6) / ((1 : Rat) - (q11EdgeS004G037082E2LogY ^ 2))))) + ((q11EdgeS004G037082E2LogUp - q11EdgeS004G037082E2LogDown) / q11EdgeS004G037082E2LogDown)) + ((q11EdgeS004G037082E2LogK : Rat) * L2.hi)) = N3.frac (2063892175976569104079292255508203003034553127833865571984677269066319411833489763192370099997770883277963798866768580409955046145446318029563618103648318337604469) (14266011440810890069752849909159298538524223859837217346617541692369809827472987193566898967019030887306807263536946820707726255729192621332713978997609490945146880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (14266011440810890069752849909159298538524223859837217346617541692369809827472987193566898967019030887306807263536946820707726255729192621332713978997609490945146880 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (159068528394 : Int) * 14266011440810890069752849909159298538524223859837217346617541692369809827472987193566898967019030887306807263536946820707726255729192621332713978997609490945146880 ≤ (2063892175965258623169743083152444641198016338629395073805493841342578430352943114687736935471591476817043845411513956810973455474241076847833614938900260693714059 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7956215341290959771135128752996009323321122683692421754915587524544425554750449392251434644469760419363953007961004882971882782046541331418651450124313604405592064 rfl
  have hInt114 : (2063892175965258623169743083152444641198016338629395073805493841342578430352943114687736935471591476817043845411513956810973455474241076847833614938900260693714059 : Int) * 1099511627776 < ((159068528394 : Int)+1) * 14266011440810890069752849909159298538524223859837217346617541692369809827472987193566898967019030887306807263536946820707726255729192621332713978997609490945146880 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6309796099519930298617721156163289215203101176144795591701954167825384272722537801315464322549270467942854255575941937735843473682651289914062528873295886539554815 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G037082E2LogY * q11EdgeS004G037082E2LogH0)) - ((2 : Rat) * ((q11EdgeS004G037082E2LogY * q11EdgeS004G037082E2LogP6) / ((1 : Rat) - (q11EdgeS004G037082E2LogY ^ 2))))) + ((q11EdgeS004G037082E2LogK : Rat) * L2.lo))) = N3.frac (159068528394) 1099511627776 := root129_rdn_cert (159068528394 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (14266011440810890069752849909159298538524223859837217346617541692369809827472987193566898967019030887306807263536946820707726255729192621332713978997609490945146880 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((159068528396 : Int)-1) * 14266011440810890069752849909159298538524223859837217346617541692369809827472987193566898967019030887306807263536946820707726255729192621332713978997609490945146880 < (2063892175976569104079292255508203003034553127833865571984677269066319411833489763192370099997770883277963798866768580409955046145446318029563618103648318337604469 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6126209176267853220575735833650472713512840373018819143311738820050331702907989204618074641506358886082312518290490277018767669823974321495705832094928153916473343 rfl
  have hInt118 : (2063892175976569104079292255508203003034553127833865571984677269066319411833489763192370099997770883277963798866768580409955046145446318029563618103648318337604469 : Int) * 1099511627776 ≤ (159068528396 : Int) * 14266011440810890069752849909159298538524223859837217346617541692369809827472987193566898967019030887306807263536946820707726255729192621332713978997609490945146880 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8139802264543036849177114075508825825011383486818398203305802872319478124564997988948824325512672001224494745246456543688958585905218299837008146902681337028673536 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G037082E2LogY * q11EdgeS004G037082E2LogH0)) + ((2 : Rat) * ((q11EdgeS004G037082E2LogY * q11EdgeS004G037082E2LogP6) / ((1 : Rat) - (q11EdgeS004G037082E2LogY ^ 2))))) + ((q11EdgeS004G037082E2LogUp - q11EdgeS004G037082E2LogDown) / q11EdgeS004G037082E2LogDown)) + ((q11EdgeS004G037082E2LogK : Rat) * L2.hi))) = N3.frac (159068528396) 1099511627776 := root129_rup_cert (159068528396 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G037082E2LogPositive.lo = N3.frac (79534264197) (549755813888) := rfl
  have hBridge121 : q11EdgeS004G037082E2LogPositive.hi = N3.frac (39767132099) (274877906944) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (159068528394 : Int) * 549755813888 = (79534264197 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G037082E2LogY * q11EdgeS004G037082E2LogH0)) - ((2 : Rat) * ((q11EdgeS004G037082E2LogY * q11EdgeS004G037082E2LogP6) / ((1 : Rat) - (q11EdgeS004G037082E2LogY ^ 2))))) + ((q11EdgeS004G037082E2LogK : Rat) * L2.lo))) = q11EdgeS004G037082E2LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (159068528396 : Int) * 274877906944 = (39767132099 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G037082E2LogY * q11EdgeS004G037082E2LogH0)) + ((2 : Rat) * ((q11EdgeS004G037082E2LogY * q11EdgeS004G037082E2LogP6) / ((1 : Rat) - (q11EdgeS004G037082E2LogY ^ 2))))) + ((q11EdgeS004G037082E2LogUp - q11EdgeS004G037082E2LogDown) / q11EdgeS004G037082E2LogDown)) + ((q11EdgeS004G037082E2LogK : Rat) * L2.hi))) = q11EdgeS004G037082E2LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G037082E2LogValue : QI := ⟨((79534264197 : Rat) / 549755813888), ((39767132099 : Rat) / 274877906944)⟩
theorem q11EdgeS004G037082E2LogValue_exact : logI q11EdgeS004G037082E2LogArgument = q11EdgeS004G037082E2LogValue := by
  refine q11LogI082_exact q11EdgeS004G037082E2LogArgument q11EdgeS004G037082E2LogK q11EdgeS004G037082E2LogPositive q11EdgeS004G037082E2LogValue q11EdgeS004G037082E2LogK_exact q11EdgeS004G037082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G037082E2LogArgument = N3.frac (55839346598614053523310341317448179795621841) (48318126169862809623498142125536946025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (48318126169862809623498142125536946025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48318126169862809623498142125536946024999999 rfl
  have hInt7 : (0 : Int) * 48318126169862809623498142125536946025000000 < (55839346598614053523310341317448179795621841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 55839346598614053523310341317448179795621840 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G037082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G037082E2LogPositive.lo = N3.frac (79534264197) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G037082E2LogPositive.hi = N3.frac (39767132099) (274877906944) := rfl
  have hBridge11 : q11EdgeS004G037082E2LogValue.lo = N3.frac (79534264197) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G037082E2LogValue.hi = N3.frac (39767132099) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (79534264197 : Int) * 549755813888 = (79534264197 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G037082E2LogPositive.lo = q11EdgeS004G037082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (39767132099 : Int) * 274877906944 = (39767132099 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS004G037082E2LogPositive.hi = q11EdgeS004G037082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G037082E2AtanMagnitude : Rat := ((2163307026868609268279 : Rat) / 7152583400850000000000)
def q11EdgeS004G037082E2AtanReduced : Rat := ((2163307026868609268279 : Rat) / 7152583400850000000000)
def q11EdgeS004G037082E2AtanRatio : Rat := ((1500644706624437073116 : Rat) / 30773640630268609268279)
def q11EdgeS004G037082E2AtanDown : Rat := ((53616545533 : Rat) / 1099511627776)
def q11EdgeS004G037082E2AtanUp : Rat := ((26808272767 : Rat) / 549755813888)
def q11EdgeS004G037082E2AtanIndex : Nat := 1
theorem q11EdgeS004G037082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G037082E2AtanArgument = q11EdgeS004G037082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS004G037082E2AtanArgument = N3.frac (-2163307026868609268279) (7152583400850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (7152583400850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7152583400849999999999 rfl
  have hInt4 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt5 : (-2163307026868609268279 : Int) * 1 < (0 : Int) * 7152583400850000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2163307026868609268278 rfl
  have hBridge6 : q11EdgeS004G037082E2AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS004G037082E2AtanArgument) = N3.frac (2163307026868609268279) (7152583400850000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-2163307026868609268279) (7152583400850000000000))
  have hBridge8 : q11EdgeS004G037082E2AtanMagnitude = N3.frac (2163307026868609268279) (7152583400850000000000) := rfl
  have hInt9 : (7152583400850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7152583400850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2163307026868609268279 : Int) * 7152583400850000000000 = (2163307026868609268279 : Int) * 7152583400850000000000 := rfl
  have hBridge12 : (-q11EdgeS004G037082E2AtanArgument) = q11EdgeS004G037082E2AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS004G037082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS004G037082E2AtanMagnitude = q11EdgeS004G037082E2AtanReduced := by
  have hBridge1 : q11EdgeS004G037082E2AtanMagnitude = N3.frac (2163307026868609268279) (7152583400850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (7152583400850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7152583400849999999999 rfl
  have hInt4 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt5 : (2163307026868609268279 : Int) * 1 ≤ (1 : Int) * 7152583400850000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4989276373981390731721 rfl
  have hBridge6 : q11EdgeS004G037082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G037082E2AtanReduced = N3.frac (2163307026868609268279) (7152583400850000000000) := rfl
  have hInt8 : (7152583400850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7152583400850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2163307026868609268279 : Int) * 7152583400850000000000 = (2163307026868609268279 : Int) * 7152583400850000000000 := rfl
  have hBridge11 : q11EdgeS004G037082E2AtanMagnitude = q11EdgeS004G037082E2AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G037082E2AtanIndex_exact : atIdx q11EdgeS004G037082E2AtanReduced = q11EdgeS004G037082E2AtanIndex := by
  have hBridge1 : q11EdgeS004G037082E2AtanReduced = N3.frac (2163307026868609268279) (7152583400850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (7152583400850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7152583400849999999999 rfl
  have hInt12 : (1 : Int) * 7152583400850000000000 ≤ (2163307026868609268279 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10153872814098874146232 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G037082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (7152583400850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7152583400849999999999 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (2163307026868609268279 : Int) * 8 < (3 : Int) * 7152583400850000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4151293987601125853767 rfl
  have hBridge25 : q11EdgeS004G037082E2AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G037082E2AtanIndex]
theorem q11EdgeS004G037082E2AtanRatio_exact : (q11EdgeS004G037082E2AtanReduced - (q11EdgeS004G037082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS004G037082E2AtanReduced * ((q11EdgeS004G037082E2AtanIndex : Rat) / 4)) = q11EdgeS004G037082E2AtanRatio := by
  have hBridge1 : q11EdgeS004G037082E2AtanReduced = N3.frac (2163307026868609268279) (7152583400850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G037082E2AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G037082E2AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G037082E2AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G037082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (7152583400850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7152583400850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((2163307026868609268279 : Int) * 4 - (1 : Int) * 7152583400850000000000) * (7152583400850000000000 : Int) = (375161176656109268279 : Int) * 7152583400850000000000 * 4 := rfl
  have hBridge16 : (q11EdgeS004G037082E2AtanReduced - ((q11EdgeS004G037082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (375161176656109268279) (7152583400850000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (7152583400850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (28610333603400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2163307026868609268279 : Int) * (1 : Int) * (28610333603400000000000 : Int) = (2163307026868609268279 : Int) * 7152583400850000000000 * 4 := rfl
  have hBridge22 : (q11EdgeS004G037082E2AtanReduced * ((q11EdgeS004G037082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (2163307026868609268279) (28610333603400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (28610333603400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (28610333603400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 28610333603400000000000 + (2163307026868609268279 : Int) * 1) * (28610333603400000000000 : Int) = (30773640630268609268279 : Int) * 1 * 28610333603400000000000 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G037082E2AtanReduced * ((q11EdgeS004G037082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (30773640630268609268279) (28610333603400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (7152583400850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (28610333603400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (30773640630268609268279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (30773640630268609268279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (375161176656109268279 : Int) * 28610333603400000000000 * (30773640630268609268279 : Int) = (1500644706624437073116 : Int) * 7152583400850000000000 * (30773640630268609268279 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G037082E2AtanReduced - ((q11EdgeS004G037082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G037082E2AtanReduced * ((q11EdgeS004G037082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1500644706624437073116) (30773640630268609268279) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G037082E2AtanRatio = N3.frac (1500644706624437073116) (30773640630268609268279) := rfl
  have hInt35 : (30773640630268609268279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (30773640630268609268279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1500644706624437073116 : Int) * 30773640630268609268279 = (1500644706624437073116 : Int) * 30773640630268609268279 := rfl
  have hBridge38 : ((q11EdgeS004G037082E2AtanReduced - ((q11EdgeS004G037082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G037082E2AtanReduced * ((q11EdgeS004G037082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G037082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G037082E2AtanDown_exact : rdn q11EdgeS004G037082E2AtanRatio = q11EdgeS004G037082E2AtanDown := by
  have hBridge1 : q11EdgeS004G037082E2AtanRatio = N3.frac (1500644706624437073116) (30773640630268609268279) := rfl
  have hInt2 : 0 < (30773640630268609268279 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (53616545533 : Int) * 30773640630268609268279 ≤ (1500644706624437073116 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25097069708187472422309 rfl
  have hInt4 : (1500644706624437073116 : Int) * 1099511627776 < ((53616545533 : Int)+1) * 30773640630268609268279 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5676570922081136845969 rfl
  have hBridge5 : (rdn q11EdgeS004G037082E2AtanRatio) = N3.frac (53616545533) 1099511627776 := root129_rdn_cert (53616545533 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G037082E2AtanDown = N3.frac (53616545533) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (53616545533 : Int) * 1099511627776 = (53616545533 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G037082E2AtanRatio) = q11EdgeS004G037082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G037082E2AtanUp_exact : rup q11EdgeS004G037082E2AtanRatio = q11EdgeS004G037082E2AtanUp := by
  have hBridge1 : q11EdgeS004G037082E2AtanRatio = N3.frac (1500644706624437073116) (30773640630268609268279) := rfl
  have hInt2 : 0 < (30773640630268609268279 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((53616545534 : Int)-1) * 30773640630268609268279 < (1500644706624437073116 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25097069708187472422308 rfl
  have hInt4 : (1500644706624437073116 : Int) * 1099511627776 ≤ (53616545534 : Int) * 30773640630268609268279 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5676570922081136845970 rfl
  have hBridge5 : (rup q11EdgeS004G037082E2AtanRatio) = N3.frac (53616545534) 1099511627776 := root129_rup_cert (53616545534 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G037082E2AtanUp = N3.frac (26808272767) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (53616545534 : Int) * 549755813888 = (26808272767 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G037082E2AtanRatio) = q11EdgeS004G037082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G037082E2AtanH0 : Rat := ((8940413773580425151790442048732289654965017512108082484687718672327041346991655621657242591114264243092298450481621209031693 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS004G037082E2AtanH1 : Rat := ((2463551097888823179653504102574530559450337344184308142395375724603838929302890445797431402524528923 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G037082E2AtanH2 : Rat := ((1222349147769974649582116537936715695028619093683973974296296063264861378813 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G037082E2AtanH3 : Rat := ((144421581545864413556968308187678871061462470977519 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G037082E2AtanH4 : Rat := ((13272311410166890561481135 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G037082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G037082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G037082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G037082E2AtanP1 : Rat := ((2874733954892262254089 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G037082E2AtanP2 : Rat := ((8264095311410507312200579205883983197219921 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G037082E2AtanP3 : Rat := ((23757075398177729313313759158004148734947009763270881749714506969 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G037082E2AtanP4 : Rat := ((68295271316077129828944555667030002105637163813901742604769590221652763746383239246241 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G037082E2AtanP5 : Rat := ((196330735410906483930235931605609833625035378238849708763860456327348386753320890673078858938014363980129449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G037082E2AtanP6 : Rat := ((564398631474701515797691070803846093754182373382192312296247762094305854770987400696337555826980752539077469490381337770749566961 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G037082E2AtanH6_exact : hsum (-q11EdgeS004G037082E2AtanDown ^ 2) 6 0 = q11EdgeS004G037082E2AtanH6 := by
  have hBridge1 : q11EdgeS004G037082E2AtanDown = N3.frac (53616545533) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (53616545533 : Int) * (53616545533 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2874733954892262254089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G037082E2AtanDown * q11EdgeS004G037082E2AtanDown) = N3.frac (2874733954892262254089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082E2AtanDown ^ 2) = (q11EdgeS004G037082E2AtanDown * q11EdgeS004G037082E2AtanDown) := pow_two q11EdgeS004G037082E2AtanDown
  have hBridge8 : (q11EdgeS004G037082E2AtanDown ^ 2) = N3.frac (2874733954892262254089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G037082E2AtanDown ^ 2)) = N3.frac (-2874733954892262254089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2874733954892262254089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G037082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G037082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G037082E2AtanH5_exact : hsum (-q11EdgeS004G037082E2AtanDown ^ 2) 5 1 = q11EdgeS004G037082E2AtanH5 := by
  have hBridge1 : q11EdgeS004G037082E2AtanDown = N3.frac (53616545533) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (53616545533 : Int) * (53616545533 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2874733954892262254089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G037082E2AtanDown * q11EdgeS004G037082E2AtanDown) = N3.frac (2874733954892262254089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082E2AtanDown ^ 2) = (q11EdgeS004G037082E2AtanDown * q11EdgeS004G037082E2AtanDown) := pow_two q11EdgeS004G037082E2AtanDown
  have hBridge8 : (q11EdgeS004G037082E2AtanDown ^ 2) = N3.frac (2874733954892262254089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G037082E2AtanDown ^ 2)) = N3.frac (-2874733954892262254089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2874733954892262254089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G037082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G037082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2874733954892262254089 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G037082E2AtanDown ^ 2)) * q11EdgeS004G037082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G037082E2AtanDown ^ 2)) * q11EdgeS004G037082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G037082E2AtanDown ^ 2)) * q11EdgeS004G037082E2AtanH6)) = q11EdgeS004G037082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G037082E2AtanDown ^ 2) 5 0 q11EdgeS004G037082E2AtanH6 q11EdgeS004G037082E2AtanH5 q11EdgeS004G037082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_7b33ce913a996064 : q11EdgeS004G037082E2AtanH4 = N3.frac (13272311410166890561481135) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G037082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082E2AtanH4_exact : hsum (-q11EdgeS004G037082E2AtanDown ^ 2) 4 2 = q11EdgeS004G037082E2AtanH4 := by
  have hBridge1 : q11EdgeS004G037082E2AtanDown = N3.frac (53616545533) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (53616545533 : Int) * (53616545533 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2874733954892262254089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G037082E2AtanDown * q11EdgeS004G037082E2AtanDown) = N3.frac (2874733954892262254089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082E2AtanDown ^ 2) = (q11EdgeS004G037082E2AtanDown * q11EdgeS004G037082E2AtanDown) := pow_two q11EdgeS004G037082E2AtanDown
  have hBridge8 : (q11EdgeS004G037082E2AtanDown ^ 2) = N3.frac (2874733954892262254089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G037082E2AtanDown ^ 2)) = N3.frac (-2874733954892262254089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2874733954892262254089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G037082E2AtanH4 = N3.frac (13272311410166890561481135) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7b33ce913a996064
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G037082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2874733954892262254089 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-2874733954892262254089 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G037082E2AtanDown ^ 2)) * q11EdgeS004G037082E2AtanH5) = N3.frac (-2874733954892262254089) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-2874733954892262254089 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13272311410166890561481135 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G037082E2AtanDown ^ 2)) * q11EdgeS004G037082E2AtanH5)) = N3.frac (13272311410166890561481135) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13272311410166890561481135 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13272311410166890561481135 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G037082E2AtanDown ^ 2)) * q11EdgeS004G037082E2AtanH5)) = q11EdgeS004G037082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G037082E2AtanDown ^ 2) 4 1 q11EdgeS004G037082E2AtanH5 q11EdgeS004G037082E2AtanH4 q11EdgeS004G037082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_af33187e64d78085 : q11EdgeS004G037082E2AtanH3 = N3.frac (144421581545864413556968308187678871061462470977519) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G037082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082E2AtanH3_exact : hsum (-q11EdgeS004G037082E2AtanDown ^ 2) 3 3 = q11EdgeS004G037082E2AtanH3 := by
  have hBridge1 : q11EdgeS004G037082E2AtanDown = N3.frac (53616545533) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (53616545533 : Int) * (53616545533 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2874733954892262254089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G037082E2AtanDown * q11EdgeS004G037082E2AtanDown) = N3.frac (2874733954892262254089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082E2AtanDown ^ 2) = (q11EdgeS004G037082E2AtanDown * q11EdgeS004G037082E2AtanDown) := pow_two q11EdgeS004G037082E2AtanDown
  have hBridge8 : (q11EdgeS004G037082E2AtanDown ^ 2) = N3.frac (2874733954892262254089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G037082E2AtanDown ^ 2)) = N3.frac (-2874733954892262254089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2874733954892262254089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G037082E2AtanH3 = N3.frac (144421581545864413556968308187678871061462470977519) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_af33187e64d78085
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G037082E2AtanH4 = N3.frac (13272311410166890561481135) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7b33ce913a996064
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2874733954892262254089 : Int) * (13272311410166890561481135 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-38154364270710763599498607319021126353550111015 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G037082E2AtanDown ^ 2)) * q11EdgeS004G037082E2AtanH4) = N3.frac (-38154364270710763599498607319021126353550111015) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-38154364270710763599498607319021126353550111015 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144421581545864413556968308187678871061462470977519 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G037082E2AtanDown ^ 2)) * q11EdgeS004G037082E2AtanH4)) = N3.frac (144421581545864413556968308187678871061462470977519) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144421581545864413556968308187678871061462470977519 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144421581545864413556968308187678871061462470977519 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G037082E2AtanDown ^ 2)) * q11EdgeS004G037082E2AtanH4)) = q11EdgeS004G037082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G037082E2AtanDown ^ 2) 3 2 q11EdgeS004G037082E2AtanH4 q11EdgeS004G037082E2AtanH3 q11EdgeS004G037082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_5c03da92e1bd085b : q11EdgeS004G037082E2AtanH2 = N3.frac (1222349147769974649582116537936715695028619093683973974296296063264861378813) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G037082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082E2AtanH2_exact : hsum (-q11EdgeS004G037082E2AtanDown ^ 2) 2 4 = q11EdgeS004G037082E2AtanH2 := by
  have hBridge1 : q11EdgeS004G037082E2AtanDown = N3.frac (53616545533) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (53616545533 : Int) * (53616545533 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2874733954892262254089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G037082E2AtanDown * q11EdgeS004G037082E2AtanDown) = N3.frac (2874733954892262254089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082E2AtanDown ^ 2) = (q11EdgeS004G037082E2AtanDown * q11EdgeS004G037082E2AtanDown) := pow_two q11EdgeS004G037082E2AtanDown
  have hBridge8 : (q11EdgeS004G037082E2AtanDown ^ 2) = N3.frac (2874733954892262254089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G037082E2AtanDown ^ 2)) = N3.frac (-2874733954892262254089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2874733954892262254089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G037082E2AtanH2 = N3.frac (1222349147769974649582116537936715695028619093683973974296296063264861378813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5c03da92e1bd085b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G037082E2AtanH3 = N3.frac (144421581545864413556968308187678871061462470977519) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_af33187e64d78085
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2874733954892262254089 : Int) * (144421581545864413556968308187678871061462470977519 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-415173624289138163821726015625367287965449370165992736395406846184825191 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G037082E2AtanDown ^ 2)) * q11EdgeS004G037082E2AtanH3) = N3.frac (-415173624289138163821726015625367287965449370165992736395406846184825191) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-415173624289138163821726015625367287965449370165992736395406846184825191 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1222349147769974649582116537936715695028619093683973974296296063264861378813 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G037082E2AtanDown ^ 2)) * q11EdgeS004G037082E2AtanH3)) = N3.frac (1222349147769974649582116537936715695028619093683973974296296063264861378813) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1222349147769974649582116537936715695028619093683973974296296063264861378813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1222349147769974649582116537936715695028619093683973974296296063264861378813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G037082E2AtanDown ^ 2)) * q11EdgeS004G037082E2AtanH3)) = q11EdgeS004G037082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G037082E2AtanDown ^ 2) 2 3 q11EdgeS004G037082E2AtanH3 q11EdgeS004G037082E2AtanH2 q11EdgeS004G037082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d9c29ee7bcb1e72b : q11EdgeS004G037082E2AtanH1 = N3.frac (2463551097888823179653504102574530559450337344184308142395375724603838929302890445797431402524528923) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G037082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082E2AtanH1_exact : hsum (-q11EdgeS004G037082E2AtanDown ^ 2) 1 5 = q11EdgeS004G037082E2AtanH1 := by
  have hBridge1 : q11EdgeS004G037082E2AtanDown = N3.frac (53616545533) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (53616545533 : Int) * (53616545533 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2874733954892262254089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G037082E2AtanDown * q11EdgeS004G037082E2AtanDown) = N3.frac (2874733954892262254089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082E2AtanDown ^ 2) = (q11EdgeS004G037082E2AtanDown * q11EdgeS004G037082E2AtanDown) := pow_two q11EdgeS004G037082E2AtanDown
  have hBridge8 : (q11EdgeS004G037082E2AtanDown ^ 2) = N3.frac (2874733954892262254089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G037082E2AtanDown ^ 2)) = N3.frac (-2874733954892262254089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2874733954892262254089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G037082E2AtanH1 = N3.frac (2463551097888823179653504102574530559450337344184308142395375724603838929302890445797431402524528923) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d9c29ee7bcb1e72b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G037082E2AtanH2 = N3.frac (1222349147769974649582116537936715695028619093683973974296296063264861378813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5c03da92e1bd085b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2874733954892262254089 : Int) * (1222349147769974649582116537936715695028619093683973974296296063264861378813 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-3513928599827965512745968051302132915786379137625806893457332430824853973749389479089807887216357 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G037082E2AtanDown ^ 2)) * q11EdgeS004G037082E2AtanH2) = N3.frac (-3513928599827965512745968051302132915786379137625806893457332430824853973749389479089807887216357) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-3513928599827965512745968051302132915786379137625806893457332430824853973749389479089807887216357 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2463551097888823179653504102574530559450337344184308142395375724603838929302890445797431402524528923 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G037082E2AtanDown ^ 2)) * q11EdgeS004G037082E2AtanH2)) = N3.frac (2463551097888823179653504102574530559450337344184308142395375724603838929302890445797431402524528923) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2463551097888823179653504102574530559450337344184308142395375724603838929302890445797431402524528923 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2463551097888823179653504102574530559450337344184308142395375724603838929302890445797431402524528923 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G037082E2AtanDown ^ 2)) * q11EdgeS004G037082E2AtanH2)) = q11EdgeS004G037082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G037082E2AtanDown ^ 2) 1 4 q11EdgeS004G037082E2AtanH2 q11EdgeS004G037082E2AtanH1 q11EdgeS004G037082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_9bdeae736ca45269 : q11EdgeS004G037082E2AtanH0 = N3.frac (8940413773580425151790442048732289654965017512108082484687718672327041346991655621657242591114264243092298450481621209031693) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G037082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082E2AtanH0_exact : hsum (-q11EdgeS004G037082E2AtanDown ^ 2) 0 6 = q11EdgeS004G037082E2AtanH0 := by
  have hBridge1 : q11EdgeS004G037082E2AtanDown = N3.frac (53616545533) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (53616545533 : Int) * (53616545533 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2874733954892262254089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G037082E2AtanDown * q11EdgeS004G037082E2AtanDown) = N3.frac (2874733954892262254089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082E2AtanDown ^ 2) = (q11EdgeS004G037082E2AtanDown * q11EdgeS004G037082E2AtanDown) := pow_two q11EdgeS004G037082E2AtanDown
  have hBridge8 : (q11EdgeS004G037082E2AtanDown ^ 2) = N3.frac (2874733954892262254089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G037082E2AtanDown ^ 2)) = N3.frac (-2874733954892262254089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2874733954892262254089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G037082E2AtanH0 = N3.frac (8940413773580425151790442048732289654965017512108082484687718672327041346991655621657242591114264243092298450481621209031693) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9bdeae736ca45269
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G037082E2AtanH1 = N3.frac (2463551097888823179653504102574530559450337344184308142395375724603838929302890445797431402524528923) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d9c29ee7bcb1e72b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2874733954892262254089 : Int) * (2463551097888823179653504102574530559450337344184308142395375724603838929302890445797431402524528923 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-7082053990713111367317882258146489587413060045176987270515998086302663296699117734478558001413342833106040403948855516147 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G037082E2AtanDown ^ 2)) * q11EdgeS004G037082E2AtanH1) = N3.frac (-7082053990713111367317882258146489587413060045176987270515998086302663296699117734478558001413342833106040403948855516147) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-7082053990713111367317882258146489587413060045176987270515998086302663296699117734478558001413342833106040403948855516147 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8940413773580425151790442048732289654965017512108082484687718672327041346991655621657242591114264243092298450481621209031693 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G037082E2AtanDown ^ 2)) * q11EdgeS004G037082E2AtanH1)) = N3.frac (8940413773580425151790442048732289654965017512108082484687718672327041346991655621657242591114264243092298450481621209031693) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8940413773580425151790442048732289654965017512108082484687718672327041346991655621657242591114264243092298450481621209031693 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8940413773580425151790442048732289654965017512108082484687718672327041346991655621657242591114264243092298450481621209031693 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G037082E2AtanDown ^ 2)) * q11EdgeS004G037082E2AtanH1)) = q11EdgeS004G037082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G037082E2AtanDown ^ 2) 0 5 q11EdgeS004G037082E2AtanH1 q11EdgeS004G037082E2AtanH0 q11EdgeS004G037082E2AtanH1_exact hBridge33
theorem q11EdgeS004G037082E2AtanP0_exact : (q11EdgeS004G037082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G037082E2AtanP0 := by
  have hBridge1 : q11EdgeS004G037082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G037082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_004ccbde70cf133d : q11EdgeS004G037082E2AtanP1 = N3.frac (2874733954892262254089) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G037082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082E2AtanP1_exact : (q11EdgeS004G037082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G037082E2AtanP1 := by
  have hBridge1 : q11EdgeS004G037082E2AtanP1 = N3.frac (2874733954892262254089) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_004ccbde70cf133d
  have hBridge2 : q11EdgeS004G037082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G037082E2AtanDown = N3.frac (53616545533) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (53616545533 : Int) * (53616545533 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2874733954892262254089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G037082E2AtanDown * q11EdgeS004G037082E2AtanDown) = N3.frac (2874733954892262254089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082E2AtanDown ^ 2) = (q11EdgeS004G037082E2AtanDown * q11EdgeS004G037082E2AtanDown) := pow_two q11EdgeS004G037082E2AtanDown
  have hBridge10 : (q11EdgeS004G037082E2AtanDown ^ 2) = N3.frac (2874733954892262254089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2874733954892262254089 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2874733954892262254089 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G037082E2AtanP0 * (q11EdgeS004G037082E2AtanDown ^ 2)) = N3.frac (2874733954892262254089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2874733954892262254089 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2874733954892262254089 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G037082E2AtanP0 * (q11EdgeS004G037082E2AtanDown ^ 2)) = q11EdgeS004G037082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082E2AtanDown ^ 2) 0 q11EdgeS004G037082E2AtanP0 q11EdgeS004G037082E2AtanP1 q11EdgeS004G037082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_4d5db05c0ce88374 : q11EdgeS004G037082E2AtanP2 = N3.frac (8264095311410507312200579205883983197219921) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G037082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082E2AtanP2_exact : (q11EdgeS004G037082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G037082E2AtanP2 := by
  have hBridge1 : q11EdgeS004G037082E2AtanP2 = N3.frac (8264095311410507312200579205883983197219921) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4d5db05c0ce88374
  have hBridge2 : q11EdgeS004G037082E2AtanP1 = N3.frac (2874733954892262254089) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_004ccbde70cf133d
  have hBridge3 : q11EdgeS004G037082E2AtanDown = N3.frac (53616545533) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (53616545533 : Int) * (53616545533 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2874733954892262254089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G037082E2AtanDown * q11EdgeS004G037082E2AtanDown) = N3.frac (2874733954892262254089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082E2AtanDown ^ 2) = (q11EdgeS004G037082E2AtanDown * q11EdgeS004G037082E2AtanDown) := pow_two q11EdgeS004G037082E2AtanDown
  have hBridge10 : (q11EdgeS004G037082E2AtanDown ^ 2) = N3.frac (2874733954892262254089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2874733954892262254089 : Int) * (2874733954892262254089 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (8264095311410507312200579205883983197219921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G037082E2AtanP1 * (q11EdgeS004G037082E2AtanDown ^ 2)) = N3.frac (8264095311410507312200579205883983197219921) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8264095311410507312200579205883983197219921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (8264095311410507312200579205883983197219921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G037082E2AtanP1 * (q11EdgeS004G037082E2AtanDown ^ 2)) = q11EdgeS004G037082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082E2AtanDown ^ 2) 1 q11EdgeS004G037082E2AtanP1 q11EdgeS004G037082E2AtanP2 q11EdgeS004G037082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_c46f221764bf01bb : q11EdgeS004G037082E2AtanP3 = N3.frac (23757075398177729313313759158004148734947009763270881749714506969) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G037082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082E2AtanP3_exact : (q11EdgeS004G037082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G037082E2AtanP3 := by
  have hBridge1 : q11EdgeS004G037082E2AtanP3 = N3.frac (23757075398177729313313759158004148734947009763270881749714506969) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c46f221764bf01bb
  have hBridge2 : q11EdgeS004G037082E2AtanP2 = N3.frac (8264095311410507312200579205883983197219921) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4d5db05c0ce88374
  have hBridge3 : q11EdgeS004G037082E2AtanDown = N3.frac (53616545533) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (53616545533 : Int) * (53616545533 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2874733954892262254089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G037082E2AtanDown * q11EdgeS004G037082E2AtanDown) = N3.frac (2874733954892262254089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082E2AtanDown ^ 2) = (q11EdgeS004G037082E2AtanDown * q11EdgeS004G037082E2AtanDown) := pow_two q11EdgeS004G037082E2AtanDown
  have hBridge10 : (q11EdgeS004G037082E2AtanDown ^ 2) = N3.frac (2874733954892262254089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8264095311410507312200579205883983197219921 : Int) * (2874733954892262254089 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (23757075398177729313313759158004148734947009763270881749714506969 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G037082E2AtanP2 * (q11EdgeS004G037082E2AtanDown ^ 2)) = N3.frac (23757075398177729313313759158004148734947009763270881749714506969) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (23757075398177729313313759158004148734947009763270881749714506969 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (23757075398177729313313759158004148734947009763270881749714506969 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G037082E2AtanP2 * (q11EdgeS004G037082E2AtanDown ^ 2)) = q11EdgeS004G037082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082E2AtanDown ^ 2) 2 q11EdgeS004G037082E2AtanP2 q11EdgeS004G037082E2AtanP3 q11EdgeS004G037082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_1c74f3fd454fc95d : q11EdgeS004G037082E2AtanP4 = N3.frac (68295271316077129828944555667030002105637163813901742604769590221652763746383239246241) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G037082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082E2AtanP4_exact : (q11EdgeS004G037082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G037082E2AtanP4 := by
  have hBridge1 : q11EdgeS004G037082E2AtanP4 = N3.frac (68295271316077129828944555667030002105637163813901742604769590221652763746383239246241) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1c74f3fd454fc95d
  have hBridge2 : q11EdgeS004G037082E2AtanP3 = N3.frac (23757075398177729313313759158004148734947009763270881749714506969) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c46f221764bf01bb
  have hBridge3 : q11EdgeS004G037082E2AtanDown = N3.frac (53616545533) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (53616545533 : Int) * (53616545533 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2874733954892262254089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G037082E2AtanDown * q11EdgeS004G037082E2AtanDown) = N3.frac (2874733954892262254089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082E2AtanDown ^ 2) = (q11EdgeS004G037082E2AtanDown * q11EdgeS004G037082E2AtanDown) := pow_two q11EdgeS004G037082E2AtanDown
  have hBridge10 : (q11EdgeS004G037082E2AtanDown ^ 2) = N3.frac (2874733954892262254089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (23757075398177729313313759158004148734947009763270881749714506969 : Int) * (2874733954892262254089 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (68295271316077129828944555667030002105637163813901742604769590221652763746383239246241 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G037082E2AtanP3 * (q11EdgeS004G037082E2AtanDown ^ 2)) = N3.frac (68295271316077129828944555667030002105637163813901742604769590221652763746383239246241) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (68295271316077129828944555667030002105637163813901742604769590221652763746383239246241 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (68295271316077129828944555667030002105637163813901742604769590221652763746383239246241 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G037082E2AtanP3 * (q11EdgeS004G037082E2AtanDown ^ 2)) = q11EdgeS004G037082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082E2AtanDown ^ 2) 3 q11EdgeS004G037082E2AtanP3 q11EdgeS004G037082E2AtanP4 q11EdgeS004G037082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_84b11745c1a964d3 : q11EdgeS004G037082E2AtanP5 = N3.frac (196330735410906483930235931605609833625035378238849708763860456327348386753320890673078858938014363980129449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G037082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082E2AtanP5_exact : (q11EdgeS004G037082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G037082E2AtanP5 := by
  have hBridge1 : q11EdgeS004G037082E2AtanP5 = N3.frac (196330735410906483930235931605609833625035378238849708763860456327348386753320890673078858938014363980129449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_84b11745c1a964d3
  have hBridge2 : q11EdgeS004G037082E2AtanP4 = N3.frac (68295271316077129828944555667030002105637163813901742604769590221652763746383239246241) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1c74f3fd454fc95d
  have hBridge3 : q11EdgeS004G037082E2AtanDown = N3.frac (53616545533) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (53616545533 : Int) * (53616545533 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2874733954892262254089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G037082E2AtanDown * q11EdgeS004G037082E2AtanDown) = N3.frac (2874733954892262254089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082E2AtanDown ^ 2) = (q11EdgeS004G037082E2AtanDown * q11EdgeS004G037082E2AtanDown) := pow_two q11EdgeS004G037082E2AtanDown
  have hBridge10 : (q11EdgeS004G037082E2AtanDown ^ 2) = N3.frac (2874733954892262254089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (68295271316077129828944555667030002105637163813901742604769590221652763746383239246241 : Int) * (2874733954892262254089 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (196330735410906483930235931605609833625035378238849708763860456327348386753320890673078858938014363980129449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G037082E2AtanP4 * (q11EdgeS004G037082E2AtanDown ^ 2)) = N3.frac (196330735410906483930235931605609833625035378238849708763860456327348386753320890673078858938014363980129449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (196330735410906483930235931605609833625035378238849708763860456327348386753320890673078858938014363980129449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (196330735410906483930235931605609833625035378238849708763860456327348386753320890673078858938014363980129449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G037082E2AtanP4 * (q11EdgeS004G037082E2AtanDown ^ 2)) = q11EdgeS004G037082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082E2AtanDown ^ 2) 4 q11EdgeS004G037082E2AtanP4 q11EdgeS004G037082E2AtanP5 q11EdgeS004G037082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_91126a1cc5ea1a43 : q11EdgeS004G037082E2AtanP6 = N3.frac (564398631474701515797691070803846093754182373382192312296247762094305854770987400696337555826980752539077469490381337770749566961) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G037082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082E2AtanP6_exact : (q11EdgeS004G037082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G037082E2AtanP6 := by
  have hBridge1 : q11EdgeS004G037082E2AtanP6 = N3.frac (564398631474701515797691070803846093754182373382192312296247762094305854770987400696337555826980752539077469490381337770749566961) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_91126a1cc5ea1a43
  have hBridge2 : q11EdgeS004G037082E2AtanP5 = N3.frac (196330735410906483930235931605609833625035378238849708763860456327348386753320890673078858938014363980129449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_84b11745c1a964d3
  have hBridge3 : q11EdgeS004G037082E2AtanDown = N3.frac (53616545533) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (53616545533 : Int) * (53616545533 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2874733954892262254089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G037082E2AtanDown * q11EdgeS004G037082E2AtanDown) = N3.frac (2874733954892262254089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082E2AtanDown ^ 2) = (q11EdgeS004G037082E2AtanDown * q11EdgeS004G037082E2AtanDown) := pow_two q11EdgeS004G037082E2AtanDown
  have hBridge10 : (q11EdgeS004G037082E2AtanDown ^ 2) = N3.frac (2874733954892262254089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (196330735410906483930235931605609833625035378238849708763860456327348386753320890673078858938014363980129449 : Int) * (2874733954892262254089 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (564398631474701515797691070803846093754182373382192312296247762094305854770987400696337555826980752539077469490381337770749566961 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G037082E2AtanP5 * (q11EdgeS004G037082E2AtanDown ^ 2)) = N3.frac (564398631474701515797691070803846093754182373382192312296247762094305854770987400696337555826980752539077469490381337770749566961) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (564398631474701515797691070803846093754182373382192312296247762094305854770987400696337555826980752539077469490381337770749566961 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (564398631474701515797691070803846093754182373382192312296247762094305854770987400696337555826980752539077469490381337770749566961 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G037082E2AtanP5 * (q11EdgeS004G037082E2AtanDown ^ 2)) = q11EdgeS004G037082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082E2AtanDown ^ 2) 5 q11EdgeS004G037082E2AtanP5 q11EdgeS004G037082E2AtanP6 q11EdgeS004G037082E2AtanP5_exact hBridge19
def q11EdgeS004G037082E2AtanSeries : QI := ⟨((7533546161148658819000282109146623125185365196174670187080664443612257149638528171842075700056181990295430474334950140503599091320334289549403088693117243189227 : Rat) / (45045 * 2 ^ 520)), ((7533546161289278192158723097166917034703981622589166901673479561314694647393517816971612067749420788363099855739078454408506710534623407297485455960847405193237 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS004G037082E2AtanShifted : QI := ⟨((4330662394947337585327135798458302882448525347558990406229396801592907304507289836917907455381020211026492943125079055542265178795134376706078947237836382927790331049360315899 : Rat) / (4295825958251953125 * 2 ^ 520)), ((4330662394960748093813660933367062688521711854584624987992160476404975546572830460739981311771914739886158821460814713647529835964564000595846072102145445716233648186541910533 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G037082E2AtanPositive : QI := ⟨((4330662394947337585327135798458302882448525347558990406229396801592907304507289836917907455381020211026492943125079055542265178795134376706078947237836382927790331049360315899 : Rat) / (4295825958251953125 * 2 ^ 520)), ((4330662394960748093813660933367062688521711854584624987992160476404975546572830460739981311771914739886158821460814713647529835964564000595846072102145445716233648186541910533 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G037082E2AtanValue : QI := ⟨((-161465498019 : Rat) / 549755813888), ((-80732749009 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_7faf39aa9cd04c6a : q11EdgeS004G037082E2AtanSeries.lo = N3.frac (7533546161148658819000282109146623125185365196174670187080664443612257149638528171842075700056181990295430474334950140503599091320334289549403088693117243189227) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G037082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_21d0795d4c490f3a : q11EdgeS004G037082E2AtanSeries.hi = N3.frac (7533546161289278192158723097166917034703981622589166901673479561314694647393517816971612067749420788363099855739078454408506710534623407297485455960847405193237) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G037082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082E2AtanSeries_exact : atser q11EdgeS004G037082E2AtanRatio = q11EdgeS004G037082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G037082E2AtanRatio q11EdgeS004G037082E2AtanDown q11EdgeS004G037082E2AtanUp q11EdgeS004G037082E2AtanH0 q11EdgeS004G037082E2AtanP6 q11EdgeS004G037082E2AtanSeries
    q11EdgeS004G037082E2AtanDown_exact q11EdgeS004G037082E2AtanUp_exact q11EdgeS004G037082E2AtanH0_exact q11EdgeS004G037082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G037082E2AtanDown = N3.frac (53616545533) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G037082E2AtanUp = N3.frac (26808272767) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G037082E2AtanH0 = N3.frac (8940413773580425151790442048732289654965017512108082484687718672327041346991655621657242591114264243092298450481621209031693) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9bdeae736ca45269
  have hBridge7 : q11EdgeS004G037082E2AtanP6 = N3.frac (564398631474701515797691070803846093754182373382192312296247762094305854770987400696337555826980752539077469490381337770749566961) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_91126a1cc5ea1a43
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (53616545533 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 53616545533 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G037082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (53616545533 : Int) * (8940413773580425151790442048732289654965017512108082484687718672327041346991655621657242591114264243092298450481621209031693 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (479354102175035217588470672580052613212776720960085383357578843480717119448151756209640968305704849995552000591873189333706278574577369 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G037082E2AtanDown * q11EdgeS004G037082E2AtanH0) = N3.frac (479354102175035217588470672580052613212776720960085383357578843480717119448151756209640968305704849995552000591873189333706278574577369) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (53616545533 : Int) * (564398631474701515797691070803846093754182373382192312296247762094305854770987400696337555826980752539077469490381337770749566961 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (30261104923226220759351022114021940997295306131632321323594323921378701302357131256804498468335242988426052504745449302118846872504488935213 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G037082E2AtanDown * q11EdgeS004G037082E2AtanP6) = N3.frac (30261104923226220759351022114021940997295306131632321323594323921378701302357131256804498468335242988426052504745449302118846872504488935213) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (30261104923226220759351022114021940997295306131632321323594323921378701302357131256804498468335242988426052504745449302118846872504488935213 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (30261104923226220759351022114021940997295306131632321323594323921378701302357131256804498468335242988426052504745449302118846872504488935213 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G037082E2AtanDown * q11EdgeS004G037082E2AtanP6) / (13 : Rat)) = N3.frac (30261104923226220759351022114021940997295306131632321323594323921378701302357131256804498468335242988426052504745449302118846872504488935213) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((479354102175035217588470672580052613212776720960085383357578843480717119448151756209640968305704849995552000591873189333706278574577369 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (30261104923226220759351022114021940997295306131632321323594323921378701302357131256804498468335242988426052504745449302118846872504488935213 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (7533546161148658819000282109146623125185365196174670187080664443612257149638528171842075700056181990295430474334950140503599091320334289549403088693117243189227 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G037082E2AtanDown * q11EdgeS004G037082E2AtanH0) - ((q11EdgeS004G037082E2AtanDown * q11EdgeS004G037082E2AtanP6) / (13 : Rat))) = N3.frac (7533546161148658819000282109146623125185365196174670187080664443612257149638528171842075700056181990295430474334950140503599091320334289549403088693117243189227) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((479354102175035217588470672580052613212776720960085383357578843480717119448151756209640968305704849995552000591873189333706278574577369 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (30261104923226220759351022114021940997295306131632321323594323921378701302357131256804498468335242988426052504745449302118846872504488935213 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (7533546161148659028709739227104332987487948446346721298337135935824243922147192946996475725391101599950604859898184050296142949206297953233011915149225564215317 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G037082E2AtanDown * q11EdgeS004G037082E2AtanH0) + ((q11EdgeS004G037082E2AtanDown * q11EdgeS004G037082E2AtanP6) / (13 : Rat))) = N3.frac (7533546161148659028709739227104332987487948446346721298337135935824243922147192946996475725391101599950604859898184050296142949206297953233011915149225564215317) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((26808272767 : Int) * 1099511627776 - (53616545533 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G037082E2AtanUp - q11EdgeS004G037082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((7533546161148659028709739227104332987487948446346721298337135935824243922147192946996475725391101599950604859898184050296142949206297953233011915149225564215317 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (7533546161289278192158723097166917034703981622589166901673479561314694647393517816971612067749420788363099855739078454408506710534623407297485455960847405193237 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G037082E2AtanDown * q11EdgeS004G037082E2AtanH0) + ((q11EdgeS004G037082E2AtanDown * q11EdgeS004G037082E2AtanP6) / (13 : Rat))) + (q11EdgeS004G037082E2AtanUp - q11EdgeS004G037082E2AtanDown)) = N3.frac (7533546161289278192158723097166917034703981622589166901673479561314694647393517816971612067749420788363099855739078454408506710534623407297485455960847405193237) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G037082E2AtanSeries.lo = N3.frac (7533546161148658819000282109146623125185365196174670187080664443612257149638528171842075700056181990295430474334950140503599091320334289549403088693117243189227) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7faf39aa9cd04c6a
  have hBridge52 : q11EdgeS004G037082E2AtanSeries.hi = N3.frac (7533546161289278192158723097166917034703981622589166901673479561314694647393517816971612067749420788363099855739078454408506710534623407297485455960847405193237) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_21d0795d4c490f3a
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (7533546161148658819000282109146623125185365196174670187080664443612257149638528171842075700056181990295430474334950140503599091320334289549403088693117243189227 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (7533546161148658819000282109146623125185365196174670187080664443612257149638528171842075700056181990295430474334950140503599091320334289549403088693117243189227 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G037082E2AtanDown * q11EdgeS004G037082E2AtanH0) - ((q11EdgeS004G037082E2AtanDown * q11EdgeS004G037082E2AtanP6) / (13 : Rat))) = q11EdgeS004G037082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (7533546161289278192158723097166917034703981622589166901673479561314694647393517816971612067749420788363099855739078454408506710534623407297485455960847405193237 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (7533546161289278192158723097166917034703981622589166901673479561314694647393517816971612067749420788363099855739078454408506710534623407297485455960847405193237 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G037082E2AtanDown * q11EdgeS004G037082E2AtanH0) + ((q11EdgeS004G037082E2AtanDown * q11EdgeS004G037082E2AtanP6) / (13 : Rat))) + (q11EdgeS004G037082E2AtanUp - q11EdgeS004G037082E2AtanDown)) = q11EdgeS004G037082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_9eb7e9b06a70df09 : q11EdgeS004G037082E2AtanShifted.lo = N3.frac (4330662394947337585327135798458302882448525347558990406229396801592907304507289836917907455381020211026492943125079055542265178795134376706078947237836382927790331049360315899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G037082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_87e77d76e4f532c3 : q11EdgeS004G037082E2AtanShifted.hi = N3.frac (4330662394960748093813660933367062688521711854584624987992160476404975546572830460739981311771914739886158821460814713647529835964564000595846072102145445716233648186541910533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G037082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082E2AtanShifted_exact : atanS q11EdgeS004G037082E2AtanReduced = q11EdgeS004G037082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G037082E2AtanReduced q11EdgeS004G037082E2AtanRatio q11EdgeS004G037082E2AtanIndex q11EdgeS004G037082E2AtanSeries q11EdgeS004G037082E2AtanShifted
    q11EdgeS004G037082E2AtanIndex_exact q11EdgeS004G037082E2AtanRatio_exact q11EdgeS004G037082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G037082E2AtanSeries.lo = N3.frac (7533546161148658819000282109146623125185365196174670187080664443612257149638528171842075700056181990295430474334950140503599091320334289549403088693117243189227) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7faf39aa9cd04c6a
  have hBridge9 : q11EdgeS004G037082E2AtanSeries.hi = N3.frac (7533546161289278192158723097166917034703981622589166901673479561314694647393517816971612067749420788363099855739078454408506710534623407297485455960847405193237) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_21d0795d4c490f3a
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (7533546161148658819000282109146623125185365196174670187080664443612257149638528171842075700056181990295430474334950140503599091320334289549403088693117243189227 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (4330662394947337585327135798458302882448525347558990406229396801592907304507289836917907455381020211026492943125079055542265178795134376706078947237836382927790331049360315899 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G037082E2AtanSeries.lo) = N3.frac (4330662394947337585327135798458302882448525347558990406229396801592907304507289836917907455381020211026492943125079055542265178795134376706078947237836382927790331049360315899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (7533546161289278192158723097166917034703981622589166901673479561314694647393517816971612067749420788363099855739078454408506710534623407297485455960847405193237 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (4330662394960748093813660933367062688521711854584624987992160476404975546572830460739981311771914739886158821460814713647529835964564000595846072102145445716233648186541910533 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G037082E2AtanSeries.hi) = N3.frac (4330662394960748093813660933367062688521711854584624987992160476404975546572830460739981311771914739886158821460814713647529835964564000595846072102145445716233648186541910533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G037082E2AtanShifted.lo = N3.frac (4330662394947337585327135798458302882448525347558990406229396801592907304507289836917907455381020211026492943125079055542265178795134376706078947237836382927790331049360315899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9eb7e9b06a70df09
  have hBridge21 : q11EdgeS004G037082E2AtanShifted.hi = N3.frac (4330662394960748093813660933367062688521711854584624987992160476404975546572830460739981311771914739886158821460814713647529835964564000595846072102145445716233648186541910533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_87e77d76e4f532c3
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (4330662394947337585327135798458302882448525347558990406229396801592907304507289836917907455381020211026492943125079055542265178795134376706078947237836382927790331049360315899 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (4330662394947337585327135798458302882448525347558990406229396801592907304507289836917907455381020211026492943125079055542265178795134376706078947237836382927790331049360315899 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G037082E2AtanSeries.lo) = q11EdgeS004G037082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (4330662394960748093813660933367062688521711854584624987992160476404975546572830460739981311771914739886158821460814713647529835964564000595846072102145445716233648186541910533 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (4330662394960748093813660933367062688521711854584624987992160476404975546572830460739981311771914739886158821460814713647529835964564000595846072102145445716233648186541910533 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G037082E2AtanSeries.hi) = q11EdgeS004G037082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G037082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_aa7b142de926e661 : q11EdgeS004G037082E2AtanPositive.lo = N3.frac (4330662394947337585327135798458302882448525347558990406229396801592907304507289836917907455381020211026492943125079055542265178795134376706078947237836382927790331049360315899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G037082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d7a0a06c2d7c17e9 : q11EdgeS004G037082E2AtanPositive.hi = N3.frac (4330662394960748093813660933367062688521711854584624987992160476404975546572830460739981311771914739886158821460814713647529835964564000595846072102145445716233648186541910533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G037082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082E2AtanPositive_exact : atanP q11EdgeS004G037082E2AtanMagnitude = q11EdgeS004G037082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G037082E2AtanMagnitude q11EdgeS004G037082E2AtanReduced q11EdgeS004G037082E2AtanShifted q11EdgeS004G037082E2AtanPositive
    q11EdgeS004G037082E2AtanReduced_exact q11EdgeS004G037082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G037082E2AtanMagnitude = N3.frac (2163307026868609268279) (7152583400850000000000) := rfl
  have hInt5 : 0 < (7152583400850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7152583400849999999999 rfl
  have hInt6 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt7 : (2163307026868609268279 : Int) * 1 ≤ (1 : Int) * 7152583400850000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4989276373981390731721 rfl
  have hBridge8 : q11EdgeS004G037082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G037082E2AtanShifted.lo = N3.frac (4330662394947337585327135798458302882448525347558990406229396801592907304507289836917907455381020211026492943125079055542265178795134376706078947237836382927790331049360315899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9eb7e9b06a70df09
  have hBridge10 : q11EdgeS004G037082E2AtanShifted.hi = N3.frac (4330662394960748093813660933367062688521711854584624987992160476404975546572830460739981311771914739886158821460814713647529835964564000595846072102145445716233648186541910533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_87e77d76e4f532c3
  have hBridge11 : q11EdgeS004G037082E2AtanPositive.lo = N3.frac (4330662394947337585327135798458302882448525347558990406229396801592907304507289836917907455381020211026492943125079055542265178795134376706078947237836382927790331049360315899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aa7b142de926e661
  have hBridge12 : q11EdgeS004G037082E2AtanPositive.hi = N3.frac (4330662394960748093813660933367062688521711854584624987992160476404975546572830460739981311771914739886158821460814713647529835964564000595846072102145445716233648186541910533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d7a0a06c2d7c17e9
  have hInt13 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (4330662394947337585327135798458302882448525347558990406229396801592907304507289836917907455381020211026492943125079055542265178795134376706078947237836382927790331049360315899 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (4330662394947337585327135798458302882448525347558990406229396801592907304507289836917907455381020211026492943125079055542265178795134376706078947237836382927790331049360315899 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS004G037082E2AtanShifted.lo = q11EdgeS004G037082E2AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt19 : (4330662394960748093813660933367062688521711854584624987992160476404975546572830460739981311771914739886158821460814713647529835964564000595846072102145445716233648186541910533 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (4330662394960748093813660933367062688521711854584624987992160476404975546572830460739981311771914739886158821460814713647529835964564000595846072102145445716233648186541910533 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS004G037082E2AtanShifted.hi = q11EdgeS004G037082E2AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS004G037082E2AtanValue_exact : atanI q11EdgeS004G037082E2AtanArgument = q11EdgeS004G037082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G037082E2AtanArgument q11EdgeS004G037082E2AtanMagnitude q11EdgeS004G037082E2AtanPositive q11EdgeS004G037082E2AtanValue
    q11EdgeS004G037082E2AtanMagnitude_exact q11EdgeS004G037082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G037082E2AtanArgument = N3.frac (-2163307026868609268279) (7152583400850000000000) := rfl
  have hInt5 : 0 < (7152583400850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7152583400849999999999 rfl
  have hInt6 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt7 : (-2163307026868609268279 : Int) * 1 < (0 : Int) * 7152583400850000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2163307026868609268278 rfl
  have hBridge8 : q11EdgeS004G037082E2AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G037082E2AtanPositive.lo = N3.frac (4330662394947337585327135798458302882448525347558990406229396801592907304507289836917907455381020211026492943125079055542265178795134376706078947237836382927790331049360315899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aa7b142de926e661
  have hBridge10 : q11EdgeS004G037082E2AtanPositive.hi = N3.frac (4330662394960748093813660933367062688521711854584624987992160476404975546572830460739981311771914739886158821460814713647529835964564000595846072102145445716233648186541910533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d7a0a06c2d7c17e9
  have hBridge11 : (-q11EdgeS004G037082E2AtanPositive.hi) = N3.frac (-4330662394960748093813660933367062688521711854584624987992160476404975546572830460739981311771914739886158821460814713647529835964564000595846072102145445716233648186541910533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (4330662394960748093813660933367062688521711854584624987992160476404975546572830460739981311771914739886158821460814713647529835964564000595846072102145445716233648186541910533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : (-322930996038 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (-4330662394960748093813660933367062688521711854584624987992160476404975546572830460739981311771914739886158821460814713647529835964564000595846072102145445716233648186541910533 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2838560885304458729205615603989250007108219366237517831148852768417681308680870412872508630054581731606944762353142559436375537041814238176942396015206590472393453416210235392 rfl
  have hInt14 : (-4330662394960748093813660933367062688521711854584624987992160476404975546572830460739981311771914739886158821460814713647529835964564000595846072102145445716233648186541910533 : Int) * 1099511627776 < ((-322930996038 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 11906427107963712324268797385370670374051644730163467513078633199171353377223986119599181500827453544279224306299451780424643595069126514831775956511137601527606546583789764607 rfl
  have hBridge15 : (rdn (-q11EdgeS004G037082E2AtanPositive.hi)) = N3.frac (-322930996038) 1099511627776 := root129_rdn_cert (-322930996038 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS004G037082E2AtanPositive.lo) = N3.frac (-4330662394947337585327135798458302882448525347558990406229396801592907304507289836917907455381020211026492943125079055542265178795134376706078947237836382927790331049360315899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (4330662394947337585327135798458302882448525347558990406229396801592907304507289836917907455381020211026492943125079055542265178795134376706078947237836382927790331049360315899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((-322930996036 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (-4330662394947337585327135798458302882448525347558990406229396801592907304507289836917907455381020211026492943125079055542265178795134376706078947237836382927790331049360315899 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2838582907359400921199698231560716552943494423169784043942050523506014398838922320846922470396385416130262967466699379217510793444181734296124795559163545083924862352937189375 rfl
  have hInt19 : (-4330662394947337585327135798458302882448525347558990406229396801592907304507289836917907455381020211026492943125079055542265178795134376706078947237836382927790331049360315899 : Int) * 1099511627776 ≤ (-322930996036 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 11906405085908770132274714757799203828216369673231201300285435444083020287065934211624767660485649859755906101185894960643508338666759018712593556967180646916075137647062810624 rfl
  have hBridge20 : (rup (-q11EdgeS004G037082E2AtanPositive.lo)) = N3.frac (-322930996036) 1099511627776 := root129_rup_cert (-322930996036 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS004G037082E2AtanValue.lo = N3.frac (-161465498019) (549755813888) := rfl
  have hBridge22 : q11EdgeS004G037082E2AtanValue.hi = N3.frac (-80732749009) (274877906944) := rfl
  have hInt23 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-322930996038 : Int) * 549755813888 = (-161465498019 : Int) * 1099511627776 := rfl
  have hBridge26 : (rdn (-q11EdgeS004G037082E2AtanPositive.hi)) = q11EdgeS004G037082E2AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (-322930996036 : Int) * 274877906944 = (-80732749009 : Int) * 1099511627776 := rfl
  have hBridge30 : (rup (-q11EdgeS004G037082E2AtanPositive.lo)) = q11EdgeS004G037082E2AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS004G037082E2 : EV := ⟨⟨((-14856112855 : Rat) / 1099511627776), ((-3714028213 : Rat) / 274877906944)⟩, ⟨((79534264197 : Rat) / 1099511627776), ((39767132099 : Rat) / 549755813888)⟩, ⟨((-161465498019 : Rat) / 549755813888), ((-80732749009 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS004G037082E2AtU_exact : edge q11EdgeS004G037082E2U q11EdgeS004G037082Y = q11EdgeS004G037082E2 := by
  refine q11Edge082_exact q11EdgeS004G037082E2U q11EdgeS004G037082Y q11EdgeS004G037082E2LogArgument q11EdgeS004G037082E2AtanArgument q11EdgeS004G037082E2LogValue q11EdgeS004G037082E2AtanValue q11EdgeS004G037082E2
    q11EdgeS004G037082E2LogArgument_exact q11EdgeS004G037082E2AtanArgument_exact q11EdgeS004G037082E2LogValue_exact q11EdgeS004G037082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G037082E2U = N3.frac (-2163307026868609268279) (6951124093976657645000) := rfl
  have hBridge5 : q11EdgeS004G037082Y = N3.frac (1430516680170000000) (1390224818795331529) := rfl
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
  have hInt16 : 0 < (6951124093976657645000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6951124093976657644999 rfl
  have hInt17 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt18 : (-2163307026868609268279 : Int) * 1 < (0 : Int) * 6951124093976657645000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2163307026868609268278 rfl
  have hBridge19 : q11EdgeS004G037082E2U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1390224818795331529 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1390224818795331528 rfl
  have hInt22 : (0 : Int) * 1390224818795331529 ≤ (1430516680170000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1430516680170000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G037082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G037082E2LogValue.lo = N3.frac (79534264197) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G037082E2LogValue.hi = N3.frac (39767132099) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (79534264197 : Int) * (1099511627776 : Int) = (79534264197 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082E2LogValue.lo) = N3.frac (79534264197) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (39767132099 : Int) * (549755813888 : Int) = (39767132099 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082E2LogValue.hi) = N3.frac (39767132099) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G037082E2AtanValue.lo = N3.frac (-161465498019) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G037082E2AtanValue.hi = N3.frac (-80732749009) (274877906944) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((39767132099 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-509988681789 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082E2LogValue.hi) - (1 : Rat)) = N3.frac (-509988681789) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (6951124093976657645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (3821420883720624022100912373760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (-2163307026868609268279 : Int) * (-509988681789 : Int) * (3821420883720624022100912373760000 : Int) = (1103262098937602845233315062671131 : Int) * 6951124093976657645000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS004G037082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082E2LogValue.hi) - (1 : Rat))) = N3.frac (1103262098937602845233315062671131) (3821420883720624022100912373760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1390224818795331529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (5970970130813475034532675584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1430516680170000000 : Int) * (-161465498019 : Int) * (5970970130813475034532675584 : Int) = (-1804524126469809309243984375 : Int) * 1390224818795331529 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G037082Y * q11EdgeS004G037082E2AtanValue.lo) = N3.frac (-1804524126469809309243984375) (5970970130813475034532675584) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (3821420883720624022100912373760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (5970970130813475034532675584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (3821420883720624022100912373760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((1103262098937602845233315062671131 : Int) * 5970970130813475034532675584 + (-1804524126469809309243984375 : Int) * 3821420883720624022100912373760000) * (3821420883720624022100912373760000 : Int) = (-51633342003075112682834937328869 : Int) * 3821420883720624022100912373760000 * 5970970130813475034532675584 := rfl
  have hBridge57 : ((q11EdgeS004G037082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS004G037082Y * q11EdgeS004G037082E2AtanValue.lo)) = N3.frac (-51633342003075112682834937328869) (3821420883720624022100912373760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((79534264197 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-1019977363579 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082E2LogValue.lo) - (1 : Rat)) = N3.frac (-1019977363579) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (6951124093976657645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (7642841767441248044201824747520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (-2163307026868609268279 : Int) * (-1019977363579 : Int) * (7642841767441248044201824747520000 : Int) = (2206524197877368997493498734610541 : Int) * 6951124093976657645000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G037082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082E2LogValue.lo) - (1 : Rat))) = N3.frac (2206524197877368997493498734610541) (7642841767441248044201824747520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1390224818795331529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2985485065406737517266337792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1430516680170000000 : Int) * (-80732749009 : Int) * (2985485065406737517266337792 : Int) = (-902262063229316698840078125 : Int) * 1390224818795331529 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS004G037082Y * q11EdgeS004G037082E2AtanValue.hi) = N3.frac (-902262063229316698840078125) (2985485065406737517266337792) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (7642841767441248044201824747520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2985485065406737517266337792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (7642841767441248044201824747520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((2206524197877368997493498734610541 : Int) * 2985485065406737517266337792 + (-902262063229316698840078125 : Int) * 7642841767441248044201824747520000) * (7642841767441248044201824747520000 : Int) = (-103266683989681751537101265389459 : Int) * 7642841767441248044201824747520000 * 2985485065406737517266337792 := rfl
  have hBridge77 : ((q11EdgeS004G037082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS004G037082Y * q11EdgeS004G037082E2AtanValue.hi)) = N3.frac (-103266683989681751537101265389459) (7642841767441248044201824747520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (3821420883720624022100912373760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-14856112855 : Int) * 3821420883720624022100912373760000 ≤ (-51633342003075112682834937328869 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1691393219856704066256801057734656 rfl
  have hInt80 : (-51633342003075112682834937328869 : Int) * 1099511627776 < ((-14856112855 : Int)+1) * 3821420883720624022100912373760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2130027663863919955844111316025343 rfl
  have hBridge81 : (rdn ((q11EdgeS004G037082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS004G037082Y * q11EdgeS004G037082E2AtanValue.lo))) = N3.frac (-14856112855) 1099511627776 := root129_rdn_cert (-14856112855 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (7642841767441248044201824747520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-14856112852 : Int)-1) * 7642841767441248044201824747520000 < (-103266683989681751537101265389459 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6204381371066838392771916192546815 rfl
  have hInt84 : (-103266683989681751537101265389459 : Int) * 1099511627776 ≤ (-14856112852 : Int) * 7642841767441248044201824747520000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1438460396374409651429908554973184 rfl
  have hBridge85 : (rup ((q11EdgeS004G037082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS004G037082Y * q11EdgeS004G037082E2AtanValue.hi))) = N3.frac (-14856112852) 1099511627776 := root129_rup_cert (-14856112852 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G037082E2.g.lo = N3.frac (-14856112855) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-14856112855 : Int) * 1099511627776 = (-14856112855 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G037082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS004G037082Y * q11EdgeS004G037082E2AtanValue.lo))) = q11EdgeS004G037082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G037082E2.g.hi = N3.frac (-3714028213) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-14856112852 : Int) * 274877906944 = (-3714028213 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G037082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS004G037082Y * q11EdgeS004G037082E2AtanValue.hi))) = q11EdgeS004G037082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G037082E2.l.lo = N3.frac (79534264197) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (79534264197 : Int) * 1099511627776 = (79534264197 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082E2LogValue.lo) = q11EdgeS004G037082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G037082E2.l.hi = N3.frac (39767132099) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (39767132099 : Int) * 549755813888 = (39767132099 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082E2LogValue.hi) = q11EdgeS004G037082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G037082E2.a.lo = N3.frac (-161465498019) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (-161465498019 : Int) * 549755813888 = (-161465498019 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G037082E2AtanValue.lo = q11EdgeS004G037082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G037082E2.a.hi = N3.frac (-80732749009) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (-80732749009 : Int) * 274877906944 = (-80732749009 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS004G037082E2AtanValue.hi = q11EdgeS004G037082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G037082E2_exact : edge (q11EdgeS004G037082X - 2) q11EdgeS004G037082Y = q11EdgeS004G037082E2 := by
  rw [q11EdgeS004G037082E2U_exact]
  exact q11EdgeS004G037082E2AtU_exact

end Li2Lean.P0.Q11Data
end
