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
def q11EdgeS004G037082F02U : Rat := ((29116751396026350134221 : Rat) / 6951124093976657645000)
def q11EdgeS004G037082F02LogArgument : Rat := ((898944661164117361211451372574605464715276841 : Rat) / 48318126169862809623498142125536946025000000)
def q11EdgeS004G037082F02AtanArgument : Rat := ((29116751396026350134221 : Rat) / 7152583400850000000000)
theorem q11EdgeS004G037082F02U_exact : q11EdgeS004G037082X + frequencyEdge 2 = q11EdgeS004G037082F02U := by
  have hBridge1 : q11EdgeS004G037082X = N3.frac (11738941161084706021721) (6951124093976657645000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (6951124093976657645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6951124093976657645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11738941161084706021721 : Int) * 2 + (5 : Int) * 6951124093976657645000) * (6951124093976657645000 : Int) = (29116751396026350134221 : Int) * 6951124093976657645000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G037082X + frequencyEdge 2) = N3.frac (29116751396026350134221) (6951124093976657645000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G037082F02U = N3.frac (29116751396026350134221) (6951124093976657645000) := rfl
  have hInt9 : (6951124093976657645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6951124093976657645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (29116751396026350134221 : Int) * 6951124093976657645000 = (29116751396026350134221 : Int) * 6951124093976657645000 := rfl
  have hBridge12 : (q11EdgeS004G037082X + frequencyEdge 2) = q11EdgeS004G037082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G037082F02LogArgument_exact : q11EdgeS004G037082F02U ^ 2 + q11EdgeS004G037082Y ^ 2 = q11EdgeS004G037082F02LogArgument := by
  have hBridge1 : q11EdgeS004G037082F02U = N3.frac (29116751396026350134221) (6951124093976657645000) := rfl
  have hInt2 : (6951124093976657645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (6951124093976657645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (48318126169862809623498142125536946025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29116751396026350134221 : Int) * (29116751396026350134221 : Int) * (48318126169862809623498142125536946025000000 : Int) = (847785211858002409430728872574605464715276841 : Int) * 6951124093976657645000 * 6951124093976657645000 := rfl
  have hBridge6 : (q11EdgeS004G037082F02U * q11EdgeS004G037082F02U) = N3.frac (847785211858002409430728872574605464715276841) (48318126169862809623498142125536946025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082F02U ^ 2) = (q11EdgeS004G037082F02U * q11EdgeS004G037082F02U) := pow_two q11EdgeS004G037082F02U
  have hBridge8 : (q11EdgeS004G037082F02U ^ 2) = N3.frac (847785211858002409430728872574605464715276841) (48318126169862809623498142125536946025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((847785211858002409430728872574605464715276841 : Int) * 1932725046794512384939925685021477841 + (2046377972244598071228900000000000000 : Int) * 48318126169862809623498142125536946025000000) * (48318126169862809623498142125536946025000000 : Int) = (898944661164117361211451372574605464715276841 : Int) * 48318126169862809623498142125536946025000000 * 1932725046794512384939925685021477841 := rfl
  have hBridge21 : ((q11EdgeS004G037082F02U ^ 2) + (q11EdgeS004G037082Y ^ 2)) = N3.frac (898944661164117361211451372574605464715276841) (48318126169862809623498142125536946025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G037082F02LogArgument = N3.frac (898944661164117361211451372574605464715276841) (48318126169862809623498142125536946025000000) := rfl
  have hInt23 : (48318126169862809623498142125536946025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (48318126169862809623498142125536946025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (898944661164117361211451372574605464715276841 : Int) * 48318126169862809623498142125536946025000000 = (898944661164117361211451372574605464715276841 : Int) * 48318126169862809623498142125536946025000000 := rfl
  have hBridge26 : ((q11EdgeS004G037082F02U ^ 2) + (q11EdgeS004G037082Y ^ 2)) = q11EdgeS004G037082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G037082F02AtanArgument_exact : q11EdgeS004G037082F02U / q11EdgeS004G037082Y = q11EdgeS004G037082F02AtanArgument := by
  have hBridge1 : q11EdgeS004G037082F02U = N3.frac (29116751396026350134221) (6951124093976657645000) := rfl
  have hBridge2 : q11EdgeS004G037082Y = N3.frac (1430516680170000000) (1390224818795331529) := rfl
  have hInt3 : (6951124093976657645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1390224818795331529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7152583400850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1430516680170000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29116751396026350134221 : Int) * 1390224818795331529 * (7152583400850000000000 : Int) = (29116751396026350134221 : Int) * 6951124093976657645000 * (1430516680170000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G037082F02U / q11EdgeS004G037082Y) = N3.frac (29116751396026350134221) (7152583400850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G037082F02AtanArgument = N3.frac (29116751396026350134221) (7152583400850000000000) := rfl
  have hInt10 : (7152583400850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7152583400850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (29116751396026350134221 : Int) * 7152583400850000000000 = (29116751396026350134221 : Int) * 7152583400850000000000 := rfl
  have hBridge13 : (q11EdgeS004G037082F02U / q11EdgeS004G037082Y) = q11EdgeS004G037082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G037082F02LogK : Int := 4
def q11EdgeS004G037082F02LogDown : Rat := ((1278505845045 : Rat) / 1099511627776)
def q11EdgeS004G037082F02LogUp : Rat := ((639252922523 : Rat) / 549755813888)
def q11EdgeS004G037082F02LogY : Rat := ((178994217269 : Rat) / 2378017472821)
theorem q11EdgeS004G037082F02LogK_exact : logRed q11EdgeS004G037082F02LogArgument = q11EdgeS004G037082F02LogK := by
  have hBridge1 : q11EdgeS004G037082F02LogArgument = N3.frac (898944661164117361211451372574605464715276841) (48318126169862809623498142125536946025000000) := rfl
  have hInt2 : (48318126169862809623498142125536946025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-946929118120993670799366994454402203435239 : Int) * 898944661164117361211451372574605464715276841 + (17617340379533390544557542660623600379221964 : Int) * 48318126169862809623498142125536946025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G037082F02LogArgument.num = (898944661164117361211451372574605464715276841 : Int) ∧ q11EdgeS004G037082F02LogArgument.den = (48318126169862809623498142125536946025000000 : Nat) := N3.canonical hInt2 (-946929118120993670799366994454402203435239) (17617340379533390544557542660623600379221964) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 898944661164117361211451372574605464715276841 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (898944661164117361211451372574605464715276841 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 898944661164117361211451372574605464715276841 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 145 ≤ 48318126169862809623498142125536946025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (48318126169862809623498142125536946025000000 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 48318126169862809623498142125536946025000000 = 145 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (48318126169862809623498142125536946025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (773090018717804953975970274008591136400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (898944661164117361211451372574605464715276841 : Int) * 1 * (773090018717804953975970274008591136400000000 : Int) = (898944661164117361211451372574605464715276841 : Int) * 48318126169862809623498142125536946025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS004G037082F02LogArgument / pow2z (4 : Int)) = N3.frac (898944661164117361211451372574605464715276841) (773090018717804953975970274008591136400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (773090018717804953975970274008591136400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 773090018717804953975970274008591136399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (898944661164117361211451372574605464715276841 : Int) * 3 ≤ (4 : Int) * 773090018717804953975970274008591136400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 395526091378867732269526978310548151454169477 rfl
  have hBridge42 : (q11EdgeS004G037082F02LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (773090018717804953975970274008591136400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 773090018717804953975970274008591136399999999 rfl
  have hInt45 : (2 : Int) * 773090018717804953975970274008591136400000000 ≤ (898944661164117361211451372574605464715276841 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1150653946056742175682413569706634121345830523 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G037082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (149 : Int) - 145 = 4 := rfl
  have he : (Nat.log2 q11EdgeS004G037082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G037082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 898944661164117361211451372574605464715276841 : Int) - (Nat.log2 48318126169862809623498142125536946025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G037082F02LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS004G037082F02LogDown_exact : rdn (q11EdgeS004G037082F02LogArgument / pow2z q11EdgeS004G037082F02LogK) = q11EdgeS004G037082F02LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G037082F02LogK = pow2z (4 : Int) := by simp only [q11EdgeS004G037082F02LogK]
  have hBridge8 : pow2z q11EdgeS004G037082F02LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082F02LogArgument = N3.frac (898944661164117361211451372574605464715276841) (48318126169862809623498142125536946025000000) := rfl
  have hInt10 : (48318126169862809623498142125536946025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (773090018717804953975970274008591136400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (898944661164117361211451372574605464715276841 : Int) * 1 * (773090018717804953975970274008591136400000000 : Int) = (898944661164117361211451372574605464715276841 : Int) * 48318126169862809623498142125536946025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS004G037082F02LogArgument / pow2z q11EdgeS004G037082F02LogK) = N3.frac (898944661164117361211451372574605464715276841) (773090018717804953975970274008591136400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (773090018717804953975970274008591136400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1278505845045 : Int) * 773090018717804953975970274008591136400000000 ≤ (898944661164117361211451372574605464715276841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 441360837369454195819888077100112684385135616 rfl
  have hInt18 : (898944661164117361211451372574605464715276841 : Int) * 1099511627776 < ((1278505845045 : Int)+1) * 773090018717804953975970274008591136400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 331729181348350758156082196908478452014864383 rfl
  have hBridge19 : (rdn (q11EdgeS004G037082F02LogArgument / pow2z q11EdgeS004G037082F02LogK)) = N3.frac (1278505845045) 1099511627776 := root129_rdn_cert (1278505845045 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G037082F02LogDown = N3.frac (1278505845045) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1278505845045 : Int) * 1099511627776 = (1278505845045 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G037082F02LogArgument / pow2z q11EdgeS004G037082F02LogK)) = q11EdgeS004G037082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G037082F02LogUp_exact : rup (q11EdgeS004G037082F02LogArgument / pow2z q11EdgeS004G037082F02LogK) = q11EdgeS004G037082F02LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G037082F02LogK = pow2z (4 : Int) := by simp only [q11EdgeS004G037082F02LogK]
  have hBridge8 : pow2z q11EdgeS004G037082F02LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082F02LogArgument = N3.frac (898944661164117361211451372574605464715276841) (48318126169862809623498142125536946025000000) := rfl
  have hInt10 : (48318126169862809623498142125536946025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (773090018717804953975970274008591136400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (898944661164117361211451372574605464715276841 : Int) * 1 * (773090018717804953975970274008591136400000000 : Int) = (898944661164117361211451372574605464715276841 : Int) * 48318126169862809623498142125536946025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS004G037082F02LogArgument / pow2z q11EdgeS004G037082F02LogK) = N3.frac (898944661164117361211451372574605464715276841) (773090018717804953975970274008591136400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (773090018717804953975970274008591136400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1278505845046 : Int)-1) * 773090018717804953975970274008591136400000000 < (898944661164117361211451372574605464715276841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 441360837369454195819888077100112684385135615 rfl
  have hInt18 : (898944661164117361211451372574605464715276841 : Int) * 1099511627776 ≤ (1278505845046 : Int) * 773090018717804953975970274008591136400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 331729181348350758156082196908478452014864384 rfl
  have hBridge19 : (rup (q11EdgeS004G037082F02LogArgument / pow2z q11EdgeS004G037082F02LogK)) = N3.frac (1278505845046) 1099511627776 := root129_rup_cert (1278505845046 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G037082F02LogUp = N3.frac (639252922523) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1278505845046 : Int) * 549755813888 = (639252922523 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G037082F02LogArgument / pow2z q11EdgeS004G037082F02LogK)) = q11EdgeS004G037082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G037082F02LogY_exact : logCoordinate q11EdgeS004G037082F02LogDown = q11EdgeS004G037082F02LogY := by
  have hBridge1 : q11EdgeS004G037082F02LogDown = N3.frac (1278505845045) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1278505845045 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (178994217269 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G037082F02LogDown - (1 : Rat)) = N3.frac (178994217269) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1278505845045 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2378017472821 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G037082F02LogDown + (1 : Rat)) = N3.frac (2378017472821) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2378017472821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2378017472821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (178994217269 : Int) * 1099511627776 * (2378017472821 : Int) = (178994217269 : Int) * 1099511627776 * (2378017472821 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G037082F02LogDown - (1 : Rat)) / (q11EdgeS004G037082F02LogDown + (1 : Rat))) = N3.frac (178994217269) (2378017472821) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G037082F02LogDown = ((q11EdgeS004G037082F02LogDown - (1 : Rat)) / (q11EdgeS004G037082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G037082F02LogDown = N3.frac (178994217269) (2378017472821) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G037082F02LogY = N3.frac (178994217269) (2378017472821) := rfl
  have hInt23 : (2378017472821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2378017472821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (178994217269 : Int) * 2378017472821 = (178994217269 : Int) * 2378017472821 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G037082F02LogDown = q11EdgeS004G037082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G037082F02LogH0 : Rat := ((2867991212595837449661693066712314925848402167467549605947316414289675570373861459840735306043162410034367297004638343137846804 : Rat) / 2862566682999430449230917670664537806855260157154143684381615924412200295005665643724677943128999755067423561369641660239369495)
def q11EdgeS004G037082F02LogH1 : Rat := ((169310573967477438368287721095035209876805669778675456524843755069810720399454856900068578054851506469 : Rat) / 506203949881861973832693939984198688229299089273203763970162097078982803880437199693943917220597591695)
def q11EdgeS004G037082F02LogH2 : Rat := ((17975756686286271054928771530333917151875995656609073023767409663812422792864 : Rat) / 89514923930961440707000096683686904746751513519260601848795453400395786045895)
def q11EdgeS004G037082F02LogH3 : Rat := ((3179902097776004074034445529816844093429665110160319 : Rat) / 22161206469309889244310700375816486653726344735712933)
def q11EdgeS004G037082F02LogH4 : Rat := ((62492988479803408011043700 : Rat) / 559841743003155571896106059)
def q11EdgeS004G037082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G037082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G037082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G037082F02LogP1 : Rat := ((32038929815741977818361 : Rat) / 5654967101041975473698041)
def q11EdgeS004G037082F02LogP2 : Rat := ((1026493023738040284719060325749369749108726321 : Rat) / 31978652913867084046624387266690456931784047237681)
def q11EdgeS004G037082F02LogP3 : Rat := ((32887737943891836682072528085056474338472108761476583294842997779881 : Rat) / 180838230163558466074747670068054353023740431352041619896556471515951082921)
def q11EdgeS004G037082F02LogP4 : Rat := ((1053687927782864935458801340863862218790178550819132743898363766307904082766748270878195041 : Rat) / 1022634242185579745116553414109492299453129473279199523172044640563601624000883231704937206506257761)
def q11EdgeS004G037082F02LogP5 : Rat := ((33759033565929811296678694028495219587138974809215034282878482884893768269158508773560815991340319641086628947801 : Rat) / 5782962995958445351981651859928359205768202337685138756326496816994344030314476047928642309351514656701865780544730626746201)
def q11EdgeS004G037082F02LogP6 : Rat := ((1081603307066102853425707192229180020335812411960476510294618076658922164172646447369771228561788880767250147029133393072912294928374161 : Rat) / 32702465488688147039696204528186242001614120521253028573484076267051741583435344928717696827103202634323359711541671631756583688765783549352617892241)
theorem q11EdgeS004G037082F02LogH6_exact : hsum (q11EdgeS004G037082F02LogY ^ 2) 6 0 = q11EdgeS004G037082F02LogH6 := by
  have hBridge1 : q11EdgeS004G037082F02LogY = N3.frac (178994217269) (2378017472821) := rfl
  have hInt2 : (2378017472821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2378017472821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5654967101041975473698041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (178994217269 : Int) * (178994217269 : Int) * (5654967101041975473698041 : Int) = (32038929815741977818361 : Int) * 2378017472821 * 2378017472821 := rfl
  have hBridge6 : (q11EdgeS004G037082F02LogY * q11EdgeS004G037082F02LogY) = N3.frac (32038929815741977818361) (5654967101041975473698041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082F02LogY ^ 2) = (q11EdgeS004G037082F02LogY * q11EdgeS004G037082F02LogY) := pow_two q11EdgeS004G037082F02LogY
  have hBridge8 : (q11EdgeS004G037082F02LogY ^ 2) = N3.frac (32038929815741977818361) (5654967101041975473698041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G037082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G037082F02LogH5_exact : hsum (q11EdgeS004G037082F02LogY ^ 2) 5 1 = q11EdgeS004G037082F02LogH5 := by
  have hBridge1 : q11EdgeS004G037082F02LogY = N3.frac (178994217269) (2378017472821) := rfl
  have hInt2 : (2378017472821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2378017472821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5654967101041975473698041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (178994217269 : Int) * (178994217269 : Int) * (5654967101041975473698041 : Int) = (32038929815741977818361 : Int) * 2378017472821 * 2378017472821 := rfl
  have hBridge6 : (q11EdgeS004G037082F02LogY * q11EdgeS004G037082F02LogY) = N3.frac (32038929815741977818361) (5654967101041975473698041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082F02LogY ^ 2) = (q11EdgeS004G037082F02LogY * q11EdgeS004G037082F02LogY) := pow_two q11EdgeS004G037082F02LogY
  have hBridge8 : (q11EdgeS004G037082F02LogY ^ 2) = N3.frac (32038929815741977818361) (5654967101041975473698041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G037082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5654967101041975473698041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32038929815741977818361 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5654967101041975473698041 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G037082F02LogY ^ 2) * q11EdgeS004G037082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G037082F02LogY ^ 2) * q11EdgeS004G037082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G037082F02LogY ^ 2) * q11EdgeS004G037082F02LogH6)) = q11EdgeS004G037082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G037082F02LogY ^ 2) 5 0 q11EdgeS004G037082F02LogH6 q11EdgeS004G037082F02LogH5 q11EdgeS004G037082F02LogH6_exact hBridge32
theorem q11EdgeS004G037082F02LogH4_exact : hsum (q11EdgeS004G037082F02LogY ^ 2) 4 2 = q11EdgeS004G037082F02LogH4 := by
  have hBridge1 : q11EdgeS004G037082F02LogY = N3.frac (178994217269) (2378017472821) := rfl
  have hInt2 : (2378017472821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2378017472821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5654967101041975473698041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (178994217269 : Int) * (178994217269 : Int) * (5654967101041975473698041 : Int) = (32038929815741977818361 : Int) * 2378017472821 * 2378017472821 := rfl
  have hBridge6 : (q11EdgeS004G037082F02LogY * q11EdgeS004G037082F02LogY) = N3.frac (32038929815741977818361) (5654967101041975473698041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082F02LogY ^ 2) = (q11EdgeS004G037082F02LogY * q11EdgeS004G037082F02LogY) := pow_two q11EdgeS004G037082F02LogY
  have hBridge8 : (q11EdgeS004G037082F02LogY ^ 2) = N3.frac (32038929815741977818361) (5654967101041975473698041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082F02LogH4 = N3.frac (62492988479803408011043700) (559841743003155571896106059) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G037082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5654967101041975473698041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (62204638111461730210678451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32038929815741977818361 : Int) * (1 : Int) * (62204638111461730210678451 : Int) = (32038929815741977818361 : Int) * 5654967101041975473698041 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G037082F02LogY ^ 2) * q11EdgeS004G037082F02LogH5) = N3.frac (32038929815741977818361) (62204638111461730210678451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (62204638111461730210678451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (559841743003155571896106059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 62204638111461730210678451 + (32038929815741977818361 : Int) * 9) * (559841743003155571896106059 : Int) = (62492988479803408011043700 : Int) * 9 * 62204638111461730210678451 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G037082F02LogY ^ 2) * q11EdgeS004G037082F02LogH5)) = N3.frac (62492988479803408011043700) (559841743003155571896106059) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (559841743003155571896106059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (559841743003155571896106059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (62492988479803408011043700 : Int) * 559841743003155571896106059 = (62492988479803408011043700 : Int) * 559841743003155571896106059 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G037082F02LogY ^ 2) * q11EdgeS004G037082F02LogH5)) = q11EdgeS004G037082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G037082F02LogY ^ 2) 4 1 q11EdgeS004G037082F02LogH5 q11EdgeS004G037082F02LogH4 q11EdgeS004G037082F02LogH5_exact hBridge32
theorem q11EdgeS004G037082F02LogH3_exact : hsum (q11EdgeS004G037082F02LogY ^ 2) 3 3 = q11EdgeS004G037082F02LogH3 := by
  have hBridge1 : q11EdgeS004G037082F02LogY = N3.frac (178994217269) (2378017472821) := rfl
  have hInt2 : (2378017472821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2378017472821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5654967101041975473698041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (178994217269 : Int) * (178994217269 : Int) * (5654967101041975473698041 : Int) = (32038929815741977818361 : Int) * 2378017472821 * 2378017472821 := rfl
  have hBridge6 : (q11EdgeS004G037082F02LogY * q11EdgeS004G037082F02LogY) = N3.frac (32038929815741977818361) (5654967101041975473698041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082F02LogY ^ 2) = (q11EdgeS004G037082F02LogY * q11EdgeS004G037082F02LogY) := pow_two q11EdgeS004G037082F02LogY
  have hBridge8 : (q11EdgeS004G037082F02LogY ^ 2) = N3.frac (32038929815741977818361) (5654967101041975473698041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082F02LogH3 = N3.frac (3179902097776004074034445529816844093429665110160319) (22161206469309889244310700375816486653726344735712933) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G037082F02LogH4 = N3.frac (62492988479803408011043700) (559841743003155571896106059) := rfl
  have hInt19 : (5654967101041975473698041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (559841743003155571896106059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3165886638472841320615814339402355236246620676530419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32038929815741977818361 : Int) * (62492988479803408011043700 : Int) * (3165886638472841320615814339402355236246620676530419 : Int) = (2002208471880393345518741487784122454720633375700 : Int) * 5654967101041975473698041 * 559841743003155571896106059 := rfl
  have hBridge23 : ((q11EdgeS004G037082F02LogY ^ 2) * q11EdgeS004G037082F02LogH4) = N3.frac (2002208471880393345518741487784122454720633375700) (3165886638472841320615814339402355236246620676530419) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3165886638472841320615814339402355236246620676530419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22161206469309889244310700375816486653726344735712933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3165886638472841320615814339402355236246620676530419 + (2002208471880393345518741487784122454720633375700 : Int) * 7) * (22161206469309889244310700375816486653726344735712933 : Int) = (3179902097776004074034445529816844093429665110160319 : Int) * 7 * 3165886638472841320615814339402355236246620676530419 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G037082F02LogY ^ 2) * q11EdgeS004G037082F02LogH4)) = N3.frac (3179902097776004074034445529816844093429665110160319) (22161206469309889244310700375816486653726344735712933) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22161206469309889244310700375816486653726344735712933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22161206469309889244310700375816486653726344735712933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3179902097776004074034445529816844093429665110160319 : Int) * 22161206469309889244310700375816486653726344735712933 = (3179902097776004074034445529816844093429665110160319 : Int) * 22161206469309889244310700375816486653726344735712933 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G037082F02LogY ^ 2) * q11EdgeS004G037082F02LogH4)) = q11EdgeS004G037082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G037082F02LogY ^ 2) 3 2 q11EdgeS004G037082F02LogH4 q11EdgeS004G037082F02LogH3 q11EdgeS004G037082F02LogH4_exact hBridge32
theorem q11EdgeS004G037082F02LogH2_exact : hsum (q11EdgeS004G037082F02LogY ^ 2) 2 4 = q11EdgeS004G037082F02LogH2 := by
  have hBridge1 : q11EdgeS004G037082F02LogY = N3.frac (178994217269) (2378017472821) := rfl
  have hInt2 : (2378017472821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2378017472821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5654967101041975473698041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (178994217269 : Int) * (178994217269 : Int) * (5654967101041975473698041 : Int) = (32038929815741977818361 : Int) * 2378017472821 * 2378017472821 := rfl
  have hBridge6 : (q11EdgeS004G037082F02LogY * q11EdgeS004G037082F02LogY) = N3.frac (32038929815741977818361) (5654967101041975473698041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082F02LogY ^ 2) = (q11EdgeS004G037082F02LogY * q11EdgeS004G037082F02LogY) := pow_two q11EdgeS004G037082F02LogY
  have hBridge8 : (q11EdgeS004G037082F02LogY ^ 2) = N3.frac (32038929815741977818361) (5654967101041975473698041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082F02LogH2 = N3.frac (17975756686286271054928771530333917151875995656609073023767409663812422792864) (89514923930961440707000096683686904746751513519260601848795453400395786045895) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G037082F02LogH3 = N3.frac (3179902097776004074034445529816844093429665110160319) (22161206469309889244310700375816486653726344735712933) := rfl
  have hInt19 : (5654967101041975473698041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22161206469309889244310700375816486653726344735712933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17902984786192288141400019336737380949350302703852120369759090680079157209179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32038929815741977818361 : Int) * (3179902097776004074034445529816844093429665110160319 : Int) * (17902984786192288141400019336737380949350302703852120369759090680079157209179 : Int) = (14554380018796582705750438719307240505138590551390530801663796746653116737 : Int) * 5654967101041975473698041 * 22161206469309889244310700375816486653726344735712933 := rfl
  have hBridge23 : ((q11EdgeS004G037082F02LogY ^ 2) * q11EdgeS004G037082F02LogH3) = N3.frac (14554380018796582705750438719307240505138590551390530801663796746653116737) (17902984786192288141400019336737380949350302703852120369759090680079157209179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17902984786192288141400019336737380949350302703852120369759090680079157209179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (89514923930961440707000096683686904746751513519260601848795453400395786045895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17902984786192288141400019336737380949350302703852120369759090680079157209179 + (14554380018796582705750438719307240505138590551390530801663796746653116737 : Int) * 5) * (89514923930961440707000096683686904746751513519260601848795453400395786045895 : Int) = (17975756686286271054928771530333917151875995656609073023767409663812422792864 : Int) * 5 * 17902984786192288141400019336737380949350302703852120369759090680079157209179 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G037082F02LogY ^ 2) * q11EdgeS004G037082F02LogH3)) = N3.frac (17975756686286271054928771530333917151875995656609073023767409663812422792864) (89514923930961440707000096683686904746751513519260601848795453400395786045895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (89514923930961440707000096683686904746751513519260601848795453400395786045895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (89514923930961440707000096683686904746751513519260601848795453400395786045895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17975756686286271054928771530333917151875995656609073023767409663812422792864 : Int) * 89514923930961440707000096683686904746751513519260601848795453400395786045895 = (17975756686286271054928771530333917151875995656609073023767409663812422792864 : Int) * 89514923930961440707000096683686904746751513519260601848795453400395786045895 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G037082F02LogY ^ 2) * q11EdgeS004G037082F02LogH3)) = q11EdgeS004G037082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G037082F02LogY ^ 2) 2 3 q11EdgeS004G037082F02LogH3 q11EdgeS004G037082F02LogH2 q11EdgeS004G037082F02LogH3_exact hBridge32
theorem q11EdgeS004G037082F02LogH1_exact : hsum (q11EdgeS004G037082F02LogY ^ 2) 1 5 = q11EdgeS004G037082F02LogH1 := by
  have hBridge1 : q11EdgeS004G037082F02LogY = N3.frac (178994217269) (2378017472821) := rfl
  have hInt2 : (2378017472821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2378017472821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5654967101041975473698041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (178994217269 : Int) * (178994217269 : Int) * (5654967101041975473698041 : Int) = (32038929815741977818361 : Int) * 2378017472821 * 2378017472821 := rfl
  have hBridge6 : (q11EdgeS004G037082F02LogY * q11EdgeS004G037082F02LogY) = N3.frac (32038929815741977818361) (5654967101041975473698041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082F02LogY ^ 2) = (q11EdgeS004G037082F02LogY * q11EdgeS004G037082F02LogY) := pow_two q11EdgeS004G037082F02LogY
  have hBridge8 : (q11EdgeS004G037082F02LogY ^ 2) = N3.frac (32038929815741977818361) (5654967101041975473698041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082F02LogH1 = N3.frac (169310573967477438368287721095035209876805669778675456524843755069810720399454856900068578054851506469) (506203949881861973832693939984198688229299089273203763970162097078982803880437199693943917220597591695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G037082F02LogH2 = N3.frac (17975756686286271054928771530333917151875995656609073023767409663812422792864) (89514923930961440707000096683686904746751513519260601848795453400395786045895) := rfl
  have hInt19 : (5654967101041975473698041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (89514923930961440707000096683686904746751513519260601848795453400395786045895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (506203949881861973832693939984198688229299089273203763970162097078982803880437199693943917220597591695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32038929815741977818361 : Int) * (17975756686286271054928771530333917151875995656609073023767409663812422792864 : Int) * (506203949881861973832693939984198688229299089273203763970162097078982803880437199693943917220597591695 : Int) = (575924006856780424056407766968980467039306687607535201456389376816452439309123668753938981318975904 : Int) * 5654967101041975473698041 * 89514923930961440707000096683686904746751513519260601848795453400395786045895 := rfl
  have hBridge23 : ((q11EdgeS004G037082F02LogY ^ 2) * q11EdgeS004G037082F02LogH2) = N3.frac (575924006856780424056407766968980467039306687607535201456389376816452439309123668753938981318975904) (506203949881861973832693939984198688229299089273203763970162097078982803880437199693943917220597591695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (506203949881861973832693939984198688229299089273203763970162097078982803880437199693943917220597591695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (506203949881861973832693939984198688229299089273203763970162097078982803880437199693943917220597591695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 506203949881861973832693939984198688229299089273203763970162097078982803880437199693943917220597591695 + (575924006856780424056407766968980467039306687607535201456389376816452439309123668753938981318975904 : Int) * 3) * (506203949881861973832693939984198688229299089273203763970162097078982803880437199693943917220597591695 : Int) = (169310573967477438368287721095035209876805669778675456524843755069810720399454856900068578054851506469 : Int) * 3 * 506203949881861973832693939984198688229299089273203763970162097078982803880437199693943917220597591695 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G037082F02LogY ^ 2) * q11EdgeS004G037082F02LogH2)) = N3.frac (169310573967477438368287721095035209876805669778675456524843755069810720399454856900068578054851506469) (506203949881861973832693939984198688229299089273203763970162097078982803880437199693943917220597591695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (506203949881861973832693939984198688229299089273203763970162097078982803880437199693943917220597591695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (506203949881861973832693939984198688229299089273203763970162097078982803880437199693943917220597591695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (169310573967477438368287721095035209876805669778675456524843755069810720399454856900068578054851506469 : Int) * 506203949881861973832693939984198688229299089273203763970162097078982803880437199693943917220597591695 = (169310573967477438368287721095035209876805669778675456524843755069810720399454856900068578054851506469 : Int) * 506203949881861973832693939984198688229299089273203763970162097078982803880437199693943917220597591695 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G037082F02LogY ^ 2) * q11EdgeS004G037082F02LogH2)) = q11EdgeS004G037082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G037082F02LogY ^ 2) 1 4 q11EdgeS004G037082F02LogH2 q11EdgeS004G037082F02LogH1 q11EdgeS004G037082F02LogH2_exact hBridge32
theorem q11EdgeS004G037082F02LogH0_exact : hsum (q11EdgeS004G037082F02LogY ^ 2) 0 6 = q11EdgeS004G037082F02LogH0 := by
  have hBridge1 : q11EdgeS004G037082F02LogY = N3.frac (178994217269) (2378017472821) := rfl
  have hInt2 : (2378017472821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2378017472821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5654967101041975473698041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (178994217269 : Int) * (178994217269 : Int) * (5654967101041975473698041 : Int) = (32038929815741977818361 : Int) * 2378017472821 * 2378017472821 := rfl
  have hBridge6 : (q11EdgeS004G037082F02LogY * q11EdgeS004G037082F02LogY) = N3.frac (32038929815741977818361) (5654967101041975473698041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082F02LogY ^ 2) = (q11EdgeS004G037082F02LogY * q11EdgeS004G037082F02LogY) := pow_two q11EdgeS004G037082F02LogY
  have hBridge8 : (q11EdgeS004G037082F02LogY ^ 2) = N3.frac (32038929815741977818361) (5654967101041975473698041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082F02LogH0 = N3.frac (2867991212595837449661693066712314925848402167467549605947316414289675570373861459840735306043162410034367297004638343137846804) (2862566682999430449230917670664537806855260157154143684381615924412200295005665643724677943128999755067423561369641660239369495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G037082F02LogH1 = N3.frac (169310573967477438368287721095035209876805669778675456524843755069810720399454856900068578054851506469) (506203949881861973832693939984198688229299089273203763970162097078982803880437199693943917220597591695) := rfl
  have hInt19 : (5654967101041975473698041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (506203949881861973832693939984198688229299089273203763970162097078982803880437199693943917220597591695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2862566682999430449230917670664537806855260157154143684381615924412200295005665643724677943128999755067423561369641660239369495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32038929815741977818361 : Int) * (169310573967477438368287721095035209876805669778675456524843755069810720399454856900068578054851506469 : Int) * (2862566682999430449230917670664537806855260157154143684381615924412200295005665643724677943128999755067423561369641660239369495 : Int) = (5424529596407000430775396047777118993142010313405921565700489877475275368195816116057362914162654966943735634996682898477309 : Int) * 5654967101041975473698041 * 506203949881861973832693939984198688229299089273203763970162097078982803880437199693943917220597591695 := rfl
  have hBridge23 : ((q11EdgeS004G037082F02LogY ^ 2) * q11EdgeS004G037082F02LogH1) = N3.frac (5424529596407000430775396047777118993142010313405921565700489877475275368195816116057362914162654966943735634996682898477309) (2862566682999430449230917670664537806855260157154143684381615924412200295005665643724677943128999755067423561369641660239369495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2862566682999430449230917670664537806855260157154143684381615924412200295005665643724677943128999755067423561369641660239369495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2862566682999430449230917670664537806855260157154143684381615924412200295005665643724677943128999755067423561369641660239369495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2862566682999430449230917670664537806855260157154143684381615924412200295005665643724677943128999755067423561369641660239369495 + (5424529596407000430775396047777118993142010313405921565700489877475275368195816116057362914162654966943735634996682898477309 : Int) * 1) * (2862566682999430449230917670664537806855260157154143684381615924412200295005665643724677943128999755067423561369641660239369495 : Int) = (2867991212595837449661693066712314925848402167467549605947316414289675570373861459840735306043162410034367297004638343137846804 : Int) * 1 * 2862566682999430449230917670664537806855260157154143684381615924412200295005665643724677943128999755067423561369641660239369495 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G037082F02LogY ^ 2) * q11EdgeS004G037082F02LogH1)) = N3.frac (2867991212595837449661693066712314925848402167467549605947316414289675570373861459840735306043162410034367297004638343137846804) (2862566682999430449230917670664537806855260157154143684381615924412200295005665643724677943128999755067423561369641660239369495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2862566682999430449230917670664537806855260157154143684381615924412200295005665643724677943128999755067423561369641660239369495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2862566682999430449230917670664537806855260157154143684381615924412200295005665643724677943128999755067423561369641660239369495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2867991212595837449661693066712314925848402167467549605947316414289675570373861459840735306043162410034367297004638343137846804 : Int) * 2862566682999430449230917670664537806855260157154143684381615924412200295005665643724677943128999755067423561369641660239369495 = (2867991212595837449661693066712314925848402167467549605947316414289675570373861459840735306043162410034367297004638343137846804 : Int) * 2862566682999430449230917670664537806855260157154143684381615924412200295005665643724677943128999755067423561369641660239369495 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G037082F02LogY ^ 2) * q11EdgeS004G037082F02LogH1)) = q11EdgeS004G037082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G037082F02LogY ^ 2) 0 5 q11EdgeS004G037082F02LogH1 q11EdgeS004G037082F02LogH0 q11EdgeS004G037082F02LogH1_exact hBridge32
theorem q11EdgeS004G037082F02LogP0_exact : (q11EdgeS004G037082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G037082F02LogP0 := by
  have hBridge1 : q11EdgeS004G037082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G037082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G037082F02LogP1_exact : (q11EdgeS004G037082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G037082F02LogP1 := by
  have hBridge1 : q11EdgeS004G037082F02LogP1 = N3.frac (32038929815741977818361) (5654967101041975473698041) := rfl
  have hBridge2 : q11EdgeS004G037082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G037082F02LogY = N3.frac (178994217269) (2378017472821) := rfl
  have hInt4 : (2378017472821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2378017472821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5654967101041975473698041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (178994217269 : Int) * (178994217269 : Int) * (5654967101041975473698041 : Int) = (32038929815741977818361 : Int) * 2378017472821 * 2378017472821 := rfl
  have hBridge8 : (q11EdgeS004G037082F02LogY * q11EdgeS004G037082F02LogY) = N3.frac (32038929815741977818361) (5654967101041975473698041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082F02LogY ^ 2) = (q11EdgeS004G037082F02LogY * q11EdgeS004G037082F02LogY) := pow_two q11EdgeS004G037082F02LogY
  have hBridge10 : (q11EdgeS004G037082F02LogY ^ 2) = N3.frac (32038929815741977818361) (5654967101041975473698041) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5654967101041975473698041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5654967101041975473698041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (32038929815741977818361 : Int) * (5654967101041975473698041 : Int) = (32038929815741977818361 : Int) * 1 * 5654967101041975473698041 := rfl
  have hBridge15 : (q11EdgeS004G037082F02LogP0 * (q11EdgeS004G037082F02LogY ^ 2)) = N3.frac (32038929815741977818361) (5654967101041975473698041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5654967101041975473698041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5654967101041975473698041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (32038929815741977818361 : Int) * 5654967101041975473698041 = (32038929815741977818361 : Int) * 5654967101041975473698041 := rfl
  have hBridge19 : (q11EdgeS004G037082F02LogP0 * (q11EdgeS004G037082F02LogY ^ 2)) = q11EdgeS004G037082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082F02LogY ^ 2) 0 q11EdgeS004G037082F02LogP0 q11EdgeS004G037082F02LogP1 q11EdgeS004G037082F02LogP0_exact hBridge19
theorem q11EdgeS004G037082F02LogP2_exact : (q11EdgeS004G037082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G037082F02LogP2 := by
  have hBridge1 : q11EdgeS004G037082F02LogP2 = N3.frac (1026493023738040284719060325749369749108726321) (31978652913867084046624387266690456931784047237681) := rfl
  have hBridge2 : q11EdgeS004G037082F02LogP1 = N3.frac (32038929815741977818361) (5654967101041975473698041) := rfl
  have hBridge3 : q11EdgeS004G037082F02LogY = N3.frac (178994217269) (2378017472821) := rfl
  have hInt4 : (2378017472821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2378017472821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5654967101041975473698041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (178994217269 : Int) * (178994217269 : Int) * (5654967101041975473698041 : Int) = (32038929815741977818361 : Int) * 2378017472821 * 2378017472821 := rfl
  have hBridge8 : (q11EdgeS004G037082F02LogY * q11EdgeS004G037082F02LogY) = N3.frac (32038929815741977818361) (5654967101041975473698041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082F02LogY ^ 2) = (q11EdgeS004G037082F02LogY * q11EdgeS004G037082F02LogY) := pow_two q11EdgeS004G037082F02LogY
  have hBridge10 : (q11EdgeS004G037082F02LogY ^ 2) = N3.frac (32038929815741977818361) (5654967101041975473698041) := hBridge9.trans hBridge8
  have hInt11 : (5654967101041975473698041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5654967101041975473698041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (31978652913867084046624387266690456931784047237681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32038929815741977818361 : Int) * (32038929815741977818361 : Int) * (31978652913867084046624387266690456931784047237681 : Int) = (1026493023738040284719060325749369749108726321 : Int) * 5654967101041975473698041 * 5654967101041975473698041 := rfl
  have hBridge15 : (q11EdgeS004G037082F02LogP1 * (q11EdgeS004G037082F02LogY ^ 2)) = N3.frac (1026493023738040284719060325749369749108726321) (31978652913867084046624387266690456931784047237681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (31978652913867084046624387266690456931784047237681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (31978652913867084046624387266690456931784047237681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1026493023738040284719060325749369749108726321 : Int) * 31978652913867084046624387266690456931784047237681 = (1026493023738040284719060325749369749108726321 : Int) * 31978652913867084046624387266690456931784047237681 := rfl
  have hBridge19 : (q11EdgeS004G037082F02LogP1 * (q11EdgeS004G037082F02LogY ^ 2)) = q11EdgeS004G037082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082F02LogY ^ 2) 1 q11EdgeS004G037082F02LogP1 q11EdgeS004G037082F02LogP2 q11EdgeS004G037082F02LogP1_exact hBridge19
theorem q11EdgeS004G037082F02LogP3_exact : (q11EdgeS004G037082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G037082F02LogP3 := by
  have hBridge1 : q11EdgeS004G037082F02LogP3 = N3.frac (32887737943891836682072528085056474338472108761476583294842997779881) (180838230163558466074747670068054353023740431352041619896556471515951082921) := rfl
  have hBridge2 : q11EdgeS004G037082F02LogP2 = N3.frac (1026493023738040284719060325749369749108726321) (31978652913867084046624387266690456931784047237681) := rfl
  have hBridge3 : q11EdgeS004G037082F02LogY = N3.frac (178994217269) (2378017472821) := rfl
  have hInt4 : (2378017472821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2378017472821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5654967101041975473698041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (178994217269 : Int) * (178994217269 : Int) * (5654967101041975473698041 : Int) = (32038929815741977818361 : Int) * 2378017472821 * 2378017472821 := rfl
  have hBridge8 : (q11EdgeS004G037082F02LogY * q11EdgeS004G037082F02LogY) = N3.frac (32038929815741977818361) (5654967101041975473698041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082F02LogY ^ 2) = (q11EdgeS004G037082F02LogY * q11EdgeS004G037082F02LogY) := pow_two q11EdgeS004G037082F02LogY
  have hBridge10 : (q11EdgeS004G037082F02LogY ^ 2) = N3.frac (32038929815741977818361) (5654967101041975473698041) := hBridge9.trans hBridge8
  have hInt11 : (31978652913867084046624387266690456931784047237681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5654967101041975473698041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (180838230163558466074747670068054353023740431352041619896556471515951082921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1026493023738040284719060325749369749108726321 : Int) * (32038929815741977818361 : Int) * (180838230163558466074747670068054353023740431352041619896556471515951082921 : Int) = (32887737943891836682072528085056474338472108761476583294842997779881 : Int) * 31978652913867084046624387266690456931784047237681 * 5654967101041975473698041 := rfl
  have hBridge15 : (q11EdgeS004G037082F02LogP2 * (q11EdgeS004G037082F02LogY ^ 2)) = N3.frac (32887737943891836682072528085056474338472108761476583294842997779881) (180838230163558466074747670068054353023740431352041619896556471515951082921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (180838230163558466074747670068054353023740431352041619896556471515951082921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (180838230163558466074747670068054353023740431352041619896556471515951082921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (32887737943891836682072528085056474338472108761476583294842997779881 : Int) * 180838230163558466074747670068054353023740431352041619896556471515951082921 = (32887737943891836682072528085056474338472108761476583294842997779881 : Int) * 180838230163558466074747670068054353023740431352041619896556471515951082921 := rfl
  have hBridge19 : (q11EdgeS004G037082F02LogP2 * (q11EdgeS004G037082F02LogY ^ 2)) = q11EdgeS004G037082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082F02LogY ^ 2) 2 q11EdgeS004G037082F02LogP2 q11EdgeS004G037082F02LogP3 q11EdgeS004G037082F02LogP2_exact hBridge19
theorem q11EdgeS004G037082F02LogP4_exact : (q11EdgeS004G037082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G037082F02LogP4 := by
  have hBridge1 : q11EdgeS004G037082F02LogP4 = N3.frac (1053687927782864935458801340863862218790178550819132743898363766307904082766748270878195041) (1022634242185579745116553414109492299453129473279199523172044640563601624000883231704937206506257761) := rfl
  have hBridge2 : q11EdgeS004G037082F02LogP3 = N3.frac (32887737943891836682072528085056474338472108761476583294842997779881) (180838230163558466074747670068054353023740431352041619896556471515951082921) := rfl
  have hBridge3 : q11EdgeS004G037082F02LogY = N3.frac (178994217269) (2378017472821) := rfl
  have hInt4 : (2378017472821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2378017472821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5654967101041975473698041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (178994217269 : Int) * (178994217269 : Int) * (5654967101041975473698041 : Int) = (32038929815741977818361 : Int) * 2378017472821 * 2378017472821 := rfl
  have hBridge8 : (q11EdgeS004G037082F02LogY * q11EdgeS004G037082F02LogY) = N3.frac (32038929815741977818361) (5654967101041975473698041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082F02LogY ^ 2) = (q11EdgeS004G037082F02LogY * q11EdgeS004G037082F02LogY) := pow_two q11EdgeS004G037082F02LogY
  have hBridge10 : (q11EdgeS004G037082F02LogY ^ 2) = N3.frac (32038929815741977818361) (5654967101041975473698041) := hBridge9.trans hBridge8
  have hInt11 : (180838230163558466074747670068054353023740431352041619896556471515951082921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5654967101041975473698041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1022634242185579745116553414109492299453129473279199523172044640563601624000883231704937206506257761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32887737943891836682072528085056474338472108761476583294842997779881 : Int) * (32038929815741977818361 : Int) * (1022634242185579745116553414109492299453129473279199523172044640563601624000883231704937206506257761 : Int) = (1053687927782864935458801340863862218790178550819132743898363766307904082766748270878195041 : Int) * 180838230163558466074747670068054353023740431352041619896556471515951082921 * 5654967101041975473698041 := rfl
  have hBridge15 : (q11EdgeS004G037082F02LogP3 * (q11EdgeS004G037082F02LogY ^ 2)) = N3.frac (1053687927782864935458801340863862218790178550819132743898363766307904082766748270878195041) (1022634242185579745116553414109492299453129473279199523172044640563601624000883231704937206506257761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1022634242185579745116553414109492299453129473279199523172044640563601624000883231704937206506257761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1022634242185579745116553414109492299453129473279199523172044640563601624000883231704937206506257761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1053687927782864935458801340863862218790178550819132743898363766307904082766748270878195041 : Int) * 1022634242185579745116553414109492299453129473279199523172044640563601624000883231704937206506257761 = (1053687927782864935458801340863862218790178550819132743898363766307904082766748270878195041 : Int) * 1022634242185579745116553414109492299453129473279199523172044640563601624000883231704937206506257761 := rfl
  have hBridge19 : (q11EdgeS004G037082F02LogP3 * (q11EdgeS004G037082F02LogY ^ 2)) = q11EdgeS004G037082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082F02LogY ^ 2) 3 q11EdgeS004G037082F02LogP3 q11EdgeS004G037082F02LogP4 q11EdgeS004G037082F02LogP3_exact hBridge19
theorem q11EdgeS004G037082F02LogP5_exact : (q11EdgeS004G037082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G037082F02LogP5 := by
  have hBridge1 : q11EdgeS004G037082F02LogP5 = N3.frac (33759033565929811296678694028495219587138974809215034282878482884893768269158508773560815991340319641086628947801) (5782962995958445351981651859928359205768202337685138756326496816994344030314476047928642309351514656701865780544730626746201) := rfl
  have hBridge2 : q11EdgeS004G037082F02LogP4 = N3.frac (1053687927782864935458801340863862218790178550819132743898363766307904082766748270878195041) (1022634242185579745116553414109492299453129473279199523172044640563601624000883231704937206506257761) := rfl
  have hBridge3 : q11EdgeS004G037082F02LogY = N3.frac (178994217269) (2378017472821) := rfl
  have hInt4 : (2378017472821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2378017472821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5654967101041975473698041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (178994217269 : Int) * (178994217269 : Int) * (5654967101041975473698041 : Int) = (32038929815741977818361 : Int) * 2378017472821 * 2378017472821 := rfl
  have hBridge8 : (q11EdgeS004G037082F02LogY * q11EdgeS004G037082F02LogY) = N3.frac (32038929815741977818361) (5654967101041975473698041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082F02LogY ^ 2) = (q11EdgeS004G037082F02LogY * q11EdgeS004G037082F02LogY) := pow_two q11EdgeS004G037082F02LogY
  have hBridge10 : (q11EdgeS004G037082F02LogY ^ 2) = N3.frac (32038929815741977818361) (5654967101041975473698041) := hBridge9.trans hBridge8
  have hInt11 : (1022634242185579745116553414109492299453129473279199523172044640563601624000883231704937206506257761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5654967101041975473698041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5782962995958445351981651859928359205768202337685138756326496816994344030314476047928642309351514656701865780544730626746201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1053687927782864935458801340863862218790178550819132743898363766307904082766748270878195041 : Int) * (32038929815741977818361 : Int) * (5782962995958445351981651859928359205768202337685138756326496816994344030314476047928642309351514656701865780544730626746201 : Int) = (33759033565929811296678694028495219587138974809215034282878482884893768269158508773560815991340319641086628947801 : Int) * 1022634242185579745116553414109492299453129473279199523172044640563601624000883231704937206506257761 * 5654967101041975473698041 := rfl
  have hBridge15 : (q11EdgeS004G037082F02LogP4 * (q11EdgeS004G037082F02LogY ^ 2)) = N3.frac (33759033565929811296678694028495219587138974809215034282878482884893768269158508773560815991340319641086628947801) (5782962995958445351981651859928359205768202337685138756326496816994344030314476047928642309351514656701865780544730626746201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5782962995958445351981651859928359205768202337685138756326496816994344030314476047928642309351514656701865780544730626746201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5782962995958445351981651859928359205768202337685138756326496816994344030314476047928642309351514656701865780544730626746201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33759033565929811296678694028495219587138974809215034282878482884893768269158508773560815991340319641086628947801 : Int) * 5782962995958445351981651859928359205768202337685138756326496816994344030314476047928642309351514656701865780544730626746201 = (33759033565929811296678694028495219587138974809215034282878482884893768269158508773560815991340319641086628947801 : Int) * 5782962995958445351981651859928359205768202337685138756326496816994344030314476047928642309351514656701865780544730626746201 := rfl
  have hBridge19 : (q11EdgeS004G037082F02LogP4 * (q11EdgeS004G037082F02LogY ^ 2)) = q11EdgeS004G037082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082F02LogY ^ 2) 4 q11EdgeS004G037082F02LogP4 q11EdgeS004G037082F02LogP5 q11EdgeS004G037082F02LogP4_exact hBridge19
theorem q11EdgeS004G037082F02LogP6_exact : (q11EdgeS004G037082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G037082F02LogP6 := by
  have hBridge1 : q11EdgeS004G037082F02LogP6 = N3.frac (1081603307066102853425707192229180020335812411960476510294618076658922164172646447369771228561788880767250147029133393072912294928374161) (32702465488688147039696204528186242001614120521253028573484076267051741583435344928717696827103202634323359711541671631756583688765783549352617892241) := rfl
  have hBridge2 : q11EdgeS004G037082F02LogP5 = N3.frac (33759033565929811296678694028495219587138974809215034282878482884893768269158508773560815991340319641086628947801) (5782962995958445351981651859928359205768202337685138756326496816994344030314476047928642309351514656701865780544730626746201) := rfl
  have hBridge3 : q11EdgeS004G037082F02LogY = N3.frac (178994217269) (2378017472821) := rfl
  have hInt4 : (2378017472821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2378017472821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5654967101041975473698041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (178994217269 : Int) * (178994217269 : Int) * (5654967101041975473698041 : Int) = (32038929815741977818361 : Int) * 2378017472821 * 2378017472821 := rfl
  have hBridge8 : (q11EdgeS004G037082F02LogY * q11EdgeS004G037082F02LogY) = N3.frac (32038929815741977818361) (5654967101041975473698041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082F02LogY ^ 2) = (q11EdgeS004G037082F02LogY * q11EdgeS004G037082F02LogY) := pow_two q11EdgeS004G037082F02LogY
  have hBridge10 : (q11EdgeS004G037082F02LogY ^ 2) = N3.frac (32038929815741977818361) (5654967101041975473698041) := hBridge9.trans hBridge8
  have hInt11 : (5782962995958445351981651859928359205768202337685138756326496816994344030314476047928642309351514656701865780544730626746201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5654967101041975473698041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32702465488688147039696204528186242001614120521253028573484076267051741583435344928717696827103202634323359711541671631756583688765783549352617892241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33759033565929811296678694028495219587138974809215034282878482884893768269158508773560815991340319641086628947801 : Int) * (32038929815741977818361 : Int) * (32702465488688147039696204528186242001614120521253028573484076267051741583435344928717696827103202634323359711541671631756583688765783549352617892241 : Int) = (1081603307066102853425707192229180020335812411960476510294618076658922164172646447369771228561788880767250147029133393072912294928374161 : Int) * 5782962995958445351981651859928359205768202337685138756326496816994344030314476047928642309351514656701865780544730626746201 * 5654967101041975473698041 := rfl
  have hBridge15 : (q11EdgeS004G037082F02LogP5 * (q11EdgeS004G037082F02LogY ^ 2)) = N3.frac (1081603307066102853425707192229180020335812411960476510294618076658922164172646447369771228561788880767250147029133393072912294928374161) (32702465488688147039696204528186242001614120521253028573484076267051741583435344928717696827103202634323359711541671631756583688765783549352617892241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32702465488688147039696204528186242001614120521253028573484076267051741583435344928717696827103202634323359711541671631756583688765783549352617892241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (32702465488688147039696204528186242001614120521253028573484076267051741583435344928717696827103202634323359711541671631756583688765783549352617892241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1081603307066102853425707192229180020335812411960476510294618076658922164172646447369771228561788880767250147029133393072912294928374161 : Int) * 32702465488688147039696204528186242001614120521253028573484076267051741583435344928717696827103202634323359711541671631756583688765783549352617892241 = (1081603307066102853425707192229180020335812411960476510294618076658922164172646447369771228561788880767250147029133393072912294928374161 : Int) * 32702465488688147039696204528186242001614120521253028573484076267051741583435344928717696827103202634323359711541671631756583688765783549352617892241 := rfl
  have hBridge19 : (q11EdgeS004G037082F02LogP5 * (q11EdgeS004G037082F02LogY ^ 2)) = q11EdgeS004G037082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082F02LogY ^ 2) 5 q11EdgeS004G037082F02LogP5 q11EdgeS004G037082F02LogP6 q11EdgeS004G037082F02LogP5_exact hBridge19
def q11EdgeS004G037082F02LogPositive : QI := ⟨((1607164229549 : Rat) / 549755813888), ((803582114775 : Rat) / 274877906944)⟩
theorem q11EdgeS004G037082F02LogPositive_exact : logPos q11EdgeS004G037082F02LogArgument q11EdgeS004G037082F02LogK = q11EdgeS004G037082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G037082F02LogArgument q11EdgeS004G037082F02LogK q11EdgeS004G037082F02LogDown q11EdgeS004G037082F02LogUp q11EdgeS004G037082F02LogY q11EdgeS004G037082F02LogH0 q11EdgeS004G037082F02LogP6 q11EdgeS004G037082F02LogPositive
    q11EdgeS004G037082F02LogDown_exact q11EdgeS004G037082F02LogUp_exact q11EdgeS004G037082F02LogY_exact q11EdgeS004G037082F02LogH0_exact q11EdgeS004G037082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G037082F02LogDown = N3.frac (1278505845045) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G037082F02LogUp = N3.frac (639252922523) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G037082F02LogY = N3.frac (178994217269) (2378017472821) := rfl
  have hBridge7 : q11EdgeS004G037082F02LogH0 = N3.frac (2867991212595837449661693066712314925848402167467549605947316414289675570373861459840735306043162410034367297004638343137846804) (2862566682999430449230917670664537806855260157154143684381615924412200295005665643724677943128999755067423561369641660239369495) := rfl
  have hBridge8 : q11EdgeS004G037082F02LogP6 = N3.frac (1081603307066102853425707192229180020335812411960476510294618076658922164172646447369771228561788880767250147029133393072912294928374161) (32702465488688147039696204528186242001614120521253028573484076267051741583435344928717696827103202634323359711541671631756583688765783549352617892241) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1278505845045 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1278505845044 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G037082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2378017472821 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2378017472820 rfl
  have hInt15 : (0 : Int) * 2378017472821 ≤ (178994217269 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 178994217269 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G037082F02LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2378017472821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2862566682999430449230917670664537806855260157154143684381615924412200295005665643724677943128999755067423561369641660239369495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6807233589287898221062463582252396163121955568246188067681488148722950305429443681967062799831744358742962565871826862312784164430338995395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (178994217269 : Int) * (2867991212595837449661693066712314925848402167467549605947316414289675570373861459840735306043162410034367297004638343137846804 : Int) * (6807233589287898221062463582252396163121955568246188067681488148722950305429443681967062799831744358742962565871826862312784164430338995395 : Int) = (513353842232962097949751939329495009355260521720177097673969288826856205347020457701238093506609021113545205716996488492383926052013258276 : Int) * 2378017472821 * 2862566682999430449230917670664537806855260157154143684381615924412200295005665643724677943128999755067423561369641660239369495 := rfl
  have hBridge21 : (q11EdgeS004G037082F02LogY * q11EdgeS004G037082F02LogH0) = N3.frac (513353842232962097949751939329495009355260521720177097673969288826856205347020457701238093506609021113545205716996488492383926052013258276) (6807233589287898221062463582252396163121955568246188067681488148722950305429443681967062799831744358742962565871826862312784164430338995395) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (6807233589287898221062463582252396163121955568246188067681488148722950305429443681967062799831744358742962565871826862312784164430338995395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6807233589287898221062463582252396163121955568246188067681488148722950305429443681967062799831744358742962565871826862312784164430338995395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (513353842232962097949751939329495009355260521720177097673969288826856205347020457701238093506609021113545205716996488492383926052013258276 : Int) * (6807233589287898221062463582252396163121955568246188067681488148722950305429443681967062799831744358742962565871826862312784164430338995395 : Int) = (1026707684465924195899503878658990018710521043440354195347938577653712410694040915402476187013218042227090411433992976984767852104026516552 : Int) * 1 * 6807233589287898221062463582252396163121955568246188067681488148722950305429443681967062799831744358742962565871826862312784164430338995395 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G037082F02LogY * q11EdgeS004G037082F02LogH0)) = N3.frac (1026707684465924195899503878658990018710521043440354195347938577653712410694040915402476187013218042227090411433992976984767852104026516552) (6807233589287898221062463582252396163121955568246188067681488148722950305429443681967062799831744358742962565871826862312784164430338995395) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2378017472821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (32702465488688147039696204528186242001614120521253028573484076267051741583435344928717696827103202634323359711541671631756583688765783549352617892241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (77767034336426156185915620659702983867499535484778642228609105735660006028687675862837695796927608106629105654566453519579618472587398604607407930707410524281861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (178994217269 : Int) * (1081603307066102853425707192229180020335812411960476510294618076658922164172646447369771228561788880767250147029133393072912294928374161 : Int) * (77767034336426156185915620659702983867499535484778642228609105735660006028687675862837695796927608106629105654566453519579618472587398604607407930707410524281861 : Int) = (193600737343858937091181894115845797001702245208080466724445783214862011461278365827225804868013897315361508237004897432476042876990811366959586309 : Int) * 2378017472821 * 32702465488688147039696204528186242001614120521253028573484076267051741583435344928717696827103202634323359711541671631756583688765783549352617892241 := rfl
  have hBridge31 : (q11EdgeS004G037082F02LogY * q11EdgeS004G037082F02LogP6) = N3.frac (193600737343858937091181894115845797001702245208080466724445783214862011461278365827225804868013897315361508237004897432476042876990811366959586309) (77767034336426156185915620659702983867499535484778642228609105735660006028687675862837695796927608106629105654566453519579618472587398604607407930707410524281861) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2378017472821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2378017472821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5654967101041975473698041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (178994217269 : Int) * (178994217269 : Int) * (5654967101041975473698041 : Int) = (32038929815741977818361 : Int) * 2378017472821 * 2378017472821 := rfl
  have hBridge36 : (q11EdgeS004G037082F02LogY * q11EdgeS004G037082F02LogY) = N3.frac (32038929815741977818361) (5654967101041975473698041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G037082F02LogY ^ 2) = (q11EdgeS004G037082F02LogY * q11EdgeS004G037082F02LogY) := pow_two q11EdgeS004G037082F02LogY
  have hBridge38 : (q11EdgeS004G037082F02LogY ^ 2) = N3.frac (32038929815741977818361) (5654967101041975473698041) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5654967101041975473698041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5654967101041975473698041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5654967101041975473698041 - (32038929815741977818361 : Int) * 1) * (5654967101041975473698041 : Int) = (5622928171226233495879680 : Int) * 1 * 5654967101041975473698041 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G037082F02LogY ^ 2)) = N3.frac (5622928171226233495879680) (5654967101041975473698041) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (77767034336426156185915620659702983867499535484778642228609105735660006028687675862837695796927608106629105654566453519579618472587398604607407930707410524281861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5654967101041975473698041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (77326435388534123209630495044219386009087197562515680657261540177597174296357570628621793042539999040584527478020366757097884272040571521667525295503192652513280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5622928171226233495879680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (193600737343858937091181894115845797001702245208080466724445783214862011461278365827225804868013897315361508237004897432476042876990811366959586309 : Int) * 5654967101041975473698041 * (77326435388534123209630495044219386009087197562515680657261540177597174296357570628621793042539999040584527478020366757097884272040571521667525295503192652513280 : Int) = (193600737343858937091181894115845797001702245208080466724445783214862011461278365827225804868013897315361508237004897432476042876990811366959586309 : Int) * 77767034336426156185915620659702983867499535484778642228609105735660006028687675862837695796927608106629105654566453519579618472587398604607407930707410524281861 * (5622928171226233495879680 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G037082F02LogY * q11EdgeS004G037082F02LogP6) / ((1 : Rat) - (q11EdgeS004G037082F02LogY ^ 2))) = N3.frac (193600737343858937091181894115845797001702245208080466724445783214862011461278365827225804868013897315361508237004897432476042876990811366959586309) (77326435388534123209630495044219386009087197562515680657261540177597174296357570628621793042539999040584527478020366757097884272040571521667525295503192652513280) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (77326435388534123209630495044219386009087197562515680657261540177597174296357570628621793042539999040584527478020366757097884272040571521667525295503192652513280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (38663217694267061604815247522109693004543598781257840328630770088798587148178785314310896521269999520292263739010183378548942136020285760833762647751596326256640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (193600737343858937091181894115845797001702245208080466724445783214862011461278365827225804868013897315361508237004897432476042876990811366959586309 : Int) * (38663217694267061604815247522109693004543598781257840328630770088798587148178785314310896521269999520292263739010183378548942136020285760833762647751596326256640 : Int) = (193600737343858937091181894115845797001702245208080466724445783214862011461278365827225804868013897315361508237004897432476042876990811366959586309 : Int) * 1 * 77326435388534123209630495044219386009087197562515680657261540177597174296357570628621793042539999040584527478020366757097884272040571521667525295503192652513280 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G037082F02LogY * q11EdgeS004G037082F02LogP6) / ((1 : Rat) - (q11EdgeS004G037082F02LogY ^ 2)))) = N3.frac (193600737343858937091181894115845797001702245208080466724445783214862011461278365827225804868013897315361508237004897432476042876990811366959586309) (38663217694267061604815247522109693004543598781257840328630770088798587148178785314310896521269999520292263739010183378548942136020285760833762647751596326256640) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge60 : (q11EdgeS004G037082F02LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS004G037082F02LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS004G037082F02LogK : Rat) = N3.frac (4) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G037082F02LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((639252922523 : Int) * 1099511627776 - (1278505845045 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS004G037082F02LogUp - q11EdgeS004G037082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1278505845045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1278505845045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1278505845045 : Int) = (1 : Int) * 1099511627776 * (1278505845045 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G037082F02LogUp - q11EdgeS004G037082F02LogDown) / q11EdgeS004G037082F02LogDown) = N3.frac (1) (1278505845045) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (6807233589287898221062463582252396163121955568246188067681488148722950305429443681967062799831744358742962565871826862312784164430338995395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (38663217694267061604815247522109693004543598781257840328630770088798587148178785314310896521269999520292263739010183378548942136020285760833762647751596326256640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (7732643538853412320963049504421938600908719756251568065726154017759717429635757062862179304253999904058452747802036675709788427204057152166752529550319265251328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((1026707684465924195899503878658990018710521043440354195347938577653712410694040915402476187013218042227090411433992976984767852104026516552 : Int) * 38663217694267061604815247522109693004543598781257840328630770088798587148178785314310896521269999520292263739010183378548942136020285760833762647751596326256640 - (193600737343858937091181894115845797001702245208080466724445783214862011461278365827225804868013897315361508237004897432476042876990811366959586309 : Int) * 6807233589287898221062463582252396163121955568246188067681488148722950305429443681967062799831744358742962565871826862312784164430338995395) * (7732643538853412320963049504421938600908719756251568065726154017759717429635757062862179304253999904058452747802036675709788427204057152166752529550319265251328 : Int) = (1166283547999537021140834359394358391196764844240765169011118036474699203945467571320903126249485769163813959826205516011450150456850041637957166068656780874751 : Int) * 6807233589287898221062463582252396163121955568246188067681488148722950305429443681967062799831744358742962565871826862312784164430338995395 * 38663217694267061604815247522109693004543598781257840328630770088798587148178785314310896521269999520292263739010183378548942136020285760833762647751596326256640 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G037082F02LogY * q11EdgeS004G037082F02LogH0)) - ((2 : Rat) * ((q11EdgeS004G037082F02LogY * q11EdgeS004G037082F02LogP6) / ((1 : Rat) - (q11EdgeS004G037082F02LogY ^ 2))))) = N3.frac (1166283547999537021140834359394358391196764844240765169011118036474699203945467571320903126249485769163813959826205516011450150456850041637957166068656780874751) (7732643538853412320963049504421938600908719756251568065726154017759717429635757062862179304253999904058452747802036675709788427204057152166752529550319265251328) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G037082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (7732643538853412320963049504421938600908719756251568065726154017759717429635757062862179304253999904058452747802036675709788427204057152166752529550319265251328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3687211770464616928559803726397485065893516424299034149993016251449450220888021975928392078520774795560099004651087129454511846162823272784591927313956864000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((1166283547999537021140834359394358391196764844240765169011118036474699203945467571320903126249485769163813959826205516011450150456850041637957166068656780874751 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 7732643538853412320963049504421938600908719756251568065726154017759717429635757062862179304253999904058452747802036675709788427204057152166752529550319265251328) * (3687211770464616928559803726397485065893516424299034149993016251449450220888021975928392078520774795560099004651087129454511846162823272784591927313956864000000000000000000000 : Int) = (10779249103987130962205202219976403692874234518289684732201658095224304884336668047741146105064009837449608474534383653545307497731093557279751318741986769039990809073125750027 : Int) * 7732643538853412320963049504421938600908719756251568065726154017759717429635757062862179304253999904058452747802036675709788427204057152166752529550319265251328 * 250000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G037082F02LogY * q11EdgeS004G037082F02LogH0)) - ((2 : Rat) * ((q11EdgeS004G037082F02LogY * q11EdgeS004G037082F02LogP6) / ((1 : Rat) - (q11EdgeS004G037082F02LogY ^ 2))))) + ((q11EdgeS004G037082F02LogK : Rat) * L2.lo)) = N3.frac (10779249103987130962205202219976403692874234518289684732201658095224304884336668047741146105064009837449608474534383653545307497731093557279751318741986769039990809073125750027) (3687211770464616928559803726397485065893516424299034149993016251449450220888021975928392078520774795560099004651087129454511846162823272784591927313956864000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (6807233589287898221062463582252396163121955568246188067681488148722950305429443681967062799831744358742962565871826862312784164430338995395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (38663217694267061604815247522109693004543598781257840328630770088798587148178785314310896521269999520292263739010183378548942136020285760833762647751596326256640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (38663217694267061604815247522109693004543598781257840328630770088798587148178785314310896521269999520292263739010183378548942136020285760833762647751596326256640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((1026707684465924195899503878658990018710521043440354195347938577653712410694040915402476187013218042227090411433992976984767852104026516552 : Int) * 38663217694267061604815247522109693004543598781257840328630770088798587148178785314310896521269999520292263739010183378548942136020285760833762647751596326256640 + (193600737343858937091181894115845797001702245208080466724445783214862011461278365827225804868013897315361508237004897432476042876990811366959586309 : Int) * 6807233589287898221062463582252396163121955568246188067681488148722950305429443681967062799831744358742962565871826862312784164430338995395) * (38663217694267061604815247522109693004543598781257840328630770088798587148178785314310896521269999520292263739010183378548942136020285760833762647751596326256640 : Int) = (5831417739998072307178859514845974319772055912797829249546006343306944911293767580627438187979083297428805826925658303073724762079115160275539811966017823546373 : Int) * 6807233589287898221062463582252396163121955568246188067681488148722950305429443681967062799831744358742962565871826862312784164430338995395 * 38663217694267061604815247522109693004543598781257840328630770088798587148178785314310896521269999520292263739010183378548942136020285760833762647751596326256640 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G037082F02LogY * q11EdgeS004G037082F02LogH0)) + ((2 : Rat) * ((q11EdgeS004G037082F02LogY * q11EdgeS004G037082F02LogP6) / ((1 : Rat) - (q11EdgeS004G037082F02LogY ^ 2))))) = N3.frac (5831417739998072307178859514845974319772055912797829249546006343306944911293767580627438187979083297428805826925658303073724762079115160275539811966017823546373) (38663217694267061604815247522109693004543598781257840328630770088798587148178785314310896521269999520292263739010183378548942136020285760833762647751596326256640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (38663217694267061604815247522109693004543598781257840328630770088798587148178785314310896521269999520292263739010183378548942136020285760833762647751596326256640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1278505845045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (7732643538853412320963049504421938600908719756251568065726154017759717429635757062862179304253999904058452747802036675709788427204057152166752529550319265251328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((5831417739998072307178859514845974319772055912797829249546006343306944911293767580627438187979083297428805826925658303073724762079115160275539811966017823546373 : Int) * 1278505845045 + (1 : Int) * 38663217694267061604815247522109693004543598781257840328630770088798587148178785314310896521269999520292263739010183378548942136020285760833762647751596326256640) * (7732643538853412320963049504421938600908719756251568065726154017759717429635757062862179304253999904058452747802036675709788427204057152166752529550319265251328 : Int) = (1166283548005662649301961317118478261143498093403841113092107703651129185161949010158596230721859264800234391485171240467663227953568787161926029519333863713793 : Int) * 38663217694267061604815247522109693004543598781257840328630770088798587148178785314310896521269999520292263739010183378548942136020285760833762647751596326256640 * 1278505845045 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G037082F02LogY * q11EdgeS004G037082F02LogH0)) + ((2 : Rat) * ((q11EdgeS004G037082F02LogY * q11EdgeS004G037082F02LogP6) / ((1 : Rat) - (q11EdgeS004G037082F02LogY ^ 2))))) + ((q11EdgeS004G037082F02LogUp - q11EdgeS004G037082F02LogDown) / q11EdgeS004G037082F02LogDown)) = N3.frac (1166283548005662649301961317118478261143498093403841113092107703651129185161949010158596230721859264800234391485171240467663227953568787161926029519333863713793) (7732643538853412320963049504421938600908719756251568065726154017759717429635757062862179304253999904058452747802036675709788427204057152166752529550319265251328) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G037082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (7732643538853412320963049504421938600908719756251568065726154017759717429635757062862179304253999904058452747802036675709788427204057152166752529550319265251328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (3687211770464616928559803726397485065893516424299034149993016251449450220888021975928392078520774795560099004651087129454511846162823272784591927313956864000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((1166283548005662649301961317118478261143498093403841113092107703651129185161949010158596230721859264800234391485171240467663227953568787161926029519333863713793 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 7732643538853412320963049504421938600908719756251568065726154017759717429635757062862179304253999904058452747802036675709788427204057152166752529550319265251328) * (3687211770464616928559803726397485065893516424299034149993016251449450220888021975928392078520774795560099004651087129454511846162823272784591927313956864000000000000000000000 : Int) = (10779249103990051889344511879876846540712915475693231875415227996786726803911112844736658101424272004373069029075009094177387045845835308105064895039505170876247317956697983733 : Int) * 7732643538853412320963049504421938600908719756251568065726154017759717429635757062862179304253999904058452747802036675709788427204057152166752529550319265251328 * 125000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G037082F02LogY * q11EdgeS004G037082F02LogH0)) + ((2 : Rat) * ((q11EdgeS004G037082F02LogY * q11EdgeS004G037082F02LogP6) / ((1 : Rat) - (q11EdgeS004G037082F02LogY ^ 2))))) + ((q11EdgeS004G037082F02LogUp - q11EdgeS004G037082F02LogDown) / q11EdgeS004G037082F02LogDown)) + ((q11EdgeS004G037082F02LogK : Rat) * L2.hi)) = N3.frac (10779249103990051889344511879876846540712915475693231875415227996786726803911112844736658101424272004373069029075009094177387045845835308105064895039505170876247317956697983733) (3687211770464616928559803726397485065893516424299034149993016251449450220888021975928392078520774795560099004651087129454511846162823272784591927313956864000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (3687211770464616928559803726397485065893516424299034149993016251449450220888021975928392078520774795560099004651087129454511846162823272784591927313956864000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3214328459098 : Int) * 3687211770464616928559803726397485065893516424299034149993016251449450220888021975928392078520774795560099004651087129454511846162823272784591927313956864000000000000000000000 ≤ (10779249103987130962205202219976403692874234518289684732201658095224304884336668047741146105064009837449608474534383653545307497731093557279751318741986769039990809073125750027 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2339256501851567208957890146673524588789299296167601583499637668865880084965876130300301254127172736731986640425968436437149470214977674683504253054906652071723228527645949952 rfl
  have hInt114 : (10779249103987130962205202219976403692874234518289684732201658095224304884336668047741146105064009837449608474534383653545307497731093557279751318741986769039990809073125750027 : Int) * 1099511627776 < ((3214328459098 : Int)+1) * 3687211770464616928559803726397485065893516424299034149993016251449450220888021975928392078520774795560099004651087129454511846162823272784591927313956864000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1347955268613049719601913579723960477104217128131432566493378582583570135922145845628090824393602058828112364225118693017362375947845598101087674259050211928276771472354050047 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G037082F02LogY * q11EdgeS004G037082F02LogH0)) - ((2 : Rat) * ((q11EdgeS004G037082F02LogY * q11EdgeS004G037082F02LogP6) / ((1 : Rat) - (q11EdgeS004G037082F02LogY ^ 2))))) + ((q11EdgeS004G037082F02LogK : Rat) * L2.lo))) = N3.frac (3214328459098) 1099511627776 := root129_rdn_cert (3214328459098 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (3687211770464616928559803726397485065893516424299034149993016251449450220888021975928392078520774795560099004651087129454511846162823272784591927313956864000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3214328459100 : Int)-1) * 3687211770464616928559803726397485065893516424299034149993016251449450220888021975928392078520774795560099004651087129454511846162823272784591927313956864000000000000000000000 < (10779249103990051889344511879876846540712915475693231875415227996786726803911112844736658101424272004373069029075009094177387045845835308105064895039505170876247317956697983733 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1863638084944409554454956150641222454404020822975401512365231881616785820067123438979151651729538267062593786269915578540852095860876102415341598037411284923234376287998967807 rfl
  have hInt118 : (10779249103990051889344511879876846540712915475693231875415227996786726803911112844736658101424272004373069029075009094177387045845835308105064895039505170876247317956697983733 : Int) * 1099511627776 ≤ (3214328459100 : Int) * 3687211770464616928559803726397485065893516424299034149993016251449450220888021975928392078520774795560099004651087129454511846162823272784591927313956864000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1823573685520207374104847575756262611489495601323632637627784369832664400820898536949240426791236528497505218381171550913659750301947170369250329276545579076765623712001032192 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G037082F02LogY * q11EdgeS004G037082F02LogH0)) + ((2 : Rat) * ((q11EdgeS004G037082F02LogY * q11EdgeS004G037082F02LogP6) / ((1 : Rat) - (q11EdgeS004G037082F02LogY ^ 2))))) + ((q11EdgeS004G037082F02LogUp - q11EdgeS004G037082F02LogDown) / q11EdgeS004G037082F02LogDown)) + ((q11EdgeS004G037082F02LogK : Rat) * L2.hi))) = N3.frac (3214328459100) 1099511627776 := root129_rup_cert (3214328459100 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G037082F02LogPositive.lo = N3.frac (1607164229549) (549755813888) := rfl
  have hBridge121 : q11EdgeS004G037082F02LogPositive.hi = N3.frac (803582114775) (274877906944) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3214328459098 : Int) * 549755813888 = (1607164229549 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G037082F02LogY * q11EdgeS004G037082F02LogH0)) - ((2 : Rat) * ((q11EdgeS004G037082F02LogY * q11EdgeS004G037082F02LogP6) / ((1 : Rat) - (q11EdgeS004G037082F02LogY ^ 2))))) + ((q11EdgeS004G037082F02LogK : Rat) * L2.lo))) = q11EdgeS004G037082F02LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3214328459100 : Int) * 274877906944 = (803582114775 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G037082F02LogY * q11EdgeS004G037082F02LogH0)) + ((2 : Rat) * ((q11EdgeS004G037082F02LogY * q11EdgeS004G037082F02LogP6) / ((1 : Rat) - (q11EdgeS004G037082F02LogY ^ 2))))) + ((q11EdgeS004G037082F02LogUp - q11EdgeS004G037082F02LogDown) / q11EdgeS004G037082F02LogDown)) + ((q11EdgeS004G037082F02LogK : Rat) * L2.hi))) = q11EdgeS004G037082F02LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G037082F02LogValue : QI := ⟨((1607164229549 : Rat) / 549755813888), ((803582114775 : Rat) / 274877906944)⟩
theorem q11EdgeS004G037082F02LogValue_exact : logI q11EdgeS004G037082F02LogArgument = q11EdgeS004G037082F02LogValue := by
  refine q11LogI082_exact q11EdgeS004G037082F02LogArgument q11EdgeS004G037082F02LogK q11EdgeS004G037082F02LogPositive q11EdgeS004G037082F02LogValue q11EdgeS004G037082F02LogK_exact q11EdgeS004G037082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G037082F02LogArgument = N3.frac (898944661164117361211451372574605464715276841) (48318126169862809623498142125536946025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (48318126169862809623498142125536946025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48318126169862809623498142125536946024999999 rfl
  have hInt7 : (0 : Int) * 48318126169862809623498142125536946025000000 < (898944661164117361211451372574605464715276841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 898944661164117361211451372574605464715276840 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G037082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G037082F02LogPositive.lo = N3.frac (1607164229549) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G037082F02LogPositive.hi = N3.frac (803582114775) (274877906944) := rfl
  have hBridge11 : q11EdgeS004G037082F02LogValue.lo = N3.frac (1607164229549) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G037082F02LogValue.hi = N3.frac (803582114775) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1607164229549 : Int) * 549755813888 = (1607164229549 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G037082F02LogPositive.lo = q11EdgeS004G037082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (803582114775 : Int) * 274877906944 = (803582114775 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS004G037082F02LogPositive.hi = q11EdgeS004G037082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G037082F02AtanMagnitude : Rat := ((29116751396026350134221 : Rat) / 7152583400850000000000)
def q11EdgeS004G037082F02AtanReduced : Rat := ((7152583400850000000000 : Rat) / 29116751396026350134221)
def q11EdgeS004G037082F02AtanRatio : Rat := ((-506417792626350134221 : Rat) / 123619588984955400536884)
def q11EdgeS004G037082F02AtanDown : Rat := ((-4504239629 : Rat) / 1099511627776)
def q11EdgeS004G037082F02AtanUp : Rat := ((-1126059907 : Rat) / 274877906944)
def q11EdgeS004G037082F02AtanIndex : Nat := 1
theorem q11EdgeS004G037082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G037082F02AtanArgument = q11EdgeS004G037082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS004G037082F02AtanArgument = N3.frac (29116751396026350134221) (7152583400850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (7152583400850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7152583400849999999999 rfl
  have hInt5 : (0 : Int) * 7152583400850000000000 ≤ (29116751396026350134221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29116751396026350134221 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G037082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G037082F02AtanMagnitude = N3.frac (29116751396026350134221) (7152583400850000000000) := rfl
  have hInt8 : (7152583400850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7152583400850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (29116751396026350134221 : Int) * 7152583400850000000000 = (29116751396026350134221 : Int) * 7152583400850000000000 := rfl
  have hBridge11 : q11EdgeS004G037082F02AtanArgument = q11EdgeS004G037082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G037082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS004G037082F02AtanMagnitude = q11EdgeS004G037082F02AtanReduced := by
  have hBridge1 : q11EdgeS004G037082F02AtanMagnitude = N3.frac (29116751396026350134221) (7152583400850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (7152583400850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7152583400849999999999 rfl
  have hInt5 : (1 : Int) * 7152583400850000000000 < (29116751396026350134221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21964167995176350134220 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G037082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (7152583400850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (29116751396026350134221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (29116751396026350134221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 7152583400850000000000 * (29116751396026350134221 : Int) = (7152583400850000000000 : Int) * 1 * (29116751396026350134221 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G037082F02AtanMagnitude) = N3.frac (7152583400850000000000) (29116751396026350134221) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G037082F02AtanReduced = N3.frac (7152583400850000000000) (29116751396026350134221) := rfl
  have hInt14 : (29116751396026350134221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (29116751396026350134221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7152583400850000000000 : Int) * 29116751396026350134221 = (7152583400850000000000 : Int) * 29116751396026350134221 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G037082F02AtanMagnitude) = q11EdgeS004G037082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G037082F02AtanIndex_exact : atIdx q11EdgeS004G037082F02AtanReduced = q11EdgeS004G037082F02AtanIndex := by
  have hBridge1 : q11EdgeS004G037082F02AtanReduced = N3.frac (7152583400850000000000) (29116751396026350134221) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (29116751396026350134221 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29116751396026350134220 rfl
  have hInt12 : (1 : Int) * 29116751396026350134221 ≤ (7152583400850000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28103915810773649865779 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G037082F02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (29116751396026350134221 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29116751396026350134220 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (7152583400850000000000 : Int) * 8 < (3 : Int) * 29116751396026350134221 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30129586981279050402662 rfl
  have hBridge25 : q11EdgeS004G037082F02AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G037082F02AtanIndex]
theorem q11EdgeS004G037082F02AtanRatio_exact : (q11EdgeS004G037082F02AtanReduced - (q11EdgeS004G037082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS004G037082F02AtanReduced * ((q11EdgeS004G037082F02AtanIndex : Rat) / 4)) = q11EdgeS004G037082F02AtanRatio := by
  have hBridge1 : q11EdgeS004G037082F02AtanReduced = N3.frac (7152583400850000000000) (29116751396026350134221) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G037082F02AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G037082F02AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G037082F02AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G037082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (29116751396026350134221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (116467005584105400536884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((7152583400850000000000 : Int) * 4 - (1 : Int) * 29116751396026350134221) * (116467005584105400536884 : Int) = (-506417792626350134221 : Int) * 29116751396026350134221 * 4 := rfl
  have hBridge16 : (q11EdgeS004G037082F02AtanReduced - ((q11EdgeS004G037082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (-506417792626350134221) (116467005584105400536884) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (29116751396026350134221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (29116751396026350134221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7152583400850000000000 : Int) * (1 : Int) * (29116751396026350134221 : Int) = (1788145850212500000000 : Int) * 29116751396026350134221 * 4 := rfl
  have hBridge22 : (q11EdgeS004G037082F02AtanReduced * ((q11EdgeS004G037082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (1788145850212500000000) (29116751396026350134221) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (29116751396026350134221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (29116751396026350134221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 29116751396026350134221 + (1788145850212500000000 : Int) * 1) * (29116751396026350134221 : Int) = (30904897246238850134221 : Int) * 1 * 29116751396026350134221 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G037082F02AtanReduced * ((q11EdgeS004G037082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (30904897246238850134221) (29116751396026350134221) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (116467005584105400536884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (29116751396026350134221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (123619588984955400536884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (30904897246238850134221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-506417792626350134221 : Int) * 29116751396026350134221 * (123619588984955400536884 : Int) = (-506417792626350134221 : Int) * 116467005584105400536884 * (30904897246238850134221 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G037082F02AtanReduced - ((q11EdgeS004G037082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G037082F02AtanReduced * ((q11EdgeS004G037082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-506417792626350134221) (123619588984955400536884) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G037082F02AtanRatio = N3.frac (-506417792626350134221) (123619588984955400536884) := rfl
  have hInt35 : (123619588984955400536884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (123619588984955400536884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-506417792626350134221 : Int) * 123619588984955400536884 = (-506417792626350134221 : Int) * 123619588984955400536884 := rfl
  have hBridge38 : ((q11EdgeS004G037082F02AtanReduced - ((q11EdgeS004G037082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G037082F02AtanReduced * ((q11EdgeS004G037082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G037082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G037082F02AtanDown_exact : rdn q11EdgeS004G037082F02AtanRatio = q11EdgeS004G037082F02AtanDown := by
  have hBridge1 : q11EdgeS004G037082F02AtanRatio = N3.frac (-506417792626350134221) (123619588984955400536884) := rfl
  have hInt2 : 0 < (123619588984955400536884 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-4504239629 : Int) * 123619588984955400536884 ≤ (-506417792626350134221 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 121400953668752997253540 rfl
  have hInt4 : (-506417792626350134221 : Int) * 1099511627776 < ((-4504239629 : Int)+1) * 123619588984955400536884 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2218635316202403283343 rfl
  have hBridge5 : (rdn q11EdgeS004G037082F02AtanRatio) = N3.frac (-4504239629) 1099511627776 := root129_rdn_cert (-4504239629 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G037082F02AtanDown = N3.frac (-4504239629) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-4504239629 : Int) * 1099511627776 = (-4504239629 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G037082F02AtanRatio) = q11EdgeS004G037082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G037082F02AtanUp_exact : rup q11EdgeS004G037082F02AtanRatio = q11EdgeS004G037082F02AtanUp := by
  have hBridge1 : q11EdgeS004G037082F02AtanRatio = N3.frac (-506417792626350134221) (123619588984955400536884) := rfl
  have hInt2 : 0 < (123619588984955400536884 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-4504239628 : Int)-1) * 123619588984955400536884 < (-506417792626350134221 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 121400953668752997253539 rfl
  have hInt4 : (-506417792626350134221 : Int) * 1099511627776 ≤ (-4504239628 : Int) * 123619588984955400536884 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2218635316202403283344 rfl
  have hBridge5 : (rup q11EdgeS004G037082F02AtanRatio) = N3.frac (-4504239628) 1099511627776 := root129_rup_cert (-4504239628 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G037082F02AtanUp = N3.frac (-1126059907) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-4504239628 : Int) * 274877906944 = (-1126059907 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G037082F02AtanRatio) = q11EdgeS004G037082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G037082F02AtanH0 : Rat := ((8947445775829023416620693970857011484987643948250128951169020941883003011976966442436044811793989586772855360832034866392493 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS004G037082F02AtanH1 : Rat := ((2467040185437873357457326031929424072132556254380825270413223496145309872645989459285314027759757467 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G037082F02AtanH2 : Rat := ((1224410338738774172327847654723291649286313469996850349064811034784561139293 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G037082F02AtanH3 : Rat := ((144686773550533297665514794438601892089870415109295 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G037082F02AtanH4 : Rat := ((13298001422189201835249167 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G037082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G037082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G037082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G037082F02AtanP1 : Rat := ((20288174635454057641 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G037082F02AtanP2 : Rat := ((411610030038681384655134440411350484881 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G037082F02AtanP3 : Rat := ((8350816171129258416258279584735603816008688064224273025721 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G037082F02AtanP4 : Rat := ((169422816828444191798179102862336840996320180001629649889694024691833809584161 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G037082F02AtanP5 : Rat := ((3437279695046020323093590785306750945868740218017878152168256194648496766304164909500062334624201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G037082F02AtanP6 : Rat := ((69736130723993927786471688675872088888432154126450364382375709030048212277837414477680432595524173778354052327569841 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G037082F02AtanH6_exact : hsum (-q11EdgeS004G037082F02AtanDown ^ 2) 6 0 = q11EdgeS004G037082F02AtanH6 := by
  have hBridge1 : q11EdgeS004G037082F02AtanDown = N3.frac (-4504239629) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-4504239629 : Int) * (-4504239629 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (20288174635454057641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G037082F02AtanDown * q11EdgeS004G037082F02AtanDown) = N3.frac (20288174635454057641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082F02AtanDown ^ 2) = (q11EdgeS004G037082F02AtanDown * q11EdgeS004G037082F02AtanDown) := pow_two q11EdgeS004G037082F02AtanDown
  have hBridge8 : (q11EdgeS004G037082F02AtanDown ^ 2) = N3.frac (20288174635454057641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G037082F02AtanDown ^ 2)) = N3.frac (-20288174635454057641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (20288174635454057641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G037082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G037082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G037082F02AtanH5_exact : hsum (-q11EdgeS004G037082F02AtanDown ^ 2) 5 1 = q11EdgeS004G037082F02AtanH5 := by
  have hBridge1 : q11EdgeS004G037082F02AtanDown = N3.frac (-4504239629) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-4504239629 : Int) * (-4504239629 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (20288174635454057641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G037082F02AtanDown * q11EdgeS004G037082F02AtanDown) = N3.frac (20288174635454057641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082F02AtanDown ^ 2) = (q11EdgeS004G037082F02AtanDown * q11EdgeS004G037082F02AtanDown) := pow_two q11EdgeS004G037082F02AtanDown
  have hBridge8 : (q11EdgeS004G037082F02AtanDown ^ 2) = N3.frac (20288174635454057641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G037082F02AtanDown ^ 2)) = N3.frac (-20288174635454057641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (20288174635454057641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G037082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G037082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-20288174635454057641 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G037082F02AtanDown ^ 2)) * q11EdgeS004G037082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G037082F02AtanDown ^ 2)) * q11EdgeS004G037082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G037082F02AtanDown ^ 2)) * q11EdgeS004G037082F02AtanH6)) = q11EdgeS004G037082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G037082F02AtanDown ^ 2) 5 0 q11EdgeS004G037082F02AtanH6 q11EdgeS004G037082F02AtanH5 q11EdgeS004G037082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d8f0477c00a6117b : q11EdgeS004G037082F02AtanH4 = N3.frac (13298001422189201835249167) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G037082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082F02AtanH4_exact : hsum (-q11EdgeS004G037082F02AtanDown ^ 2) 4 2 = q11EdgeS004G037082F02AtanH4 := by
  have hBridge1 : q11EdgeS004G037082F02AtanDown = N3.frac (-4504239629) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-4504239629 : Int) * (-4504239629 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (20288174635454057641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G037082F02AtanDown * q11EdgeS004G037082F02AtanDown) = N3.frac (20288174635454057641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082F02AtanDown ^ 2) = (q11EdgeS004G037082F02AtanDown * q11EdgeS004G037082F02AtanDown) := pow_two q11EdgeS004G037082F02AtanDown
  have hBridge8 : (q11EdgeS004G037082F02AtanDown ^ 2) = N3.frac (20288174635454057641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G037082F02AtanDown ^ 2)) = N3.frac (-20288174635454057641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (20288174635454057641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G037082F02AtanH4 = N3.frac (13298001422189201835249167) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d8f0477c00a6117b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G037082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-20288174635454057641 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-20288174635454057641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G037082F02AtanDown ^ 2)) * q11EdgeS004G037082F02AtanH5) = N3.frac (-20288174635454057641) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-20288174635454057641 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13298001422189201835249167 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G037082F02AtanDown ^ 2)) * q11EdgeS004G037082F02AtanH5)) = N3.frac (13298001422189201835249167) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13298001422189201835249167 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13298001422189201835249167 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G037082F02AtanDown ^ 2)) * q11EdgeS004G037082F02AtanH5)) = q11EdgeS004G037082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G037082F02AtanDown ^ 2) 4 1 q11EdgeS004G037082F02AtanH5 q11EdgeS004G037082F02AtanH4 q11EdgeS004G037082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_6e19bcd04a665925 : q11EdgeS004G037082F02AtanH3 = N3.frac (144686773550533297665514794438601892089870415109295) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G037082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082F02AtanH3_exact : hsum (-q11EdgeS004G037082F02AtanDown ^ 2) 3 3 = q11EdgeS004G037082F02AtanH3 := by
  have hBridge1 : q11EdgeS004G037082F02AtanDown = N3.frac (-4504239629) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-4504239629 : Int) * (-4504239629 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (20288174635454057641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G037082F02AtanDown * q11EdgeS004G037082F02AtanDown) = N3.frac (20288174635454057641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082F02AtanDown ^ 2) = (q11EdgeS004G037082F02AtanDown * q11EdgeS004G037082F02AtanDown) := pow_two q11EdgeS004G037082F02AtanDown
  have hBridge8 : (q11EdgeS004G037082F02AtanDown ^ 2) = N3.frac (20288174635454057641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G037082F02AtanDown ^ 2)) = N3.frac (-20288174635454057641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (20288174635454057641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G037082F02AtanH3 = N3.frac (144686773550533297665514794438601892089870415109295) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6e19bcd04a665925
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G037082F02AtanH4 = N3.frac (13298001422189201835249167) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d8f0477c00a6117b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-20288174635454057641 : Int) * (13298001422189201835249167 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-269792175155890950000571472875265152415235047 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G037082F02AtanDown ^ 2)) * q11EdgeS004G037082F02AtanH4) = N3.frac (-269792175155890950000571472875265152415235047) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-269792175155890950000571472875265152415235047 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144686773550533297665514794438601892089870415109295 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G037082F02AtanDown ^ 2)) * q11EdgeS004G037082F02AtanH4)) = N3.frac (144686773550533297665514794438601892089870415109295) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144686773550533297665514794438601892089870415109295 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144686773550533297665514794438601892089870415109295 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G037082F02AtanDown ^ 2)) * q11EdgeS004G037082F02AtanH4)) = q11EdgeS004G037082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G037082F02AtanDown ^ 2) 3 2 q11EdgeS004G037082F02AtanH4 q11EdgeS004G037082F02AtanH3 q11EdgeS004G037082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_273ee8774cc18993 : q11EdgeS004G037082F02AtanH2 = N3.frac (1224410338738774172327847654723291649286313469996850349064811034784561139293) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G037082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082F02AtanH2_exact : hsum (-q11EdgeS004G037082F02AtanDown ^ 2) 2 4 = q11EdgeS004G037082F02AtanH2 := by
  have hBridge1 : q11EdgeS004G037082F02AtanDown = N3.frac (-4504239629) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-4504239629 : Int) * (-4504239629 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (20288174635454057641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G037082F02AtanDown * q11EdgeS004G037082F02AtanDown) = N3.frac (20288174635454057641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082F02AtanDown ^ 2) = (q11EdgeS004G037082F02AtanDown * q11EdgeS004G037082F02AtanDown) := pow_two q11EdgeS004G037082F02AtanDown
  have hBridge8 : (q11EdgeS004G037082F02AtanDown ^ 2) = N3.frac (20288174635454057641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G037082F02AtanDown ^ 2)) = N3.frac (-20288174635454057641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (20288174635454057641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G037082F02AtanH2 = N3.frac (1224410338738774172327847654723291649286313469996850349064811034784561139293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_273ee8774cc18993
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G037082F02AtanH3 = N3.frac (144686773550533297665514794438601892089870415109295) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6e19bcd04a665925
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-20288174635454057641 : Int) * (144686773550533297665514794438601892089870415109295 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-2935430529233614675502658310176436426574107590717782692412542244873095 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G037082F02AtanDown ^ 2)) * q11EdgeS004G037082F02AtanH3) = N3.frac (-2935430529233614675502658310176436426574107590717782692412542244873095) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-2935430529233614675502658310176436426574107590717782692412542244873095 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224410338738774172327847654723291649286313469996850349064811034784561139293 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G037082F02AtanDown ^ 2)) * q11EdgeS004G037082F02AtanH3)) = N3.frac (1224410338738774172327847654723291649286313469996850349064811034784561139293) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224410338738774172327847654723291649286313469996850349064811034784561139293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224410338738774172327847654723291649286313469996850349064811034784561139293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G037082F02AtanDown ^ 2)) * q11EdgeS004G037082F02AtanH3)) = q11EdgeS004G037082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G037082F02AtanDown ^ 2) 2 3 q11EdgeS004G037082F02AtanH3 q11EdgeS004G037082F02AtanH2 q11EdgeS004G037082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_0a624c0e2896df86 : q11EdgeS004G037082F02AtanH1 = N3.frac (2467040185437873357457326031929424072132556254380825270413223496145309872645989459285314027759757467) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G037082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082F02AtanH1_exact : hsum (-q11EdgeS004G037082F02AtanDown ^ 2) 1 5 = q11EdgeS004G037082F02AtanH1 := by
  have hBridge1 : q11EdgeS004G037082F02AtanDown = N3.frac (-4504239629) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-4504239629 : Int) * (-4504239629 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (20288174635454057641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G037082F02AtanDown * q11EdgeS004G037082F02AtanDown) = N3.frac (20288174635454057641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082F02AtanDown ^ 2) = (q11EdgeS004G037082F02AtanDown * q11EdgeS004G037082F02AtanDown) := pow_two q11EdgeS004G037082F02AtanDown
  have hBridge8 : (q11EdgeS004G037082F02AtanDown ^ 2) = N3.frac (20288174635454057641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G037082F02AtanDown ^ 2)) = N3.frac (-20288174635454057641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (20288174635454057641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G037082F02AtanH1 = N3.frac (2467040185437873357457326031929424072132556254380825270413223496145309872645989459285314027759757467) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0a624c0e2896df86
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G037082F02AtanH2 = N3.frac (1224410338738774172327847654723291649286313469996850349064811034784561139293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_273ee8774cc18993
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-20288174635454057641 : Int) * (1224410338738774172327847654723291649286313469996850349064811034784561139293 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-24841050777787708924038696408620233567468941108678875609560889353910630650375991207182651987813 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G037082F02AtanDown ^ 2)) * q11EdgeS004G037082F02AtanH2) = N3.frac (-24841050777787708924038696408620233567468941108678875609560889353910630650375991207182651987813) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-24841050777787708924038696408620233567468941108678875609560889353910630650375991207182651987813 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2467040185437873357457326031929424072132556254380825270413223496145309872645989459285314027759757467 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G037082F02AtanDown ^ 2)) * q11EdgeS004G037082F02AtanH2)) = N3.frac (2467040185437873357457326031929424072132556254380825270413223496145309872645989459285314027759757467) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2467040185437873357457326031929424072132556254380825270413223496145309872645989459285314027759757467 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2467040185437873357457326031929424072132556254380825270413223496145309872645989459285314027759757467 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G037082F02AtanDown ^ 2)) * q11EdgeS004G037082F02AtanH2)) = q11EdgeS004G037082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G037082F02AtanDown ^ 2) 1 4 q11EdgeS004G037082F02AtanH2 q11EdgeS004G037082F02AtanH1 q11EdgeS004G037082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_006e4903b4846951 : q11EdgeS004G037082F02AtanH0 = N3.frac (8947445775829023416620693970857011484987643948250128951169020941883003011976966442436044811793989586772855360832034866392493) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G037082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082F02AtanH0_exact : hsum (-q11EdgeS004G037082F02AtanDown ^ 2) 0 6 = q11EdgeS004G037082F02AtanH0 := by
  have hBridge1 : q11EdgeS004G037082F02AtanDown = N3.frac (-4504239629) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-4504239629 : Int) * (-4504239629 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (20288174635454057641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G037082F02AtanDown * q11EdgeS004G037082F02AtanDown) = N3.frac (20288174635454057641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082F02AtanDown ^ 2) = (q11EdgeS004G037082F02AtanDown * q11EdgeS004G037082F02AtanDown) := pow_two q11EdgeS004G037082F02AtanDown
  have hBridge8 : (q11EdgeS004G037082F02AtanDown ^ 2) = N3.frac (20288174635454057641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G037082F02AtanDown ^ 2)) = N3.frac (-20288174635454057641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (20288174635454057641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G037082F02AtanH0 = N3.frac (8947445775829023416620693970857011484987643948250128951169020941883003011976966442436044811793989586772855360832034866392493) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_006e4903b4846951
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G037082F02AtanH1 = N3.frac (2467040185437873357457326031929424072132556254380825270413223496145309872645989459285314027759757467) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0a624c0e2896df86
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-20288174635454057641 : Int) * (2467040185437873357457326031929424072132556254380825270413223496145309872645989459285314027759757467 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-50051742114846537065960133424659564786623903130520789213728530340998311388296955676337321687999152549130053535198155347 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G037082F02AtanDown ^ 2)) * q11EdgeS004G037082F02AtanH1) = N3.frac (-50051742114846537065960133424659564786623903130520789213728530340998311388296955676337321687999152549130053535198155347) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-50051742114846537065960133424659564786623903130520789213728530340998311388296955676337321687999152549130053535198155347 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8947445775829023416620693970857011484987643948250128951169020941883003011976966442436044811793989586772855360832034866392493 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G037082F02AtanDown ^ 2)) * q11EdgeS004G037082F02AtanH1)) = N3.frac (8947445775829023416620693970857011484987643948250128951169020941883003011976966442436044811793989586772855360832034866392493) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8947445775829023416620693970857011484987643948250128951169020941883003011976966442436044811793989586772855360832034866392493 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8947445775829023416620693970857011484987643948250128951169020941883003011976966442436044811793989586772855360832034866392493 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G037082F02AtanDown ^ 2)) * q11EdgeS004G037082F02AtanH1)) = q11EdgeS004G037082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G037082F02AtanDown ^ 2) 0 5 q11EdgeS004G037082F02AtanH1 q11EdgeS004G037082F02AtanH0 q11EdgeS004G037082F02AtanH1_exact hBridge33
theorem q11EdgeS004G037082F02AtanP0_exact : (q11EdgeS004G037082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G037082F02AtanP0 := by
  have hBridge1 : q11EdgeS004G037082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G037082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_6a1a0f9bd39ce554 : q11EdgeS004G037082F02AtanP1 = N3.frac (20288174635454057641) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G037082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082F02AtanP1_exact : (q11EdgeS004G037082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G037082F02AtanP1 := by
  have hBridge1 : q11EdgeS004G037082F02AtanP1 = N3.frac (20288174635454057641) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6a1a0f9bd39ce554
  have hBridge2 : q11EdgeS004G037082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G037082F02AtanDown = N3.frac (-4504239629) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-4504239629 : Int) * (-4504239629 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (20288174635454057641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G037082F02AtanDown * q11EdgeS004G037082F02AtanDown) = N3.frac (20288174635454057641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082F02AtanDown ^ 2) = (q11EdgeS004G037082F02AtanDown * q11EdgeS004G037082F02AtanDown) := pow_two q11EdgeS004G037082F02AtanDown
  have hBridge10 : (q11EdgeS004G037082F02AtanDown ^ 2) = N3.frac (20288174635454057641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (20288174635454057641 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (20288174635454057641 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G037082F02AtanP0 * (q11EdgeS004G037082F02AtanDown ^ 2)) = N3.frac (20288174635454057641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20288174635454057641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (20288174635454057641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G037082F02AtanP0 * (q11EdgeS004G037082F02AtanDown ^ 2)) = q11EdgeS004G037082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082F02AtanDown ^ 2) 0 q11EdgeS004G037082F02AtanP0 q11EdgeS004G037082F02AtanP1 q11EdgeS004G037082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_3903d636e76484ac : q11EdgeS004G037082F02AtanP2 = N3.frac (411610030038681384655134440411350484881) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G037082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082F02AtanP2_exact : (q11EdgeS004G037082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G037082F02AtanP2 := by
  have hBridge1 : q11EdgeS004G037082F02AtanP2 = N3.frac (411610030038681384655134440411350484881) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3903d636e76484ac
  have hBridge2 : q11EdgeS004G037082F02AtanP1 = N3.frac (20288174635454057641) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6a1a0f9bd39ce554
  have hBridge3 : q11EdgeS004G037082F02AtanDown = N3.frac (-4504239629) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-4504239629 : Int) * (-4504239629 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (20288174635454057641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G037082F02AtanDown * q11EdgeS004G037082F02AtanDown) = N3.frac (20288174635454057641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082F02AtanDown ^ 2) = (q11EdgeS004G037082F02AtanDown * q11EdgeS004G037082F02AtanDown) := pow_two q11EdgeS004G037082F02AtanDown
  have hBridge10 : (q11EdgeS004G037082F02AtanDown ^ 2) = N3.frac (20288174635454057641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (20288174635454057641 : Int) * (20288174635454057641 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (411610030038681384655134440411350484881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G037082F02AtanP1 * (q11EdgeS004G037082F02AtanDown ^ 2)) = N3.frac (411610030038681384655134440411350484881) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (411610030038681384655134440411350484881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (411610030038681384655134440411350484881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G037082F02AtanP1 * (q11EdgeS004G037082F02AtanDown ^ 2)) = q11EdgeS004G037082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082F02AtanDown ^ 2) 1 q11EdgeS004G037082F02AtanP1 q11EdgeS004G037082F02AtanP2 q11EdgeS004G037082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_51b17ab114339bfa : q11EdgeS004G037082F02AtanP3 = N3.frac (8350816171129258416258279584735603816008688064224273025721) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G037082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082F02AtanP3_exact : (q11EdgeS004G037082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G037082F02AtanP3 := by
  have hBridge1 : q11EdgeS004G037082F02AtanP3 = N3.frac (8350816171129258416258279584735603816008688064224273025721) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_51b17ab114339bfa
  have hBridge2 : q11EdgeS004G037082F02AtanP2 = N3.frac (411610030038681384655134440411350484881) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3903d636e76484ac
  have hBridge3 : q11EdgeS004G037082F02AtanDown = N3.frac (-4504239629) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-4504239629 : Int) * (-4504239629 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (20288174635454057641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G037082F02AtanDown * q11EdgeS004G037082F02AtanDown) = N3.frac (20288174635454057641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082F02AtanDown ^ 2) = (q11EdgeS004G037082F02AtanDown * q11EdgeS004G037082F02AtanDown) := pow_two q11EdgeS004G037082F02AtanDown
  have hBridge10 : (q11EdgeS004G037082F02AtanDown ^ 2) = N3.frac (20288174635454057641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (411610030038681384655134440411350484881 : Int) * (20288174635454057641 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (8350816171129258416258279584735603816008688064224273025721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G037082F02AtanP2 * (q11EdgeS004G037082F02AtanDown ^ 2)) = N3.frac (8350816171129258416258279584735603816008688064224273025721) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8350816171129258416258279584735603816008688064224273025721 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (8350816171129258416258279584735603816008688064224273025721 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G037082F02AtanP2 * (q11EdgeS004G037082F02AtanDown ^ 2)) = q11EdgeS004G037082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082F02AtanDown ^ 2) 2 q11EdgeS004G037082F02AtanP2 q11EdgeS004G037082F02AtanP3 q11EdgeS004G037082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_513141c8ff9008d0 : q11EdgeS004G037082F02AtanP4 = N3.frac (169422816828444191798179102862336840996320180001629649889694024691833809584161) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G037082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082F02AtanP4_exact : (q11EdgeS004G037082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G037082F02AtanP4 := by
  have hBridge1 : q11EdgeS004G037082F02AtanP4 = N3.frac (169422816828444191798179102862336840996320180001629649889694024691833809584161) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_513141c8ff9008d0
  have hBridge2 : q11EdgeS004G037082F02AtanP3 = N3.frac (8350816171129258416258279584735603816008688064224273025721) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_51b17ab114339bfa
  have hBridge3 : q11EdgeS004G037082F02AtanDown = N3.frac (-4504239629) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-4504239629 : Int) * (-4504239629 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (20288174635454057641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G037082F02AtanDown * q11EdgeS004G037082F02AtanDown) = N3.frac (20288174635454057641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082F02AtanDown ^ 2) = (q11EdgeS004G037082F02AtanDown * q11EdgeS004G037082F02AtanDown) := pow_two q11EdgeS004G037082F02AtanDown
  have hBridge10 : (q11EdgeS004G037082F02AtanDown ^ 2) = N3.frac (20288174635454057641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8350816171129258416258279584735603816008688064224273025721 : Int) * (20288174635454057641 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (169422816828444191798179102862336840996320180001629649889694024691833809584161 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G037082F02AtanP3 * (q11EdgeS004G037082F02AtanDown ^ 2)) = N3.frac (169422816828444191798179102862336840996320180001629649889694024691833809584161) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (169422816828444191798179102862336840996320180001629649889694024691833809584161 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (169422816828444191798179102862336840996320180001629649889694024691833809584161 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G037082F02AtanP3 * (q11EdgeS004G037082F02AtanDown ^ 2)) = q11EdgeS004G037082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082F02AtanDown ^ 2) 3 q11EdgeS004G037082F02AtanP3 q11EdgeS004G037082F02AtanP4 q11EdgeS004G037082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_4ab0fee30d500ebb : q11EdgeS004G037082F02AtanP5 = N3.frac (3437279695046020323093590785306750945868740218017878152168256194648496766304164909500062334624201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G037082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082F02AtanP5_exact : (q11EdgeS004G037082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G037082F02AtanP5 := by
  have hBridge1 : q11EdgeS004G037082F02AtanP5 = N3.frac (3437279695046020323093590785306750945868740218017878152168256194648496766304164909500062334624201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4ab0fee30d500ebb
  have hBridge2 : q11EdgeS004G037082F02AtanP4 = N3.frac (169422816828444191798179102862336840996320180001629649889694024691833809584161) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_513141c8ff9008d0
  have hBridge3 : q11EdgeS004G037082F02AtanDown = N3.frac (-4504239629) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-4504239629 : Int) * (-4504239629 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (20288174635454057641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G037082F02AtanDown * q11EdgeS004G037082F02AtanDown) = N3.frac (20288174635454057641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082F02AtanDown ^ 2) = (q11EdgeS004G037082F02AtanDown * q11EdgeS004G037082F02AtanDown) := pow_two q11EdgeS004G037082F02AtanDown
  have hBridge10 : (q11EdgeS004G037082F02AtanDown ^ 2) = N3.frac (20288174635454057641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (169422816828444191798179102862336840996320180001629649889694024691833809584161 : Int) * (20288174635454057641 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (3437279695046020323093590785306750945868740218017878152168256194648496766304164909500062334624201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G037082F02AtanP4 * (q11EdgeS004G037082F02AtanDown ^ 2)) = N3.frac (3437279695046020323093590785306750945868740218017878152168256194648496766304164909500062334624201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3437279695046020323093590785306750945868740218017878152168256194648496766304164909500062334624201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (3437279695046020323093590785306750945868740218017878152168256194648496766304164909500062334624201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G037082F02AtanP4 * (q11EdgeS004G037082F02AtanDown ^ 2)) = q11EdgeS004G037082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082F02AtanDown ^ 2) 4 q11EdgeS004G037082F02AtanP4 q11EdgeS004G037082F02AtanP5 q11EdgeS004G037082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_7b7e1bafb28df7ce : q11EdgeS004G037082F02AtanP6 = N3.frac (69736130723993927786471688675872088888432154126450364382375709030048212277837414477680432595524173778354052327569841) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G037082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082F02AtanP6_exact : (q11EdgeS004G037082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G037082F02AtanP6 := by
  have hBridge1 : q11EdgeS004G037082F02AtanP6 = N3.frac (69736130723993927786471688675872088888432154126450364382375709030048212277837414477680432595524173778354052327569841) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_7b7e1bafb28df7ce
  have hBridge2 : q11EdgeS004G037082F02AtanP5 = N3.frac (3437279695046020323093590785306750945868740218017878152168256194648496766304164909500062334624201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4ab0fee30d500ebb
  have hBridge3 : q11EdgeS004G037082F02AtanDown = N3.frac (-4504239629) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-4504239629 : Int) * (-4504239629 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (20288174635454057641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G037082F02AtanDown * q11EdgeS004G037082F02AtanDown) = N3.frac (20288174635454057641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082F02AtanDown ^ 2) = (q11EdgeS004G037082F02AtanDown * q11EdgeS004G037082F02AtanDown) := pow_two q11EdgeS004G037082F02AtanDown
  have hBridge10 : (q11EdgeS004G037082F02AtanDown ^ 2) = N3.frac (20288174635454057641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3437279695046020323093590785306750945868740218017878152168256194648496766304164909500062334624201 : Int) * (20288174635454057641 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (69736130723993927786471688675872088888432154126450364382375709030048212277837414477680432595524173778354052327569841 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G037082F02AtanP5 * (q11EdgeS004G037082F02AtanDown ^ 2)) = N3.frac (69736130723993927786471688675872088888432154126450364382375709030048212277837414477680432595524173778354052327569841) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (69736130723993927786471688675872088888432154126450364382375709030048212277837414477680432595524173778354052327569841 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (69736130723993927786471688675872088888432154126450364382375709030048212277837414477680432595524173778354052327569841 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G037082F02AtanP5 * (q11EdgeS004G037082F02AtanDown ^ 2)) = q11EdgeS004G037082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082F02AtanDown ^ 2) 5 q11EdgeS004G037082F02AtanP5 q11EdgeS004G037082F02AtanP6 q11EdgeS004G037082F02AtanP5_exact hBridge19
def q11EdgeS004G037082F02AtanSeries : QI := ⟨((-633378865501449334645064884145422100199435073704239093767768636615480291027618244024636239825791559177203807945227354282632260251582380965533293986128542974821 : Rat) / (45045 * 2 ^ 520)), ((-633378865360830171196081014080661282855391541740703543521997544884608999170014612343616471097456164739718305394217733044640759374146508155795755388521519103131 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS004G037082F02AtanShifted : QI := ⟨((3551803730754173889644100234675415878990044486860394474141647980312643647827550226640091451592837613916447101690583368554747693026633412492236900244652695129857896967329065899 : Rat) / (4295825958251953125 * 2 ^ 520)), ((3551803730767584378131173053494971555636792386245670973672218278014081262652205496091235914314136099796855026491895323212010858808042211478673715367929811914166082268573160533 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G037082F02AtanPositive : QI := ⟨((19609569247692912551841795574370426901292640427686255584215564048658535891532496156517370033385751251689821799505957771198218356651689883928430056610685132229318837463572851627 : Rat) / (4295825958251953125 * 2 ^ 520)), ((19609569247706323040402593333156323433206760392018331685651933666841978433078288855806459669536574020232588174961679902234912367776361654614171967394516952778670614527448667221 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G037082F02AtanValue : QI := ⟨((1462256151945 : Rat) / 1099511627776), ((1462256151947 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_7e537c18418c81cc : q11EdgeS004G037082F02AtanSeries.lo = N3.frac (-633378865501449334645064884145422100199435073704239093767768636615480291027618244024636239825791559177203807945227354282632260251582380965533293986128542974821) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G037082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_84a1dac85e371150 : q11EdgeS004G037082F02AtanSeries.hi = N3.frac (-633378865360830171196081014080661282855391541740703543521997544884608999170014612343616471097456164739718305394217733044640759374146508155795755388521519103131) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G037082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082F02AtanSeries_exact : atser q11EdgeS004G037082F02AtanRatio = q11EdgeS004G037082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G037082F02AtanRatio q11EdgeS004G037082F02AtanDown q11EdgeS004G037082F02AtanUp q11EdgeS004G037082F02AtanH0 q11EdgeS004G037082F02AtanP6 q11EdgeS004G037082F02AtanSeries
    q11EdgeS004G037082F02AtanDown_exact q11EdgeS004G037082F02AtanUp_exact q11EdgeS004G037082F02AtanH0_exact q11EdgeS004G037082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G037082F02AtanDown = N3.frac (-4504239629) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G037082F02AtanUp = N3.frac (-1126059907) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G037082F02AtanH0 = N3.frac (8947445775829023416620693970857011484987643948250128951169020941883003011976966442436044811793989586772855360832034866392493) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_006e4903b4846951
  have hBridge7 : q11EdgeS004G037082F02AtanP6 = N3.frac (69736130723993927786471688675872088888432154126450364382375709030048212277837414477680432595524173778354052327569841) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_7b7e1bafb28df7ce
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-4504239629 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4504239628 rfl
  have hBridge11 : q11EdgeS004G037082F02AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-4504239629 : Int) * (8947445775829023416620693970857011484987643948250128951169020941883003011976966442436044811793989586772855360832034866392493 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-40301439841817737601511907045015522223189484447050256026215710003560328048073013885223580339302334480755629337744745857914787238705097 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G037082F02AtanDown * q11EdgeS004G037082F02AtanH0) = N3.frac (-40301439841817737601511907045015522223189484447050256026215710003560328048073013885223580339302334480755629337744745857914787238705097) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G037082F02AtanDown) = N3.frac (4504239629) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-4504239629) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (4504239629 : Int) * (69736130723993927786471688675872088888432154126450364382375709030048212277837414477680432595524173778354052327569841 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (314108243580137910691190030220413598906286668294193608352586777780116309522439640709266540494623311559944984886579767097428989 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G037082F02AtanDown) * q11EdgeS004G037082F02AtanP6) = N3.frac (314108243580137910691190030220413598906286668294193608352586777780116309522439640709266540494623311559944984886579767097428989) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (314108243580137910691190030220413598906286668294193608352586777780116309522439640709266540494623311559944984886579767097428989 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (314108243580137910691190030220413598906286668294193608352586777780116309522439640709266540494623311559944984886579767097428989 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G037082F02AtanDown) * q11EdgeS004G037082F02AtanP6) / (13 : Rat)) = N3.frac (314108243580137910691190030220413598906286668294193608352586777780116309522439640709266540494623311559944984886579767097428989) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-40301439841817737601511907045015522223189484447050256026215710003560328048073013885223580339302334480755629337744745857914787238705097 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (314108243580137910691190030220413598906286668294193608352586777780116309522439640709266540494623311559944984886579767097428989 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-633378865501449334645064884145422100199435073704239093767768636615480291027618244024636239825791559177203807945227354282632260251582380965533293986128542974821 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G037082F02AtanDown * q11EdgeS004G037082F02AtanH0) - (((-q11EdgeS004G037082F02AtanDown) * q11EdgeS004G037082F02AtanP6) / (13 : Rat))) = N3.frac (-633378865501449334645064884145422100199435073704239093767768636615480291027618244024636239825791559177203807945227354282632260251582380965533293986128542974821) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-40301439841817737601511907045015522223189484447050256026215710003560328048073013885223580339302334480755629337744745857914787238705097 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (314108243580137910691190030220413598906286668294193608352586777780116309522439640709266540494623311559944984886579767097428989 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-633378865501449334645064884143245330071424717983149146858341170375059724416339482318752813455775353152213301235112137157004520702471962220269296200143360081051 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G037082F02AtanDown * q11EdgeS004G037082F02AtanH0) + (((-q11EdgeS004G037082F02AtanDown) * q11EdgeS004G037082F02AtanP6) / (13 : Rat))) = N3.frac (-633378865501449334645064884143245330071424717983149146858341170375059724416339482318752813455775353152213301235112137157004520702471962220269296200143360081051) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-1126059907 : Int) * 1099511627776 - (-4504239629 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G037082F02AtanUp - q11EdgeS004G037082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-633378865501449334645064884143245330071424717983149146858341170375059724416339482318752813455775353152213301235112137157004520702471962220269296200143360081051 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-633378865360830171196081014080661282855391541740703543521997544884608999170014612343616471097456164739718305394217733044640759374146508155795755388521519103131 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G037082F02AtanDown * q11EdgeS004G037082F02AtanH0) + (((-q11EdgeS004G037082F02AtanDown) * q11EdgeS004G037082F02AtanP6) / (13 : Rat))) + (q11EdgeS004G037082F02AtanUp - q11EdgeS004G037082F02AtanDown)) = N3.frac (-633378865360830171196081014080661282855391541740703543521997544884608999170014612343616471097456164739718305394217733044640759374146508155795755388521519103131) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G037082F02AtanSeries.lo = N3.frac (-633378865501449334645064884145422100199435073704239093767768636615480291027618244024636239825791559177203807945227354282632260251582380965533293986128542974821) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7e537c18418c81cc
  have hBridge53 : q11EdgeS004G037082F02AtanSeries.hi = N3.frac (-633378865360830171196081014080661282855391541740703543521997544884608999170014612343616471097456164739718305394217733044640759374146508155795755388521519103131) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_84a1dac85e371150
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-633378865501449334645064884145422100199435073704239093767768636615480291027618244024636239825791559177203807945227354282632260251582380965533293986128542974821 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-633378865501449334645064884145422100199435073704239093767768636615480291027618244024636239825791559177203807945227354282632260251582380965533293986128542974821 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G037082F02AtanDown * q11EdgeS004G037082F02AtanH0) - (((-q11EdgeS004G037082F02AtanDown) * q11EdgeS004G037082F02AtanP6) / (13 : Rat))) = q11EdgeS004G037082F02AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-633378865360830171196081014080661282855391541740703543521997544884608999170014612343616471097456164739718305394217733044640759374146508155795755388521519103131 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-633378865360830171196081014080661282855391541740703543521997544884608999170014612343616471097456164739718305394217733044640759374146508155795755388521519103131 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G037082F02AtanDown * q11EdgeS004G037082F02AtanH0) + (((-q11EdgeS004G037082F02AtanDown) * q11EdgeS004G037082F02AtanP6) / (13 : Rat))) + (q11EdgeS004G037082F02AtanUp - q11EdgeS004G037082F02AtanDown)) = q11EdgeS004G037082F02AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_2c3859c54cae669a : q11EdgeS004G037082F02AtanShifted.lo = N3.frac (3551803730754173889644100234675415878990044486860394474141647980312643647827550226640091451592837613916447101690583368554747693026633412492236900244652695129857896967329065899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G037082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d521ff332bcc89a1 : q11EdgeS004G037082F02AtanShifted.hi = N3.frac (3551803730767584378131173053494971555636792386245670973672218278014081262652205496091235914314136099796855026491895323212010858808042211478673715367929811914166082268573160533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G037082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082F02AtanShifted_exact : atanS q11EdgeS004G037082F02AtanReduced = q11EdgeS004G037082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G037082F02AtanReduced q11EdgeS004G037082F02AtanRatio q11EdgeS004G037082F02AtanIndex q11EdgeS004G037082F02AtanSeries q11EdgeS004G037082F02AtanShifted
    q11EdgeS004G037082F02AtanIndex_exact q11EdgeS004G037082F02AtanRatio_exact q11EdgeS004G037082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G037082F02AtanSeries.lo = N3.frac (-633378865501449334645064884145422100199435073704239093767768636615480291027618244024636239825791559177203807945227354282632260251582380965533293986128542974821) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7e537c18418c81cc
  have hBridge9 : q11EdgeS004G037082F02AtanSeries.hi = N3.frac (-633378865360830171196081014080661282855391541740703543521997544884608999170014612343616471097456164739718305394217733044640759374146508155795755388521519103131) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_84a1dac85e371150
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-633378865501449334645064884145422100199435073704239093767768636615480291027618244024636239825791559177203807945227354282632260251582380965533293986128542974821 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (3551803730754173889644100234675415878990044486860394474141647980312643647827550226640091451592837613916447101690583368554747693026633412492236900244652695129857896967329065899 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G037082F02AtanSeries.lo) = N3.frac (3551803730754173889644100234675415878990044486860394474141647980312643647827550226640091451592837613916447101690583368554747693026633412492236900244652695129857896967329065899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-633378865360830171196081014080661282855391541740703543521997544884608999170014612343616471097456164739718305394217733044640759374146508155795755388521519103131 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (3551803730767584378131173053494971555636792386245670973672218278014081262652205496091235914314136099796855026491895323212010858808042211478673715367929811914166082268573160533 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G037082F02AtanSeries.hi) = N3.frac (3551803730767584378131173053494971555636792386245670973672218278014081262652205496091235914314136099796855026491895323212010858808042211478673715367929811914166082268573160533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G037082F02AtanShifted.lo = N3.frac (3551803730754173889644100234675415878990044486860394474141647980312643647827550226640091451592837613916447101690583368554747693026633412492236900244652695129857896967329065899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2c3859c54cae669a
  have hBridge21 : q11EdgeS004G037082F02AtanShifted.hi = N3.frac (3551803730767584378131173053494971555636792386245670973672218278014081262652205496091235914314136099796855026491895323212010858808042211478673715367929811914166082268573160533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d521ff332bcc89a1
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (3551803730754173889644100234675415878990044486860394474141647980312643647827550226640091451592837613916447101690583368554747693026633412492236900244652695129857896967329065899 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (3551803730754173889644100234675415878990044486860394474141647980312643647827550226640091451592837613916447101690583368554747693026633412492236900244652695129857896967329065899 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G037082F02AtanSeries.lo) = q11EdgeS004G037082F02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (3551803730767584378131173053494971555636792386245670973672218278014081262652205496091235914314136099796855026491895323212010858808042211478673715367929811914166082268573160533 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (3551803730767584378131173053494971555636792386245670973672218278014081262652205496091235914314136099796855026491895323212010858808042211478673715367929811914166082268573160533 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G037082F02AtanSeries.hi) = q11EdgeS004G037082F02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G037082F02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_c01886f87ed0501a : q11EdgeS004G037082F02AtanPositive.lo = N3.frac (19609569247692912551841795574370426901292640427686255584215564048658535891532496156517370033385751251689821799505957771198218356651689883928430056610685132229318837463572851627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G037082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9d7c95873b8acace : q11EdgeS004G037082F02AtanPositive.hi = N3.frac (19609569247706323040402593333156323433206760392018331685651933666841978433078288855806459669536574020232588174961679902234912367776361654614171967394516952778670614527448667221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G037082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082F02AtanPositive_exact : atanP q11EdgeS004G037082F02AtanMagnitude = q11EdgeS004G037082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G037082F02AtanMagnitude q11EdgeS004G037082F02AtanReduced q11EdgeS004G037082F02AtanShifted q11EdgeS004G037082F02AtanPositive
    q11EdgeS004G037082F02AtanReduced_exact q11EdgeS004G037082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G037082F02AtanMagnitude = N3.frac (29116751396026350134221) (7152583400850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7152583400850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7152583400849999999999 rfl
  have hInt7 : (1 : Int) * 7152583400850000000000 < (29116751396026350134221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21964167995176350134220 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G037082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G037082F02AtanShifted.lo = N3.frac (3551803730754173889644100234675415878990044486860394474141647980312643647827550226640091451592837613916447101690583368554747693026633412492236900244652695129857896967329065899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2c3859c54cae669a
  have hBridge24 : q11EdgeS004G037082F02AtanShifted.hi = N3.frac (3551803730767584378131173053494971555636792386245670973672218278014081262652205496091235914314136099796855026491895323212010858808042211478673715367929811914166082268573160533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d521ff332bcc89a1
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (3551803730767584378131173053494971555636792386245670973672218278014081262652205496091235914314136099796855026491895323212010858808042211478673715367929811914166082268573160533 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (19609569247692912551841795574370426901292640427686255584215564048658535891532496156517370033385751251689821799505957771198218356651689883928430056610685132229318837463572851627 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G037082F02AtanShifted.hi) = N3.frac (19609569247692912551841795574370426901292640427686255584215564048658535891532496156517370033385751251689821799505957771198218356651689883928430056610685132229318837463572851627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (3551803730754173889644100234675415878990044486860394474141647980312643647827550226640091451592837613916447101690583368554747693026633412492236900244652695129857896967329065899 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (19609569247706323040402593333156323433206760392018331685651933666841978433078288855806459669536574020232588174961679902234912367776361654614171967394516952778670614527448667221 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G037082F02AtanShifted.lo) = N3.frac (19609569247706323040402593333156323433206760392018331685651933666841978433078288855806459669536574020232588174961679902234912367776361654614171967394516952778670614527448667221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G037082F02AtanPositive.lo = N3.frac (19609569247692912551841795574370426901292640427686255584215564048658535891532496156517370033385751251689821799505957771198218356651689883928430056610685132229318837463572851627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c01886f87ed0501a
  have hBridge46 : q11EdgeS004G037082F02AtanPositive.hi = N3.frac (19609569247706323040402593333156323433206760392018331685651933666841978433078288855806459669536574020232588174961679902234912367776361654614171967394516952778670614527448667221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9d7c95873b8acace
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (19609569247692912551841795574370426901292640427686255584215564048658535891532496156517370033385751251689821799505957771198218356651689883928430056610685132229318837463572851627 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (19609569247692912551841795574370426901292640427686255584215564048658535891532496156517370033385751251689821799505957771198218356651689883928430056610685132229318837463572851627 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G037082F02AtanShifted.hi) = q11EdgeS004G037082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (19609569247706323040402593333156323433206760392018331685651933666841978433078288855806459669536574020232588174961679902234912367776361654614171967394516952778670614527448667221 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (19609569247706323040402593333156323433206760392018331685651933666841978433078288855806459669536574020232588174961679902234912367776361654614171967394516952778670614527448667221 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G037082F02AtanShifted.lo) = q11EdgeS004G037082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G037082F02AtanValue_exact : atanI q11EdgeS004G037082F02AtanArgument = q11EdgeS004G037082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G037082F02AtanArgument q11EdgeS004G037082F02AtanMagnitude q11EdgeS004G037082F02AtanPositive q11EdgeS004G037082F02AtanValue
    q11EdgeS004G037082F02AtanMagnitude_exact q11EdgeS004G037082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G037082F02AtanArgument = N3.frac (29116751396026350134221) (7152583400850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7152583400850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7152583400849999999999 rfl
  have hInt7 : (0 : Int) * 7152583400850000000000 ≤ (29116751396026350134221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29116751396026350134221 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G037082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G037082F02AtanPositive.lo = N3.frac (19609569247692912551841795574370426901292640427686255584215564048658535891532496156517370033385751251689821799505957771198218356651689883928430056610685132229318837463572851627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c01886f87ed0501a
  have hBridge10 : q11EdgeS004G037082F02AtanPositive.hi = N3.frac (19609569247706323040402593333156323433206760392018331685651933666841978433078288855806459669536574020232588174961679902234912367776361654614171967394516952778670614527448667221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9d7c95873b8acace
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1462256151945 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (19609569247692912551841795574370426901292640427686255584215564048658535891532496156517370033385751251689821799505957771198218356651689883928430056610685132229318837463572851627 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 5482643352462678467499543469890205691910341666799829546304818307446980693527646192492512023049405250538016173808673046615451010891453826706211819539901251272957197164899991552 rfl
  have hInt13 : (19609569247692912551841795574370426901292640427686255584215564048658535891532496156517370033385751251689821799505957771198218356651689883928430056610685132229318837463572851627 : Int) * 1099511627776 < ((1462256151945 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 9262344640805492585974869519469714689249522429601155797922667660142053992377210339979178107832630025348152894843921293245568121219486926302506532986442940727042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS004G037082F02AtanPositive.lo) = N3.frac (1462256151945) 1099511627776 := root129_rdn_cert (1462256151945 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1462256151947 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (19609569247706323040402593333156323433206760392018331685651933666841978433078288855806459669536574020232588174961679902234912367776361654614171967394516952778670614527448667221 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 5482643465948678717838831756937460332050532470209694778945849366238984047226613501383539174307314922052461214859081264072942939176801153852986541856856000413317128443444330495 rfl
  have hInt17 : (19609569247706323040402593333156323433206760392018331685651933666841978433078288855806459669536574020232588174961679902234912367776361654614171967394516952778670614527448667221 : Int) * 1099511627776 ≤ (1462256151947 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 9262344527319492335635581232422460049109331626191290565281636601350050638678243031088150956574720353833707853793513075788076192934139599155731810669488191586682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS004G037082F02AtanPositive.hi) = N3.frac (1462256151947) 1099511627776 := root129_rup_cert (1462256151947 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G037082F02AtanValue.lo = N3.frac (1462256151945) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G037082F02AtanValue.hi = N3.frac (1462256151947) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1462256151945 : Int) * 1099511627776 = (1462256151945 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G037082F02AtanPositive.lo) = q11EdgeS004G037082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1462256151947 : Int) * 1099511627776 = (1462256151947 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G037082F02AtanPositive.hi) = q11EdgeS004G037082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G037082F02 : EV := ⟨⟨((3631082302707 : Rat) / 1099511627776), ((1815541151357 : Rat) / 549755813888)⟩, ⟨((1607164229549 : Rat) / 1099511627776), ((803582114775 : Rat) / 549755813888)⟩, ⟨((1462256151945 : Rat) / 1099511627776), ((1462256151947 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G037082F02AtU_exact : edge q11EdgeS004G037082F02U q11EdgeS004G037082Y = q11EdgeS004G037082F02 := by
  refine q11Edge082_exact q11EdgeS004G037082F02U q11EdgeS004G037082Y q11EdgeS004G037082F02LogArgument q11EdgeS004G037082F02AtanArgument q11EdgeS004G037082F02LogValue q11EdgeS004G037082F02AtanValue q11EdgeS004G037082F02
    q11EdgeS004G037082F02LogArgument_exact q11EdgeS004G037082F02AtanArgument_exact q11EdgeS004G037082F02LogValue_exact q11EdgeS004G037082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G037082F02U = N3.frac (29116751396026350134221) (6951124093976657645000) := rfl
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
  have hInt16 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt17 : 0 < (6951124093976657645000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6951124093976657644999 rfl
  have hInt18 : (0 : Int) * 6951124093976657645000 ≤ (29116751396026350134221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29116751396026350134221 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G037082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1390224818795331529 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1390224818795331528 rfl
  have hInt22 : (0 : Int) * 1390224818795331529 ≤ (1430516680170000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1430516680170000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G037082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G037082F02LogValue.lo = N3.frac (1607164229549) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G037082F02LogValue.hi = N3.frac (803582114775) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1607164229549 : Int) * (1099511627776 : Int) = (1607164229549 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082F02LogValue.lo) = N3.frac (1607164229549) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (803582114775 : Int) * (549755813888 : Int) = (803582114775 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082F02LogValue.hi) = N3.frac (803582114775) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G037082F02AtanValue.lo = N3.frac (1462256151945) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G037082F02AtanValue.hi = N3.frac (1462256151947) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1607164229549 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (507652601773 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082F02LogValue.lo) - (1 : Rat)) = N3.frac (507652601773) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (6951124093976657645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (7642841767441248044201824747520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (29116751396026350134221 : Int) * (507652601773 : Int) * (7642841767441248044201824747520000 : Int) = (14781194601370406539302358412573833 : Int) * 6951124093976657645000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G037082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082F02LogValue.lo) - (1 : Rat))) = N3.frac (14781194601370406539302358412573833) (7642841767441248044201824747520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1390224818795331529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (11941940261626950069065351168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1430516680170000000 : Int) * (1462256151945 : Int) * (11941940261626950069065351168 : Int) = (16342045437800941315864453125 : Int) * 1390224818795331529 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G037082Y * q11EdgeS004G037082F02AtanValue.lo) = N3.frac (16342045437800941315864453125) (11941940261626950069065351168) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (7642841767441248044201824747520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (11941940261626950069065351168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (7642841767441248044201824747520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((14781194601370406539302358412573833 : Int) * 11941940261626950069065351168 + (16342045437800941315864453125 : Int) * 7642841767441248044201824747520000) * (7642841767441248044201824747520000 : Int) = (25240103681563008981455608412573833 : Int) * 7642841767441248044201824747520000 * 11941940261626950069065351168 := rfl
  have hBridge57 : ((q11EdgeS004G037082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G037082Y * q11EdgeS004G037082F02AtanValue.lo)) = N3.frac (25240103681563008981455608412573833) (7642841767441248044201824747520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((803582114775 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (253826300887 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082F02LogValue.hi) - (1 : Rat)) = N3.frac (253826300887) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (6951124093976657645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (3821420883720624022100912373760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (29116751396026350134221 : Int) * (253826300887 : Int) * (3821420883720624022100912373760000 : Int) = (7390597300699761645349192381354027 : Int) * 6951124093976657645000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS004G037082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082F02LogValue.hi) - (1 : Rat))) = N3.frac (7390597300699761645349192381354027) (3821420883720624022100912373760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1390224818795331529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (11941940261626950069065351168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1430516680170000000 : Int) * (1462256151947 : Int) * (11941940261626950069065351168 : Int) = (16342045437823293138992109375 : Int) * 1390224818795331529 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G037082Y * q11EdgeS004G037082F02AtanValue.hi) = N3.frac (16342045437823293138992109375) (11941940261626950069065351168) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (3821420883720624022100912373760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (11941940261626950069065351168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (3821420883720624022100912373760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((7390597300699761645349192381354027 : Int) * 11941940261626950069065351168 + (16342045437823293138992109375 : Int) * 3821420883720624022100912373760000) * (3821420883720624022100912373760000 : Int) = (12620051840803215449826667381354027 : Int) * 3821420883720624022100912373760000 * 11941940261626950069065351168 := rfl
  have hBridge77 : ((q11EdgeS004G037082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G037082Y * q11EdgeS004G037082F02AtanValue.hi)) = N3.frac (12620051840803215449826667381354027) (3821420883720624022100912373760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (7642841767441248044201824747520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3631082302707 : Int) * 7642841767441248044201824747520000 ≤ (25240103681563008981455608412573833 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4549637434441879517314020076945408 rfl
  have hInt80 : (25240103681563008981455608412573833 : Int) * 1099511627776 < ((3631082302707 : Int)+1) * 7642841767441248044201824747520000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3093204332999368526887804670574591 rfl
  have hBridge81 : (rdn ((q11EdgeS004G037082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G037082Y * q11EdgeS004G037082F02AtanValue.lo))) = N3.frac (3631082302707) 1099511627776 := root129_rdn_cert (3631082302707 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (3821420883720624022100912373760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3631082302714 : Int)-1) * 3821420883720624022100912373760000 < (12620051840803215449826667381354027 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3217745394266403355193859691773951 rfl
  have hInt84 : (12620051840803215449826667381354027 : Int) * 1099511627776 ≤ (3631082302714 : Int) * 3821420883720624022100912373760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 603675489454220666907052681986048 rfl
  have hBridge85 : (rup ((q11EdgeS004G037082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G037082Y * q11EdgeS004G037082F02AtanValue.hi))) = N3.frac (3631082302714) 1099511627776 := root129_rup_cert (3631082302714 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G037082F02.g.lo = N3.frac (3631082302707) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3631082302707 : Int) * 1099511627776 = (3631082302707 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G037082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G037082Y * q11EdgeS004G037082F02AtanValue.lo))) = q11EdgeS004G037082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G037082F02.g.hi = N3.frac (1815541151357) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3631082302714 : Int) * 549755813888 = (1815541151357 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G037082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G037082Y * q11EdgeS004G037082F02AtanValue.hi))) = q11EdgeS004G037082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G037082F02.l.lo = N3.frac (1607164229549) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1607164229549 : Int) * 1099511627776 = (1607164229549 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082F02LogValue.lo) = q11EdgeS004G037082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G037082F02.l.hi = N3.frac (803582114775) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (803582114775 : Int) * 549755813888 = (803582114775 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082F02LogValue.hi) = q11EdgeS004G037082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G037082F02.a.lo = N3.frac (1462256151945) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1462256151945 : Int) * 1099511627776 = (1462256151945 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G037082F02AtanValue.lo = q11EdgeS004G037082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G037082F02.a.hi = N3.frac (1462256151947) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1462256151947 : Int) * 1099511627776 = (1462256151947 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G037082F02AtanValue.hi = q11EdgeS004G037082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G037082F02_exact : edge (q11EdgeS004G037082X + frequencyEdge 2) q11EdgeS004G037082Y = q11EdgeS004G037082F02 := by
  rw [q11EdgeS004G037082F02U_exact]
  exact q11EdgeS004G037082F02AtU_exact

end Li2Lean.P0.Q11Data
end
