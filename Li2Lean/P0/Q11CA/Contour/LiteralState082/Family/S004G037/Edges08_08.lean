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
def q11EdgeS004G037082P08U : Rat := ((3050036043613883965471 : Rat) / 6951124093976657645000)
def q11EdgeS004G037082P08LogArgument : Rat := ((60462169173458786071911988465568399920251841 : Rat) / 48318126169862809623498142125536946025000000)
def q11EdgeS004G037082P08AtanArgument : Rat := ((3050036043613883965471 : Rat) / 7152583400850000000000)
theorem q11EdgeS004G037082P08U_exact : q11EdgeS004G037082X - pinnedEdge 8 = q11EdgeS004G037082P08U := by
  have hBridge1 : q11EdgeS004G037082X = N3.frac (11738941161084706021721) (6951124093976657645000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (6951124093976657645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6951124093976657645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11738941161084706021721 : Int) * 32 - (40 : Int) * 6951124093976657645000) * (6951124093976657645000 : Int) = (3050036043613883965471 : Int) * 6951124093976657645000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G037082X - pinnedEdge 8) = N3.frac (3050036043613883965471) (6951124093976657645000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G037082P08U = N3.frac (3050036043613883965471) (6951124093976657645000) := rfl
  have hInt9 : (6951124093976657645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6951124093976657645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3050036043613883965471 : Int) * 6951124093976657645000 = (3050036043613883965471 : Int) * 6951124093976657645000 := rfl
  have hBridge12 : (q11EdgeS004G037082X - pinnedEdge 8) = q11EdgeS004G037082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G037082P08LogArgument_exact : q11EdgeS004G037082P08U ^ 2 + q11EdgeS004G037082Y ^ 2 = q11EdgeS004G037082P08LogArgument := by
  have hBridge1 : q11EdgeS004G037082P08U = N3.frac (3050036043613883965471) (6951124093976657645000) := rfl
  have hInt2 : (6951124093976657645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (6951124093976657645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (48318126169862809623498142125536946025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3050036043613883965471 : Int) * (3050036043613883965471 : Int) * (48318126169862809623498142125536946025000000 : Int) = (9302719867343834291189488465568399920251841 : Int) * 6951124093976657645000 * 6951124093976657645000 := rfl
  have hBridge6 : (q11EdgeS004G037082P08U * q11EdgeS004G037082P08U) = N3.frac (9302719867343834291189488465568399920251841) (48318126169862809623498142125536946025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P08U ^ 2) = (q11EdgeS004G037082P08U * q11EdgeS004G037082P08U) := pow_two q11EdgeS004G037082P08U
  have hBridge8 : (q11EdgeS004G037082P08U ^ 2) = N3.frac (9302719867343834291189488465568399920251841) (48318126169862809623498142125536946025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((9302719867343834291189488465568399920251841 : Int) * 1932725046794512384939925685021477841 + (2046377972244598071228900000000000000 : Int) * 48318126169862809623498142125536946025000000) * (48318126169862809623498142125536946025000000 : Int) = (60462169173458786071911988465568399920251841 : Int) * 48318126169862809623498142125536946025000000 * 1932725046794512384939925685021477841 := rfl
  have hBridge21 : ((q11EdgeS004G037082P08U ^ 2) + (q11EdgeS004G037082Y ^ 2)) = N3.frac (60462169173458786071911988465568399920251841) (48318126169862809623498142125536946025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G037082P08LogArgument = N3.frac (60462169173458786071911988465568399920251841) (48318126169862809623498142125536946025000000) := rfl
  have hInt23 : (48318126169862809623498142125536946025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (48318126169862809623498142125536946025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (60462169173458786071911988465568399920251841 : Int) * 48318126169862809623498142125536946025000000 = (60462169173458786071911988465568399920251841 : Int) * 48318126169862809623498142125536946025000000 := rfl
  have hBridge26 : ((q11EdgeS004G037082P08U ^ 2) + (q11EdgeS004G037082Y ^ 2)) = q11EdgeS004G037082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G037082P08AtanArgument_exact : q11EdgeS004G037082P08U / q11EdgeS004G037082Y = q11EdgeS004G037082P08AtanArgument := by
  have hBridge1 : q11EdgeS004G037082P08U = N3.frac (3050036043613883965471) (6951124093976657645000) := rfl
  have hBridge2 : q11EdgeS004G037082Y = N3.frac (1430516680170000000) (1390224818795331529) := rfl
  have hInt3 : (6951124093976657645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1390224818795331529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7152583400850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1430516680170000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3050036043613883965471 : Int) * 1390224818795331529 * (7152583400850000000000 : Int) = (3050036043613883965471 : Int) * 6951124093976657645000 * (1430516680170000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G037082P08U / q11EdgeS004G037082Y) = N3.frac (3050036043613883965471) (7152583400850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G037082P08AtanArgument = N3.frac (3050036043613883965471) (7152583400850000000000) := rfl
  have hInt10 : (7152583400850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7152583400850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3050036043613883965471 : Int) * 7152583400850000000000 = (3050036043613883965471 : Int) * 7152583400850000000000 := rfl
  have hBridge13 : (q11EdgeS004G037082P08U / q11EdgeS004G037082Y) = q11EdgeS004G037082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G037082P08LogK : Int := 0
def q11EdgeS004G037082P08LogDown : Rat := ((171982192079 : Rat) / 137438953472)
def q11EdgeS004G037082P08LogUp : Rat := ((1375857536633 : Rat) / 1099511627776)
def q11EdgeS004G037082P08LogY : Rat := ((34543238607 : Rat) / 309421145551)
theorem q11EdgeS004G037082P08LogK_exact : logRed q11EdgeS004G037082P08LogArgument = q11EdgeS004G037082P08LogK := by
  have hBridge1 : q11EdgeS004G037082P08LogArgument = N3.frac (60462169173458786071911988465568399920251841) (48318126169862809623498142125536946025000000) := rfl
  have hInt2 : (48318126169862809623498142125536946025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-22829163468976471295190940489889805005410239 : Int) * 60462169173458786071911988465568399920251841 + (28566934464663238312291788405745247267645296 : Int) * 48318126169862809623498142125536946025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G037082P08LogArgument.num = (60462169173458786071911988465568399920251841 : Int) ∧ q11EdgeS004G037082P08LogArgument.den = (48318126169862809623498142125536946025000000 : Nat) := N3.canonical hInt2 (-22829163468976471295190940489889805005410239) (28566934464663238312291788405745247267645296) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 60462169173458786071911988465568399920251841 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (60462169173458786071911988465568399920251841 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 60462169173458786071911988465568399920251841 = 145 := N3.log2 hInt5 hInt6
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
  have hInt21 : (60462169173458786071911988465568399920251841 : Int) * 1 * (48318126169862809623498142125536946025000000 : Int) = (60462169173458786071911988465568399920251841 : Int) * 48318126169862809623498142125536946025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS004G037082P08LogArgument / pow2z (0 : Int)) = N3.frac (60462169173458786071911988465568399920251841) (48318126169862809623498142125536946025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (60462169173458786071911988465568399920251841 : Int) * 3 ≤ (4 : Int) * 48318126169862809623498142125536946025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11885997159074880278256603105442584339244477 rfl
  have hBridge42 : (q11EdgeS004G037082P08LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (48318126169862809623498142125536946025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48318126169862809623498142125536946024999999 rfl
  have hInt45 : (2 : Int) * 48318126169862809623498142125536946025000000 ≤ (60462169173458786071911988465568399920251841 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 84750255180650738968739681145631307710755523 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G037082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 145 = 0 := rfl
  have he : (Nat.log2 q11EdgeS004G037082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G037082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 60462169173458786071911988465568399920251841 : Int) - (Nat.log2 48318126169862809623498142125536946025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G037082P08LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS004G037082P08LogDown_exact : rdn (q11EdgeS004G037082P08LogArgument / pow2z q11EdgeS004G037082P08LogK) = q11EdgeS004G037082P08LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G037082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS004G037082P08LogK]
  have hBridge8 : pow2z q11EdgeS004G037082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082P08LogArgument = N3.frac (60462169173458786071911988465568399920251841) (48318126169862809623498142125536946025000000) := rfl
  have hInt10 : (48318126169862809623498142125536946025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (48318126169862809623498142125536946025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (60462169173458786071911988465568399920251841 : Int) * 1 * (48318126169862809623498142125536946025000000 : Int) = (60462169173458786071911988465568399920251841 : Int) * 48318126169862809623498142125536946025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS004G037082P08LogArgument / pow2z q11EdgeS004G037082P08LogK) = N3.frac (60462169173458786071911988465568399920251841) (48318126169862809623498142125536946025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (48318126169862809623498142125536946025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1375857536632 : Int) * 48318126169862809623498142125536946025000000 ≤ (60462169173458786071911988465568399920251841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35939924000370222916156867123005997970735616 rfl
  have hInt18 : (60462169173458786071911988465568399920251841 : Int) * 1099511627776 < ((1375857536632 : Int)+1) * 48318126169862809623498142125536946025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12378202169492586707341275002530948054264383 rfl
  have hBridge19 : (rdn (q11EdgeS004G037082P08LogArgument / pow2z q11EdgeS004G037082P08LogK)) = N3.frac (1375857536632) 1099511627776 := root129_rdn_cert (1375857536632 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G037082P08LogDown = N3.frac (171982192079) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1375857536632 : Int) * 137438953472 = (171982192079 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G037082P08LogArgument / pow2z q11EdgeS004G037082P08LogK)) = q11EdgeS004G037082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G037082P08LogUp_exact : rup (q11EdgeS004G037082P08LogArgument / pow2z q11EdgeS004G037082P08LogK) = q11EdgeS004G037082P08LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G037082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS004G037082P08LogK]
  have hBridge8 : pow2z q11EdgeS004G037082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082P08LogArgument = N3.frac (60462169173458786071911988465568399920251841) (48318126169862809623498142125536946025000000) := rfl
  have hInt10 : (48318126169862809623498142125536946025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (48318126169862809623498142125536946025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (60462169173458786071911988465568399920251841 : Int) * 1 * (48318126169862809623498142125536946025000000 : Int) = (60462169173458786071911988465568399920251841 : Int) * 48318126169862809623498142125536946025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS004G037082P08LogArgument / pow2z q11EdgeS004G037082P08LogK) = N3.frac (60462169173458786071911988465568399920251841) (48318126169862809623498142125536946025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (48318126169862809623498142125536946025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1375857536633 : Int)-1) * 48318126169862809623498142125536946025000000 < (60462169173458786071911988465568399920251841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35939924000370222916156867123005997970735615 rfl
  have hInt18 : (60462169173458786071911988465568399920251841 : Int) * 1099511627776 ≤ (1375857536633 : Int) * 48318126169862809623498142125536946025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12378202169492586707341275002530948054264384 rfl
  have hBridge19 : (rup (q11EdgeS004G037082P08LogArgument / pow2z q11EdgeS004G037082P08LogK)) = N3.frac (1375857536633) 1099511627776 := root129_rup_cert (1375857536633 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G037082P08LogUp = N3.frac (1375857536633) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1375857536633 : Int) * 1099511627776 = (1375857536633 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G037082P08LogArgument / pow2z q11EdgeS004G037082P08LogK)) = q11EdgeS004G037082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G037082P08LogY_exact : logCoordinate q11EdgeS004G037082P08LogDown = q11EdgeS004G037082P08LogY := by
  have hBridge1 : q11EdgeS004G037082P08LogDown = N3.frac (171982192079) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((171982192079 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (34543238607 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS004G037082P08LogDown - (1 : Rat)) = N3.frac (34543238607) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((171982192079 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (309421145551 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS004G037082P08LogDown + (1 : Rat)) = N3.frac (309421145551) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (309421145551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (309421145551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34543238607 : Int) * 137438953472 * (309421145551 : Int) = (34543238607 : Int) * 137438953472 * (309421145551 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G037082P08LogDown - (1 : Rat)) / (q11EdgeS004G037082P08LogDown + (1 : Rat))) = N3.frac (34543238607) (309421145551) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G037082P08LogDown = ((q11EdgeS004G037082P08LogDown - (1 : Rat)) / (q11EdgeS004G037082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G037082P08LogDown = N3.frac (34543238607) (309421145551) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G037082P08LogY = N3.frac (34543238607) (309421145551) := rfl
  have hInt23 : (309421145551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (309421145551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (34543238607 : Int) * 309421145551 = (34543238607 : Int) * 309421145551 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G037082P08LogDown = q11EdgeS004G037082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G037082P08LogH0 : Rat := ((444300317773852275508481237768125315063795067362289996689980376387055477358157116521738204027555880815903410725729556 : Rat) / 442448356314012203280855634471878855654559341961796693920567528083135494797652748467423253413523207857598809278740055)
def q11EdgeS004G037082P08LogH1 : Rat := ((4656151409302725579968444900555086108442415464491354676529287401441809982425995133426793322647 : Rat) / 13863850337620207254462892355778764173109652556054088082542463071985089103439773919522192176165)
def q11EdgeS004G037082P08LogH2 : Rat := ((9740454502581450945849605314931561215921233977882976437213928052274336 : Rat) / 48268369364099730737041245241513290109328380065742212914836809608844055)
def q11EdgeS004G037082P08LogH3 : Rat := ((14545434136593818062600494538045930598161264145 : Rat) / 100830667859146332840419637217596896263566619211)
def q11EdgeS004G037082P08LogH4 : Rat := ((1063895016456165615733652 : Rat) / 9478403086095219582266499)
def q11EdgeS004G037082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G037082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G037082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G037082P08LogP1 : Rat := ((1193235333460135300449 : Rat) / 95741445314093127093601)
def q11EdgeS004G037082P08LogP2 : Rat := ((1423810561017720286124359623753291499601601 : Rat) / 9166424350831484803674512474326990569415147201)
def q11EdgeS004G037082P08LogP3 : Rat := ((1698941069560041784790803506129887953626631117789993439936418849 : Rat) / 877606715710904195218931731663878001987788728468040234815214720160801)
def q11EdgeS004G037082P08LogP4 : Rat := ((2027236513665595382055923991864174963503560346265000734922339584484874839541721763201 : Rat) / 84023335379516407602805408216840994988543348824570230803287654981727812748119841936498134401)
def q11EdgeS004G037082P08LogP5 : Rat := ((2418970237386328838647464714491507632663163254892327807790151191368587794012841638695183189914254166977249 : Rat) / 8044515569345676423288284263125070102810169853850848980373955056057008996320959063044059152973149233774523805068001)
def q11EdgeS004G037082P08LogP6 : Rat := ((2886400757837818738387958100858188454927547152099252001178259075935562323312168939123645609898602933800024881608743682762484801 : Rat) / 770193547460879816396995540449471912935394978501746519348059953772664532012157117605257948786262121232510483935442675301721084407296961601)
theorem q11EdgeS004G037082P08LogH6_exact : hsum (q11EdgeS004G037082P08LogY ^ 2) 6 0 = q11EdgeS004G037082P08LogH6 := by
  have hBridge1 : q11EdgeS004G037082P08LogY = N3.frac (34543238607) (309421145551) := rfl
  have hInt2 : (309421145551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (309421145551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (95741445314093127093601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34543238607 : Int) * (34543238607 : Int) * (95741445314093127093601 : Int) = (1193235333460135300449 : Int) * 309421145551 * 309421145551 := rfl
  have hBridge6 : (q11EdgeS004G037082P08LogY * q11EdgeS004G037082P08LogY) = N3.frac (1193235333460135300449) (95741445314093127093601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P08LogY ^ 2) = (q11EdgeS004G037082P08LogY * q11EdgeS004G037082P08LogY) := pow_two q11EdgeS004G037082P08LogY
  have hBridge8 : (q11EdgeS004G037082P08LogY ^ 2) = N3.frac (1193235333460135300449) (95741445314093127093601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G037082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G037082P08LogH5_exact : hsum (q11EdgeS004G037082P08LogY ^ 2) 5 1 = q11EdgeS004G037082P08LogH5 := by
  have hBridge1 : q11EdgeS004G037082P08LogY = N3.frac (34543238607) (309421145551) := rfl
  have hInt2 : (309421145551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (309421145551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (95741445314093127093601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34543238607 : Int) * (34543238607 : Int) * (95741445314093127093601 : Int) = (1193235333460135300449 : Int) * 309421145551 * 309421145551 := rfl
  have hBridge6 : (q11EdgeS004G037082P08LogY * q11EdgeS004G037082P08LogY) = N3.frac (1193235333460135300449) (95741445314093127093601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P08LogY ^ 2) = (q11EdgeS004G037082P08LogY * q11EdgeS004G037082P08LogY) := pow_two q11EdgeS004G037082P08LogY
  have hBridge8 : (q11EdgeS004G037082P08LogY ^ 2) = N3.frac (1193235333460135300449) (95741445314093127093601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G037082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (95741445314093127093601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1193235333460135300449 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 95741445314093127093601 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G037082P08LogY ^ 2) * q11EdgeS004G037082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G037082P08LogY ^ 2) * q11EdgeS004G037082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G037082P08LogY ^ 2) * q11EdgeS004G037082P08LogH6)) = q11EdgeS004G037082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G037082P08LogY ^ 2) 5 0 q11EdgeS004G037082P08LogH6 q11EdgeS004G037082P08LogH5 q11EdgeS004G037082P08LogH6_exact hBridge32
theorem q11EdgeS004G037082P08LogH4_exact : hsum (q11EdgeS004G037082P08LogY ^ 2) 4 2 = q11EdgeS004G037082P08LogH4 := by
  have hBridge1 : q11EdgeS004G037082P08LogY = N3.frac (34543238607) (309421145551) := rfl
  have hInt2 : (309421145551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (309421145551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (95741445314093127093601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34543238607 : Int) * (34543238607 : Int) * (95741445314093127093601 : Int) = (1193235333460135300449 : Int) * 309421145551 * 309421145551 := rfl
  have hBridge6 : (q11EdgeS004G037082P08LogY * q11EdgeS004G037082P08LogY) = N3.frac (1193235333460135300449) (95741445314093127093601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P08LogY ^ 2) = (q11EdgeS004G037082P08LogY * q11EdgeS004G037082P08LogY) := pow_two q11EdgeS004G037082P08LogY
  have hBridge8 : (q11EdgeS004G037082P08LogY ^ 2) = N3.frac (1193235333460135300449) (95741445314093127093601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082P08LogH4 = N3.frac (1063895016456165615733652) (9478403086095219582266499) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G037082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (95741445314093127093601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1053155898455024398029611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1193235333460135300449 : Int) * (1 : Int) * (1053155898455024398029611 : Int) = (1193235333460135300449 : Int) * 95741445314093127093601 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G037082P08LogY ^ 2) * q11EdgeS004G037082P08LogH5) = N3.frac (1193235333460135300449) (1053155898455024398029611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1053155898455024398029611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9478403086095219582266499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1053155898455024398029611 + (1193235333460135300449 : Int) * 9) * (9478403086095219582266499 : Int) = (1063895016456165615733652 : Int) * 9 * 1053155898455024398029611 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G037082P08LogY ^ 2) * q11EdgeS004G037082P08LogH5)) = N3.frac (1063895016456165615733652) (9478403086095219582266499) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9478403086095219582266499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9478403086095219582266499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1063895016456165615733652 : Int) * 9478403086095219582266499 = (1063895016456165615733652 : Int) * 9478403086095219582266499 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G037082P08LogY ^ 2) * q11EdgeS004G037082P08LogH5)) = q11EdgeS004G037082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G037082P08LogY ^ 2) 4 1 q11EdgeS004G037082P08LogH5 q11EdgeS004G037082P08LogH4 q11EdgeS004G037082P08LogH5_exact hBridge32
theorem q11EdgeS004G037082P08LogH3_exact : hsum (q11EdgeS004G037082P08LogY ^ 2) 3 3 = q11EdgeS004G037082P08LogH3 := by
  have hBridge1 : q11EdgeS004G037082P08LogY = N3.frac (34543238607) (309421145551) := rfl
  have hInt2 : (309421145551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (309421145551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (95741445314093127093601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34543238607 : Int) * (34543238607 : Int) * (95741445314093127093601 : Int) = (1193235333460135300449 : Int) * 309421145551 * 309421145551 := rfl
  have hBridge6 : (q11EdgeS004G037082P08LogY * q11EdgeS004G037082P08LogY) = N3.frac (1193235333460135300449) (95741445314093127093601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P08LogY ^ 2) = (q11EdgeS004G037082P08LogY * q11EdgeS004G037082P08LogY) := pow_two q11EdgeS004G037082P08LogY
  have hBridge8 : (q11EdgeS004G037082P08LogY ^ 2) = N3.frac (1193235333460135300449) (95741445314093127093601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082P08LogH3 = N3.frac (14545434136593818062600494538045930598161264145) (100830667859146332840419637217596896263566619211) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G037082P08LogH4 = N3.frac (1063895016456165615733652) (9478403086095219582266499) := rfl
  have hInt19 : (95741445314093127093601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9478403086095219582266499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (100830667859146332840419637217596896263566619211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1193235333460135300449 : Int) * (1063895016456165615733652 : Int) * (100830667859146332840419637217596896263566619211 : Int) = (141053013858627656826260649817802560508889972 : Int) * 95741445314093127093601 * 9478403086095219582266499 := rfl
  have hBridge23 : ((q11EdgeS004G037082P08LogY ^ 2) * q11EdgeS004G037082P08LogH4) = N3.frac (141053013858627656826260649817802560508889972) (100830667859146332840419637217596896263566619211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (100830667859146332840419637217596896263566619211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100830667859146332840419637217596896263566619211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 100830667859146332840419637217596896263566619211 + (141053013858627656826260649817802560508889972 : Int) * 7) * (100830667859146332840419637217596896263566619211 : Int) = (14545434136593818062600494538045930598161264145 : Int) * 7 * 100830667859146332840419637217596896263566619211 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G037082P08LogY ^ 2) * q11EdgeS004G037082P08LogH4)) = N3.frac (14545434136593818062600494538045930598161264145) (100830667859146332840419637217596896263566619211) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (100830667859146332840419637217596896263566619211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (100830667859146332840419637217596896263566619211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14545434136593818062600494538045930598161264145 : Int) * 100830667859146332840419637217596896263566619211 = (14545434136593818062600494538045930598161264145 : Int) * 100830667859146332840419637217596896263566619211 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G037082P08LogY ^ 2) * q11EdgeS004G037082P08LogH4)) = q11EdgeS004G037082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G037082P08LogY ^ 2) 3 2 q11EdgeS004G037082P08LogH4 q11EdgeS004G037082P08LogH3 q11EdgeS004G037082P08LogH4_exact hBridge32
theorem q11EdgeS004G037082P08LogH2_exact : hsum (q11EdgeS004G037082P08LogY ^ 2) 2 4 = q11EdgeS004G037082P08LogH2 := by
  have hBridge1 : q11EdgeS004G037082P08LogY = N3.frac (34543238607) (309421145551) := rfl
  have hInt2 : (309421145551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (309421145551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (95741445314093127093601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34543238607 : Int) * (34543238607 : Int) * (95741445314093127093601 : Int) = (1193235333460135300449 : Int) * 309421145551 * 309421145551 := rfl
  have hBridge6 : (q11EdgeS004G037082P08LogY * q11EdgeS004G037082P08LogY) = N3.frac (1193235333460135300449) (95741445314093127093601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P08LogY ^ 2) = (q11EdgeS004G037082P08LogY * q11EdgeS004G037082P08LogY) := pow_two q11EdgeS004G037082P08LogY
  have hBridge8 : (q11EdgeS004G037082P08LogY ^ 2) = N3.frac (1193235333460135300449) (95741445314093127093601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082P08LogH2 = N3.frac (9740454502581450945849605314931561215921233977882976437213928052274336) (48268369364099730737041245241513290109328380065742212914836809608844055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G037082P08LogH3 = N3.frac (14545434136593818062600494538045930598161264145) (100830667859146332840419637217596896263566619211) := rfl
  have hInt19 : (95741445314093127093601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (100830667859146332840419637217596896263566619211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9653673872819946147408249048302658021865676013148442582967361921768811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1193235333460135300449 : Int) * (14545434136593818062600494538045930598161264145 : Int) * (9653673872819946147408249048302658021865676013148442582967361921768811 : Int) = (17356125952300959688271253325780638811111592946906770849313226101105 : Int) * 95741445314093127093601 * 100830667859146332840419637217596896263566619211 := rfl
  have hBridge23 : ((q11EdgeS004G037082P08LogY ^ 2) * q11EdgeS004G037082P08LogH3) = N3.frac (17356125952300959688271253325780638811111592946906770849313226101105) (9653673872819946147408249048302658021865676013148442582967361921768811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9653673872819946147408249048302658021865676013148442582967361921768811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (48268369364099730737041245241513290109328380065742212914836809608844055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9653673872819946147408249048302658021865676013148442582967361921768811 + (17356125952300959688271253325780638811111592946906770849313226101105 : Int) * 5) * (48268369364099730737041245241513290109328380065742212914836809608844055 : Int) = (9740454502581450945849605314931561215921233977882976437213928052274336 : Int) * 5 * 9653673872819946147408249048302658021865676013148442582967361921768811 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G037082P08LogY ^ 2) * q11EdgeS004G037082P08LogH3)) = N3.frac (9740454502581450945849605314931561215921233977882976437213928052274336) (48268369364099730737041245241513290109328380065742212914836809608844055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (48268369364099730737041245241513290109328380065742212914836809608844055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (48268369364099730737041245241513290109328380065742212914836809608844055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9740454502581450945849605314931561215921233977882976437213928052274336 : Int) * 48268369364099730737041245241513290109328380065742212914836809608844055 = (9740454502581450945849605314931561215921233977882976437213928052274336 : Int) * 48268369364099730737041245241513290109328380065742212914836809608844055 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G037082P08LogY ^ 2) * q11EdgeS004G037082P08LogH3)) = q11EdgeS004G037082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G037082P08LogY ^ 2) 2 3 q11EdgeS004G037082P08LogH3 q11EdgeS004G037082P08LogH2 q11EdgeS004G037082P08LogH3_exact hBridge32
theorem q11EdgeS004G037082P08LogH1_exact : hsum (q11EdgeS004G037082P08LogY ^ 2) 1 5 = q11EdgeS004G037082P08LogH1 := by
  have hBridge1 : q11EdgeS004G037082P08LogY = N3.frac (34543238607) (309421145551) := rfl
  have hInt2 : (309421145551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (309421145551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (95741445314093127093601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34543238607 : Int) * (34543238607 : Int) * (95741445314093127093601 : Int) = (1193235333460135300449 : Int) * 309421145551 * 309421145551 := rfl
  have hBridge6 : (q11EdgeS004G037082P08LogY * q11EdgeS004G037082P08LogY) = N3.frac (1193235333460135300449) (95741445314093127093601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P08LogY ^ 2) = (q11EdgeS004G037082P08LogY * q11EdgeS004G037082P08LogY) := pow_two q11EdgeS004G037082P08LogY
  have hBridge8 : (q11EdgeS004G037082P08LogY ^ 2) = N3.frac (1193235333460135300449) (95741445314093127093601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082P08LogH1 = N3.frac (4656151409302725579968444900555086108442415464491354676529287401441809982425995133426793322647) (13863850337620207254462892355778764173109652556054088082542463071985089103439773919522192176165) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G037082P08LogH2 = N3.frac (9740454502581450945849605314931561215921233977882976437213928052274336) (48268369364099730737041245241513290109328380065742212914836809608844055) := rfl
  have hInt19 : (95741445314093127093601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (48268369364099730737041245241513290109328380065742212914836809608844055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4621283445873402418154297451926254724369884185351362694180821023995029701146591306507397392055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1193235333460135300449 : Int) * (9740454502581450945849605314931561215921233977882976437213928052274336 : Int) * (4621283445873402418154297451926254724369884185351362694180821023995029701146591306507397392055 : Int) = (11622654476441053938049149542943794690843759713330660782822125815593427093134608973131976864 : Int) * 95741445314093127093601 * 48268369364099730737041245241513290109328380065742212914836809608844055 := rfl
  have hBridge23 : ((q11EdgeS004G037082P08LogY ^ 2) * q11EdgeS004G037082P08LogH2) = N3.frac (11622654476441053938049149542943794690843759713330660782822125815593427093134608973131976864) (4621283445873402418154297451926254724369884185351362694180821023995029701146591306507397392055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4621283445873402418154297451926254724369884185351362694180821023995029701146591306507397392055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13863850337620207254462892355778764173109652556054088082542463071985089103439773919522192176165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4621283445873402418154297451926254724369884185351362694180821023995029701146591306507397392055 + (11622654476441053938049149542943794690843759713330660782822125815593427093134608973131976864 : Int) * 3) * (13863850337620207254462892355778764173109652556054088082542463071985089103439773919522192176165 : Int) = (4656151409302725579968444900555086108442415464491354676529287401441809982425995133426793322647 : Int) * 3 * 4621283445873402418154297451926254724369884185351362694180821023995029701146591306507397392055 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G037082P08LogY ^ 2) * q11EdgeS004G037082P08LogH2)) = N3.frac (4656151409302725579968444900555086108442415464491354676529287401441809982425995133426793322647) (13863850337620207254462892355778764173109652556054088082542463071985089103439773919522192176165) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13863850337620207254462892355778764173109652556054088082542463071985089103439773919522192176165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13863850337620207254462892355778764173109652556054088082542463071985089103439773919522192176165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4656151409302725579968444900555086108442415464491354676529287401441809982425995133426793322647 : Int) * 13863850337620207254462892355778764173109652556054088082542463071985089103439773919522192176165 = (4656151409302725579968444900555086108442415464491354676529287401441809982425995133426793322647 : Int) * 13863850337620207254462892355778764173109652556054088082542463071985089103439773919522192176165 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G037082P08LogY ^ 2) * q11EdgeS004G037082P08LogH2)) = q11EdgeS004G037082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G037082P08LogY ^ 2) 1 4 q11EdgeS004G037082P08LogH2 q11EdgeS004G037082P08LogH1 q11EdgeS004G037082P08LogH2_exact hBridge32
theorem q11EdgeS004G037082P08LogH0_exact : hsum (q11EdgeS004G037082P08LogY ^ 2) 0 6 = q11EdgeS004G037082P08LogH0 := by
  have hBridge1 : q11EdgeS004G037082P08LogY = N3.frac (34543238607) (309421145551) := rfl
  have hInt2 : (309421145551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (309421145551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (95741445314093127093601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34543238607 : Int) * (34543238607 : Int) * (95741445314093127093601 : Int) = (1193235333460135300449 : Int) * 309421145551 * 309421145551 := rfl
  have hBridge6 : (q11EdgeS004G037082P08LogY * q11EdgeS004G037082P08LogY) = N3.frac (1193235333460135300449) (95741445314093127093601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P08LogY ^ 2) = (q11EdgeS004G037082P08LogY * q11EdgeS004G037082P08LogY) := pow_two q11EdgeS004G037082P08LogY
  have hBridge8 : (q11EdgeS004G037082P08LogY ^ 2) = N3.frac (1193235333460135300449) (95741445314093127093601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082P08LogH0 = N3.frac (444300317773852275508481237768125315063795067362289996689980376387055477358157116521738204027555880815903410725729556) (442448356314012203280855634471878855654559341961796693920567528083135494797652748467423253413523207857598809278740055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G037082P08LogH1 = N3.frac (4656151409302725579968444900555086108442415464491354676529287401441809982425995133426793322647) (13863850337620207254462892355778764173109652556054088082542463071985089103439773919522192176165) := rfl
  have hInt19 : (95741445314093127093601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13863850337620207254462892355778764173109652556054088082542463071985089103439773919522192176165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (442448356314012203280855634471878855654559341961796693920567528083135494797652748467423253413523207857598809278740055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1193235333460135300449 : Int) * (4656151409302725579968444900555086108442415464491354676529287401441809982425995133426793322647 : Int) * (442448356314012203280855634471878855654559341961796693920567528083135494797652748467423253413523207857598809278740055 : Int) = (1851961459840072227625603296246459409235725400493302769412848303919982560504368054314950614032672958304601446989501 : Int) * 95741445314093127093601 * 13863850337620207254462892355778764173109652556054088082542463071985089103439773919522192176165 := rfl
  have hBridge23 : ((q11EdgeS004G037082P08LogY ^ 2) * q11EdgeS004G037082P08LogH1) = N3.frac (1851961459840072227625603296246459409235725400493302769412848303919982560504368054314950614032672958304601446989501) (442448356314012203280855634471878855654559341961796693920567528083135494797652748467423253413523207857598809278740055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (442448356314012203280855634471878855654559341961796693920567528083135494797652748467423253413523207857598809278740055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (442448356314012203280855634471878855654559341961796693920567528083135494797652748467423253413523207857598809278740055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 442448356314012203280855634471878855654559341961796693920567528083135494797652748467423253413523207857598809278740055 + (1851961459840072227625603296246459409235725400493302769412848303919982560504368054314950614032672958304601446989501 : Int) * 1) * (442448356314012203280855634471878855654559341961796693920567528083135494797652748467423253413523207857598809278740055 : Int) = (444300317773852275508481237768125315063795067362289996689980376387055477358157116521738204027555880815903410725729556 : Int) * 1 * 442448356314012203280855634471878855654559341961796693920567528083135494797652748467423253413523207857598809278740055 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G037082P08LogY ^ 2) * q11EdgeS004G037082P08LogH1)) = N3.frac (444300317773852275508481237768125315063795067362289996689980376387055477358157116521738204027555880815903410725729556) (442448356314012203280855634471878855654559341961796693920567528083135494797652748467423253413523207857598809278740055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (442448356314012203280855634471878855654559341961796693920567528083135494797652748467423253413523207857598809278740055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (442448356314012203280855634471878855654559341961796693920567528083135494797652748467423253413523207857598809278740055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (444300317773852275508481237768125315063795067362289996689980376387055477358157116521738204027555880815903410725729556 : Int) * 442448356314012203280855634471878855654559341961796693920567528083135494797652748467423253413523207857598809278740055 = (444300317773852275508481237768125315063795067362289996689980376387055477358157116521738204027555880815903410725729556 : Int) * 442448356314012203280855634471878855654559341961796693920567528083135494797652748467423253413523207857598809278740055 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G037082P08LogY ^ 2) * q11EdgeS004G037082P08LogH1)) = q11EdgeS004G037082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G037082P08LogY ^ 2) 0 5 q11EdgeS004G037082P08LogH1 q11EdgeS004G037082P08LogH0 q11EdgeS004G037082P08LogH1_exact hBridge32
theorem q11EdgeS004G037082P08LogP0_exact : (q11EdgeS004G037082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G037082P08LogP0 := by
  have hBridge1 : q11EdgeS004G037082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G037082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G037082P08LogP1_exact : (q11EdgeS004G037082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G037082P08LogP1 := by
  have hBridge1 : q11EdgeS004G037082P08LogP1 = N3.frac (1193235333460135300449) (95741445314093127093601) := rfl
  have hBridge2 : q11EdgeS004G037082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G037082P08LogY = N3.frac (34543238607) (309421145551) := rfl
  have hInt4 : (309421145551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (309421145551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (95741445314093127093601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34543238607 : Int) * (34543238607 : Int) * (95741445314093127093601 : Int) = (1193235333460135300449 : Int) * 309421145551 * 309421145551 := rfl
  have hBridge8 : (q11EdgeS004G037082P08LogY * q11EdgeS004G037082P08LogY) = N3.frac (1193235333460135300449) (95741445314093127093601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082P08LogY ^ 2) = (q11EdgeS004G037082P08LogY * q11EdgeS004G037082P08LogY) := pow_two q11EdgeS004G037082P08LogY
  have hBridge10 : (q11EdgeS004G037082P08LogY ^ 2) = N3.frac (1193235333460135300449) (95741445314093127093601) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (95741445314093127093601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (95741445314093127093601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1193235333460135300449 : Int) * (95741445314093127093601 : Int) = (1193235333460135300449 : Int) * 1 * 95741445314093127093601 := rfl
  have hBridge15 : (q11EdgeS004G037082P08LogP0 * (q11EdgeS004G037082P08LogY ^ 2)) = N3.frac (1193235333460135300449) (95741445314093127093601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (95741445314093127093601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (95741445314093127093601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1193235333460135300449 : Int) * 95741445314093127093601 = (1193235333460135300449 : Int) * 95741445314093127093601 := rfl
  have hBridge19 : (q11EdgeS004G037082P08LogP0 * (q11EdgeS004G037082P08LogY ^ 2)) = q11EdgeS004G037082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082P08LogY ^ 2) 0 q11EdgeS004G037082P08LogP0 q11EdgeS004G037082P08LogP1 q11EdgeS004G037082P08LogP0_exact hBridge19
theorem q11EdgeS004G037082P08LogP2_exact : (q11EdgeS004G037082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G037082P08LogP2 := by
  have hBridge1 : q11EdgeS004G037082P08LogP2 = N3.frac (1423810561017720286124359623753291499601601) (9166424350831484803674512474326990569415147201) := rfl
  have hBridge2 : q11EdgeS004G037082P08LogP1 = N3.frac (1193235333460135300449) (95741445314093127093601) := rfl
  have hBridge3 : q11EdgeS004G037082P08LogY = N3.frac (34543238607) (309421145551) := rfl
  have hInt4 : (309421145551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (309421145551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (95741445314093127093601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34543238607 : Int) * (34543238607 : Int) * (95741445314093127093601 : Int) = (1193235333460135300449 : Int) * 309421145551 * 309421145551 := rfl
  have hBridge8 : (q11EdgeS004G037082P08LogY * q11EdgeS004G037082P08LogY) = N3.frac (1193235333460135300449) (95741445314093127093601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082P08LogY ^ 2) = (q11EdgeS004G037082P08LogY * q11EdgeS004G037082P08LogY) := pow_two q11EdgeS004G037082P08LogY
  have hBridge10 : (q11EdgeS004G037082P08LogY ^ 2) = N3.frac (1193235333460135300449) (95741445314093127093601) := hBridge9.trans hBridge8
  have hInt11 : (95741445314093127093601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (95741445314093127093601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9166424350831484803674512474326990569415147201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1193235333460135300449 : Int) * (1193235333460135300449 : Int) * (9166424350831484803674512474326990569415147201 : Int) = (1423810561017720286124359623753291499601601 : Int) * 95741445314093127093601 * 95741445314093127093601 := rfl
  have hBridge15 : (q11EdgeS004G037082P08LogP1 * (q11EdgeS004G037082P08LogY ^ 2)) = N3.frac (1423810561017720286124359623753291499601601) (9166424350831484803674512474326990569415147201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9166424350831484803674512474326990569415147201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9166424350831484803674512474326990569415147201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1423810561017720286124359623753291499601601 : Int) * 9166424350831484803674512474326990569415147201 = (1423810561017720286124359623753291499601601 : Int) * 9166424350831484803674512474326990569415147201 := rfl
  have hBridge19 : (q11EdgeS004G037082P08LogP1 * (q11EdgeS004G037082P08LogY ^ 2)) = q11EdgeS004G037082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082P08LogY ^ 2) 1 q11EdgeS004G037082P08LogP1 q11EdgeS004G037082P08LogP2 q11EdgeS004G037082P08LogP1_exact hBridge19
theorem q11EdgeS004G037082P08LogP3_exact : (q11EdgeS004G037082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G037082P08LogP3 := by
  have hBridge1 : q11EdgeS004G037082P08LogP3 = N3.frac (1698941069560041784790803506129887953626631117789993439936418849) (877606715710904195218931731663878001987788728468040234815214720160801) := rfl
  have hBridge2 : q11EdgeS004G037082P08LogP2 = N3.frac (1423810561017720286124359623753291499601601) (9166424350831484803674512474326990569415147201) := rfl
  have hBridge3 : q11EdgeS004G037082P08LogY = N3.frac (34543238607) (309421145551) := rfl
  have hInt4 : (309421145551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (309421145551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (95741445314093127093601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34543238607 : Int) * (34543238607 : Int) * (95741445314093127093601 : Int) = (1193235333460135300449 : Int) * 309421145551 * 309421145551 := rfl
  have hBridge8 : (q11EdgeS004G037082P08LogY * q11EdgeS004G037082P08LogY) = N3.frac (1193235333460135300449) (95741445314093127093601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082P08LogY ^ 2) = (q11EdgeS004G037082P08LogY * q11EdgeS004G037082P08LogY) := pow_two q11EdgeS004G037082P08LogY
  have hBridge10 : (q11EdgeS004G037082P08LogY ^ 2) = N3.frac (1193235333460135300449) (95741445314093127093601) := hBridge9.trans hBridge8
  have hInt11 : (9166424350831484803674512474326990569415147201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (95741445314093127093601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (877606715710904195218931731663878001987788728468040234815214720160801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1423810561017720286124359623753291499601601 : Int) * (1193235333460135300449 : Int) * (877606715710904195218931731663878001987788728468040234815214720160801 : Int) = (1698941069560041784790803506129887953626631117789993439936418849 : Int) * 9166424350831484803674512474326990569415147201 * 95741445314093127093601 := rfl
  have hBridge15 : (q11EdgeS004G037082P08LogP2 * (q11EdgeS004G037082P08LogY ^ 2)) = N3.frac (1698941069560041784790803506129887953626631117789993439936418849) (877606715710904195218931731663878001987788728468040234815214720160801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (877606715710904195218931731663878001987788728468040234815214720160801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (877606715710904195218931731663878001987788728468040234815214720160801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1698941069560041784790803506129887953626631117789993439936418849 : Int) * 877606715710904195218931731663878001987788728468040234815214720160801 = (1698941069560041784790803506129887953626631117789993439936418849 : Int) * 877606715710904195218931731663878001987788728468040234815214720160801 := rfl
  have hBridge19 : (q11EdgeS004G037082P08LogP2 * (q11EdgeS004G037082P08LogY ^ 2)) = q11EdgeS004G037082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082P08LogY ^ 2) 2 q11EdgeS004G037082P08LogP2 q11EdgeS004G037082P08LogP3 q11EdgeS004G037082P08LogP2_exact hBridge19
theorem q11EdgeS004G037082P08LogP4_exact : (q11EdgeS004G037082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G037082P08LogP4 := by
  have hBridge1 : q11EdgeS004G037082P08LogP4 = N3.frac (2027236513665595382055923991864174963503560346265000734922339584484874839541721763201) (84023335379516407602805408216840994988543348824570230803287654981727812748119841936498134401) := rfl
  have hBridge2 : q11EdgeS004G037082P08LogP3 = N3.frac (1698941069560041784790803506129887953626631117789993439936418849) (877606715710904195218931731663878001987788728468040234815214720160801) := rfl
  have hBridge3 : q11EdgeS004G037082P08LogY = N3.frac (34543238607) (309421145551) := rfl
  have hInt4 : (309421145551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (309421145551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (95741445314093127093601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34543238607 : Int) * (34543238607 : Int) * (95741445314093127093601 : Int) = (1193235333460135300449 : Int) * 309421145551 * 309421145551 := rfl
  have hBridge8 : (q11EdgeS004G037082P08LogY * q11EdgeS004G037082P08LogY) = N3.frac (1193235333460135300449) (95741445314093127093601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082P08LogY ^ 2) = (q11EdgeS004G037082P08LogY * q11EdgeS004G037082P08LogY) := pow_two q11EdgeS004G037082P08LogY
  have hBridge10 : (q11EdgeS004G037082P08LogY ^ 2) = N3.frac (1193235333460135300449) (95741445314093127093601) := hBridge9.trans hBridge8
  have hInt11 : (877606715710904195218931731663878001987788728468040234815214720160801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (95741445314093127093601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (84023335379516407602805408216840994988543348824570230803287654981727812748119841936498134401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1698941069560041784790803506129887953626631117789993439936418849 : Int) * (1193235333460135300449 : Int) * (84023335379516407602805408216840994988543348824570230803287654981727812748119841936498134401 : Int) = (2027236513665595382055923991864174963503560346265000734922339584484874839541721763201 : Int) * 877606715710904195218931731663878001987788728468040234815214720160801 * 95741445314093127093601 := rfl
  have hBridge15 : (q11EdgeS004G037082P08LogP3 * (q11EdgeS004G037082P08LogY ^ 2)) = N3.frac (2027236513665595382055923991864174963503560346265000734922339584484874839541721763201) (84023335379516407602805408216840994988543348824570230803287654981727812748119841936498134401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (84023335379516407602805408216840994988543348824570230803287654981727812748119841936498134401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (84023335379516407602805408216840994988543348824570230803287654981727812748119841936498134401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2027236513665595382055923991864174963503560346265000734922339584484874839541721763201 : Int) * 84023335379516407602805408216840994988543348824570230803287654981727812748119841936498134401 = (2027236513665595382055923991864174963503560346265000734922339584484874839541721763201 : Int) * 84023335379516407602805408216840994988543348824570230803287654981727812748119841936498134401 := rfl
  have hBridge19 : (q11EdgeS004G037082P08LogP3 * (q11EdgeS004G037082P08LogY ^ 2)) = q11EdgeS004G037082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082P08LogY ^ 2) 3 q11EdgeS004G037082P08LogP3 q11EdgeS004G037082P08LogP4 q11EdgeS004G037082P08LogP3_exact hBridge19
theorem q11EdgeS004G037082P08LogP5_exact : (q11EdgeS004G037082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G037082P08LogP5 := by
  have hBridge1 : q11EdgeS004G037082P08LogP5 = N3.frac (2418970237386328838647464714491507632663163254892327807790151191368587794012841638695183189914254166977249) (8044515569345676423288284263125070102810169853850848980373955056057008996320959063044059152973149233774523805068001) := rfl
  have hBridge2 : q11EdgeS004G037082P08LogP4 = N3.frac (2027236513665595382055923991864174963503560346265000734922339584484874839541721763201) (84023335379516407602805408216840994988543348824570230803287654981727812748119841936498134401) := rfl
  have hBridge3 : q11EdgeS004G037082P08LogY = N3.frac (34543238607) (309421145551) := rfl
  have hInt4 : (309421145551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (309421145551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (95741445314093127093601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34543238607 : Int) * (34543238607 : Int) * (95741445314093127093601 : Int) = (1193235333460135300449 : Int) * 309421145551 * 309421145551 := rfl
  have hBridge8 : (q11EdgeS004G037082P08LogY * q11EdgeS004G037082P08LogY) = N3.frac (1193235333460135300449) (95741445314093127093601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082P08LogY ^ 2) = (q11EdgeS004G037082P08LogY * q11EdgeS004G037082P08LogY) := pow_two q11EdgeS004G037082P08LogY
  have hBridge10 : (q11EdgeS004G037082P08LogY ^ 2) = N3.frac (1193235333460135300449) (95741445314093127093601) := hBridge9.trans hBridge8
  have hInt11 : (84023335379516407602805408216840994988543348824570230803287654981727812748119841936498134401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (95741445314093127093601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8044515569345676423288284263125070102810169853850848980373955056057008996320959063044059152973149233774523805068001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2027236513665595382055923991864174963503560346265000734922339584484874839541721763201 : Int) * (1193235333460135300449 : Int) * (8044515569345676423288284263125070102810169853850848980373955056057008996320959063044059152973149233774523805068001 : Int) = (2418970237386328838647464714491507632663163254892327807790151191368587794012841638695183189914254166977249 : Int) * 84023335379516407602805408216840994988543348824570230803287654981727812748119841936498134401 * 95741445314093127093601 := rfl
  have hBridge15 : (q11EdgeS004G037082P08LogP4 * (q11EdgeS004G037082P08LogY ^ 2)) = N3.frac (2418970237386328838647464714491507632663163254892327807790151191368587794012841638695183189914254166977249) (8044515569345676423288284263125070102810169853850848980373955056057008996320959063044059152973149233774523805068001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8044515569345676423288284263125070102810169853850848980373955056057008996320959063044059152973149233774523805068001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (8044515569345676423288284263125070102810169853850848980373955056057008996320959063044059152973149233774523805068001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2418970237386328838647464714491507632663163254892327807790151191368587794012841638695183189914254166977249 : Int) * 8044515569345676423288284263125070102810169853850848980373955056057008996320959063044059152973149233774523805068001 = (2418970237386328838647464714491507632663163254892327807790151191368587794012841638695183189914254166977249 : Int) * 8044515569345676423288284263125070102810169853850848980373955056057008996320959063044059152973149233774523805068001 := rfl
  have hBridge19 : (q11EdgeS004G037082P08LogP4 * (q11EdgeS004G037082P08LogY ^ 2)) = q11EdgeS004G037082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082P08LogY ^ 2) 4 q11EdgeS004G037082P08LogP4 q11EdgeS004G037082P08LogP5 q11EdgeS004G037082P08LogP4_exact hBridge19
theorem q11EdgeS004G037082P08LogP6_exact : (q11EdgeS004G037082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G037082P08LogP6 := by
  have hBridge1 : q11EdgeS004G037082P08LogP6 = N3.frac (2886400757837818738387958100858188454927547152099252001178259075935562323312168939123645609898602933800024881608743682762484801) (770193547460879816396995540449471912935394978501746519348059953772664532012157117605257948786262121232510483935442675301721084407296961601) := rfl
  have hBridge2 : q11EdgeS004G037082P08LogP5 = N3.frac (2418970237386328838647464714491507632663163254892327807790151191368587794012841638695183189914254166977249) (8044515569345676423288284263125070102810169853850848980373955056057008996320959063044059152973149233774523805068001) := rfl
  have hBridge3 : q11EdgeS004G037082P08LogY = N3.frac (34543238607) (309421145551) := rfl
  have hInt4 : (309421145551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (309421145551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (95741445314093127093601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34543238607 : Int) * (34543238607 : Int) * (95741445314093127093601 : Int) = (1193235333460135300449 : Int) * 309421145551 * 309421145551 := rfl
  have hBridge8 : (q11EdgeS004G037082P08LogY * q11EdgeS004G037082P08LogY) = N3.frac (1193235333460135300449) (95741445314093127093601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082P08LogY ^ 2) = (q11EdgeS004G037082P08LogY * q11EdgeS004G037082P08LogY) := pow_two q11EdgeS004G037082P08LogY
  have hBridge10 : (q11EdgeS004G037082P08LogY ^ 2) = N3.frac (1193235333460135300449) (95741445314093127093601) := hBridge9.trans hBridge8
  have hInt11 : (8044515569345676423288284263125070102810169853850848980373955056057008996320959063044059152973149233774523805068001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (95741445314093127093601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (770193547460879816396995540449471912935394978501746519348059953772664532012157117605257948786262121232510483935442675301721084407296961601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2418970237386328838647464714491507632663163254892327807790151191368587794012841638695183189914254166977249 : Int) * (1193235333460135300449 : Int) * (770193547460879816396995540449471912935394978501746519348059953772664532012157117605257948786262121232510483935442675301721084407296961601 : Int) = (2886400757837818738387958100858188454927547152099252001178259075935562323312168939123645609898602933800024881608743682762484801 : Int) * 8044515569345676423288284263125070102810169853850848980373955056057008996320959063044059152973149233774523805068001 * 95741445314093127093601 := rfl
  have hBridge15 : (q11EdgeS004G037082P08LogP5 * (q11EdgeS004G037082P08LogY ^ 2)) = N3.frac (2886400757837818738387958100858188454927547152099252001178259075935562323312168939123645609898602933800024881608743682762484801) (770193547460879816396995540449471912935394978501746519348059953772664532012157117605257948786262121232510483935442675301721084407296961601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (770193547460879816396995540449471912935394978501746519348059953772664532012157117605257948786262121232510483935442675301721084407296961601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (770193547460879816396995540449471912935394978501746519348059953772664532012157117605257948786262121232510483935442675301721084407296961601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2886400757837818738387958100858188454927547152099252001178259075935562323312168939123645609898602933800024881608743682762484801 : Int) * 770193547460879816396995540449471912935394978501746519348059953772664532012157117605257948786262121232510483935442675301721084407296961601 = (2886400757837818738387958100858188454927547152099252001178259075935562323312168939123645609898602933800024881608743682762484801 : Int) * 770193547460879816396995540449471912935394978501746519348059953772664532012157117605257948786262121232510483935442675301721084407296961601 := rfl
  have hBridge19 : (q11EdgeS004G037082P08LogP5 * (q11EdgeS004G037082P08LogY ^ 2)) = q11EdgeS004G037082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082P08LogY ^ 2) 5 q11EdgeS004G037082P08LogP5 q11EdgeS004G037082P08LogP6 q11EdgeS004G037082P08LogP5_exact hBridge19
def q11EdgeS004G037082P08LogPositive : QI := ⟨((246522704111 : Rat) / 1099511627776), ((246522704115 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G037082P08LogPositive_exact : logPos q11EdgeS004G037082P08LogArgument q11EdgeS004G037082P08LogK = q11EdgeS004G037082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G037082P08LogArgument q11EdgeS004G037082P08LogK q11EdgeS004G037082P08LogDown q11EdgeS004G037082P08LogUp q11EdgeS004G037082P08LogY q11EdgeS004G037082P08LogH0 q11EdgeS004G037082P08LogP6 q11EdgeS004G037082P08LogPositive
    q11EdgeS004G037082P08LogDown_exact q11EdgeS004G037082P08LogUp_exact q11EdgeS004G037082P08LogY_exact q11EdgeS004G037082P08LogH0_exact q11EdgeS004G037082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G037082P08LogDown = N3.frac (171982192079) (137438953472) := rfl
  have hBridge5 : q11EdgeS004G037082P08LogUp = N3.frac (1375857536633) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G037082P08LogY = N3.frac (34543238607) (309421145551) := rfl
  have hBridge7 : q11EdgeS004G037082P08LogH0 = N3.frac (444300317773852275508481237768125315063795067362289996689980376387055477358157116521738204027555880815903410725729556) (442448356314012203280855634471878855654559341961796693920567528083135494797652748467423253413523207857598809278740055) := rfl
  have hBridge8 : q11EdgeS004G037082P08LogP6 = N3.frac (2886400757837818738387958100858188454927547152099252001178259075935562323312168939123645609898602933800024881608743682762484801) (770193547460879816396995540449471912935394978501746519348059953772664532012157117605257948786262121232510483935442675301721084407296961601) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (171982192079 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 171982192078 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G037082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (309421145551 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 309421145550 rfl
  have hInt15 : (0 : Int) * 309421145551 ≤ (34543238607 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34543238607 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G037082P08LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (309421145551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (442448356314012203280855634471878855654559341961796693920567528083135494797652748467423253413523207857598809278740055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (136902877257838679812155831005741680411928725525927876711066521939536147964238914376693762676387722090222508047201315888048745305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (34543238607 : Int) * (444300317773852275508481237768125315063795067362289996689980376387055477358157116521738204027555880815903410725729556 : Int) * (136902877257838679812155831005741680411928725525927876711066521939536147964238914376693762676387722090222508047201315888048745305 : Int) = (15347571890028102218459369648407052897325724438845221469591232347685725940529107273805504684111511194049805356963999087060168492 : Int) * 309421145551 * 442448356314012203280855634471878855654559341961796693920567528083135494797652748467423253413523207857598809278740055 := rfl
  have hBridge21 : (q11EdgeS004G037082P08LogY * q11EdgeS004G037082P08LogH0) = N3.frac (15347571890028102218459369648407052897325724438845221469591232347685725940529107273805504684111511194049805356963999087060168492) (136902877257838679812155831005741680411928725525927876711066521939536147964238914376693762676387722090222508047201315888048745305) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (136902877257838679812155831005741680411928725525927876711066521939536147964238914376693762676387722090222508047201315888048745305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (136902877257838679812155831005741680411928725525927876711066521939536147964238914376693762676387722090222508047201315888048745305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (15347571890028102218459369648407052897325724438845221469591232347685725940529107273805504684111511194049805356963999087060168492 : Int) * (136902877257838679812155831005741680411928725525927876711066521939536147964238914376693762676387722090222508047201315888048745305 : Int) = (30695143780056204436918739296814105794651448877690442939182464695371451881058214547611009368223022388099610713927998174120336984 : Int) * 1 * 136902877257838679812155831005741680411928725525927876711066521939536147964238914376693762676387722090222508047201315888048745305 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G037082P08LogY * q11EdgeS004G037082P08LogH0)) = N3.frac (30695143780056204436918739296814105794651448877690442939182464695371451881058214547611009368223022388099610713927998174120336984) (136902877257838679812155831005741680411928725525927876711066521939536147964238914376693762676387722090222508047201315888048745305) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (309421145551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (770193547460879816396995540449471912935394978501746519348059953772664532012157117605257948786262121232510483935442675301721084407296961601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (238314169751333920147892913520513956733469249302663425670903696585765963724828966388017144334293715603122633962922055322150672499195789722023078987151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34543238607 : Int) * (2886400757837818738387958100858188454927547152099252001178259075935562323312168939123645609898602933800024881608743682762484801 : Int) * (238314169751333920147892913520513956733469249302663425670903696585765963724828966388017144334293715603122633962922055322150672499195789722023078987151 : Int) = (99705630093417398088550947213462975268334926172207782822922848400905461090891530210842147778435482218204484707947759051168425389153912207 : Int) * 309421145551 * 770193547460879816396995540449471912935394978501746519348059953772664532012157117605257948786262121232510483935442675301721084407296961601 := rfl
  have hBridge31 : (q11EdgeS004G037082P08LogY * q11EdgeS004G037082P08LogP6) = N3.frac (99705630093417398088550947213462975268334926172207782822922848400905461090891530210842147778435482218204484707947759051168425389153912207) (238314169751333920147892913520513956733469249302663425670903696585765963724828966388017144334293715603122633962922055322150672499195789722023078987151) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (309421145551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (309421145551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (95741445314093127093601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (34543238607 : Int) * (34543238607 : Int) * (95741445314093127093601 : Int) = (1193235333460135300449 : Int) * 309421145551 * 309421145551 := rfl
  have hBridge36 : (q11EdgeS004G037082P08LogY * q11EdgeS004G037082P08LogY) = N3.frac (1193235333460135300449) (95741445314093127093601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G037082P08LogY ^ 2) = (q11EdgeS004G037082P08LogY * q11EdgeS004G037082P08LogY) := pow_two q11EdgeS004G037082P08LogY
  have hBridge38 : (q11EdgeS004G037082P08LogY ^ 2) = N3.frac (1193235333460135300449) (95741445314093127093601) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (95741445314093127093601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (95741445314093127093601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 95741445314093127093601 - (1193235333460135300449 : Int) * 1) * (95741445314093127093601 : Int) = (94548209980632991793152 : Int) * 1 * 95741445314093127093601 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G037082P08LogY ^ 2)) = N3.frac (94548209980632991793152) (95741445314093127093601) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (238314169751333920147892913520513956733469249302663425670903696585765963724828966388017144334293715603122633962922055322150672499195789722023078987151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (95741445314093127093601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (235344036107762845411069162418081816131277584431106678174453535037009137444510424410870710481193351151162596193907570051109302806759801935945376202752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (94548209980632991793152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (99705630093417398088550947213462975268334926172207782822922848400905461090891530210842147778435482218204484707947759051168425389153912207 : Int) * 95741445314093127093601 * (235344036107762845411069162418081816131277584431106678174453535037009137444510424410870710481193351151162596193907570051109302806759801935945376202752 : Int) = (99705630093417398088550947213462975268334926172207782822922848400905461090891530210842147778435482218204484707947759051168425389153912207 : Int) * 238314169751333920147892913520513956733469249302663425670903696585765963724828966388017144334293715603122633962922055322150672499195789722023078987151 * (94548209980632991793152 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G037082P08LogY * q11EdgeS004G037082P08LogP6) / ((1 : Rat) - (q11EdgeS004G037082P08LogY ^ 2))) = N3.frac (99705630093417398088550947213462975268334926172207782822922848400905461090891530210842147778435482218204484707947759051168425389153912207) (235344036107762845411069162418081816131277584431106678174453535037009137444510424410870710481193351151162596193907570051109302806759801935945376202752) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (235344036107762845411069162418081816131277584431106678174453535037009137444510424410870710481193351151162596193907570051109302806759801935945376202752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (117672018053881422705534581209040908065638792215553339087226767518504568722255212205435355240596675575581298096953785025554651403379900967972688101376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (99705630093417398088550947213462975268334926172207782822922848400905461090891530210842147778435482218204484707947759051168425389153912207 : Int) * (117672018053881422705534581209040908065638792215553339087226767518504568722255212205435355240596675575581298096953785025554651403379900967972688101376 : Int) = (99705630093417398088550947213462975268334926172207782822922848400905461090891530210842147778435482218204484707947759051168425389153912207 : Int) * 1 * 235344036107762845411069162418081816131277584431106678174453535037009137444510424410870710481193351151162596193907570051109302806759801935945376202752 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G037082P08LogY * q11EdgeS004G037082P08LogP6) / ((1 : Rat) - (q11EdgeS004G037082P08LogY ^ 2)))) = N3.frac (99705630093417398088550947213462975268334926172207782822922848400905461090891530210842147778435482218204484707947759051168425389153912207) (117672018053881422705534581209040908065638792215553339087226767518504568722255212205435355240596675575581298096953785025554651403379900967972688101376) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS004G037082P08LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS004G037082P08LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS004G037082P08LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G037082P08LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1375857536633 : Int) * 137438953472 - (171982192079 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge70 : (q11EdgeS004G037082P08LogUp - q11EdgeS004G037082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1375857536632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (171982192079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 137438953472 * (1375857536632 : Int) = (1 : Int) * 1099511627776 * (171982192079 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G037082P08LogUp - q11EdgeS004G037082P08LogDown) / q11EdgeS004G037082P08LogDown) = N3.frac (1) (1375857536632) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (136902877257838679812155831005741680411928725525927876711066521939536147964238914376693762676387722090222508047201315888048745305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (117672018053881422705534581209040908065638792215553339087226767518504568722255212205435355240596675575581298096953785025554651403379900967972688101376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (6471960992963478248804401966497249943610133571855433649797472213517751279724036671298944538232817156656971395332458176405505827185894553238497845575680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((30695143780056204436918739296814105794651448877690442939182464695371451881058214547611009368223022388099610713927998174120336984 : Int) * 117672018053881422705534581209040908065638792215553339087226767518504568722255212205435355240596675575581298096953785025554651403379900967972688101376 - (99705630093417398088550947213462975268334926172207782822922848400905461090891530210842147778435482218204484707947759051168425389153912207 : Int) * 136902877257838679812155831005741680411928725525927876711066521939536147964238914376693762676387722090222508047201315888048745305) * (6471960992963478248804401966497249943610133571855433649797472213517751279724036671298944538232817156656971395332458176405505827185894553238497845575680 : Int) = (1451085449745753554047860474892092653381180295253679174545006658422920749416048280846159537716548324631211652741005901250657201960808793777462866595399 : Int) * 136902877257838679812155831005741680411928725525927876711066521939536147964238914376693762676387722090222508047201315888048745305 * 117672018053881422705534581209040908065638792215553339087226767518504568722255212205435355240596675575581298096953785025554651403379900967972688101376 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G037082P08LogY * q11EdgeS004G037082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G037082P08LogY * q11EdgeS004G037082P08LogP6) / ((1 : Rat) - (q11EdgeS004G037082P08LogY ^ 2))))) = N3.frac (1451085449745753554047860474892092653381180295253679174545006658422920749416048280846159537716548324631211652741005901250657201960808793777462866595399) (6471960992963478248804401966497249943610133571855433649797472213517751279724036671298944538232817156656971395332458176405505827185894553238497845575680) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G037082P08LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (6471960992963478248804401966497249943610133571855433649797472213517751279724036671298944538232817156656971395332458176405505827185894553238497845575680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (6471960992963478248804401966497249943610133571855433649797472213517751279724036671298944538232817156656971395332458176405505827185894553238497845575680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((1451085449745753554047860474892092653381180295253679174545006658422920749416048280846159537716548324631211652741005901250657201960808793777462866595399 : Int) * 1 + (0 : Int) * 6471960992963478248804401966497249943610133571855433649797472213517751279724036671298944538232817156656971395332458176405505827185894553238497845575680) * (6471960992963478248804401966497249943610133571855433649797472213517751279724036671298944538232817156656971395332458176405505827185894553238497845575680 : Int) = (1451085449745753554047860474892092653381180295253679174545006658422920749416048280846159537716548324631211652741005901250657201960808793777462866595399 : Int) * 6471960992963478248804401966497249943610133571855433649797472213517751279724036671298944538232817156656971395332458176405505827185894553238497845575680 * 1 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G037082P08LogY * q11EdgeS004G037082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G037082P08LogY * q11EdgeS004G037082P08LogP6) / ((1 : Rat) - (q11EdgeS004G037082P08LogY ^ 2))))) + ((q11EdgeS004G037082P08LogK : Rat) * L2.lo)) = N3.frac (1451085449745753554047860474892092653381180295253679174545006658422920749416048280846159537716548324631211652741005901250657201960808793777462866595399) (6471960992963478248804401966497249943610133571855433649797472213517751279724036671298944538232817156656971395332458176405505827185894553238497845575680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (136902877257838679812155831005741680411928725525927876711066521939536147964238914376693762676387722090222508047201315888048745305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (117672018053881422705534581209040908065638792215553339087226767518504568722255212205435355240596675575581298096953785025554651403379900967972688101376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (6471960992963478248804401966497249943610133571855433649797472213517751279724036671298944538232817156656971395332458176405505827185894553238497845575680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((30695143780056204436918739296814105794651448877690442939182464695371451881058214547611009368223022388099610713927998174120336984 : Int) * 117672018053881422705534581209040908065638792215553339087226767518504568722255212205435355240596675575581298096953785025554651403379900967972688101376 + (99705630093417398088550947213462975268334926172207782822922848400905461090891530210842147778435482218204484707947759051168425389153912207 : Int) * 136902877257838679812155831005741680411928725525927876711066521939536147964238914376693762676387722090222508047201315888048745305) * (6471960992963478248804401966497249943610133571855433649797472213517751279724036671298944538232817156656971395332458176405505827185894553238497845575680 : Int) = (1451085449756721173358136388681833257574661222533196016423949514533442262740147881566157606039740960886839555785008394568531455456437320570269796938169 : Int) * 136902877257838679812155831005741680411928725525927876711066521939536147964238914376693762676387722090222508047201315888048745305 * 117672018053881422705534581209040908065638792215553339087226767518504568722255212205435355240596675575581298096953785025554651403379900967972688101376 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G037082P08LogY * q11EdgeS004G037082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G037082P08LogY * q11EdgeS004G037082P08LogP6) / ((1 : Rat) - (q11EdgeS004G037082P08LogY ^ 2))))) = N3.frac (1451085449756721173358136388681833257574661222533196016423949514533442262740147881566157606039740960886839555785008394568531455456437320570269796938169) (6471960992963478248804401966497249943610133571855433649797472213517751279724036671298944538232817156656971395332458176405505827185894553238497845575680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (6471960992963478248804401966497249943610133571855433649797472213517751279724036671298944538232817156656971395332458176405505827185894553238497845575680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1375857536632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (6471960992963478248804401966497249943610133571855433649797472213517751279724036671298944538232817156656971395332458176405505827185894553238497845575680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((1451085449756721173358136388681833257574661222533196016423949514533442262740147881566157606039740960886839555785008394568531455456437320570269796938169 : Int) * 1375857536632 + (1 : Int) * 6471960992963478248804401966497249943610133571855433649797472213517751279724036671298944538232817156656971395332458176405505827185894553238497845575680) * (6471960992963478248804401966497249943610133571855433649797472213517751279724036671298944538232817156656971395332458176405505827185894553238497845575680 : Int) = (1451085449761425120402542142997329455314064128977942557899284079577672268764234075525487390957968512369257721367355934035938067264975997036980265300409 : Int) * 6471960992963478248804401966497249943610133571855433649797472213517751279724036671298944538232817156656971395332458176405505827185894553238497845575680 * 1375857536632 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G037082P08LogY * q11EdgeS004G037082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G037082P08LogY * q11EdgeS004G037082P08LogP6) / ((1 : Rat) - (q11EdgeS004G037082P08LogY ^ 2))))) + ((q11EdgeS004G037082P08LogUp - q11EdgeS004G037082P08LogDown) / q11EdgeS004G037082P08LogDown)) = N3.frac (1451085449761425120402542142997329455314064128977942557899284079577672268764234075525487390957968512369257721367355934035938067264975997036980265300409) (6471960992963478248804401966497249943610133571855433649797472213517751279724036671298944538232817156656971395332458176405505827185894553238497845575680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G037082P08LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (6471960992963478248804401966497249943610133571855433649797472213517751279724036671298944538232817156656971395332458176405505827185894553238497845575680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (6471960992963478248804401966497249943610133571855433649797472213517751279724036671298944538232817156656971395332458176405505827185894553238497845575680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((1451085449761425120402542142997329455314064128977942557899284079577672268764234075525487390957968512369257721367355934035938067264975997036980265300409 : Int) * 1 + (0 : Int) * 6471960992963478248804401966497249943610133571855433649797472213517751279724036671298944538232817156656971395332458176405505827185894553238497845575680) * (6471960992963478248804401966497249943610133571855433649797472213517751279724036671298944538232817156656971395332458176405505827185894553238497845575680 : Int) = (1451085449761425120402542142997329455314064128977942557899284079577672268764234075525487390957968512369257721367355934035938067264975997036980265300409 : Int) * 6471960992963478248804401966497249943610133571855433649797472213517751279724036671298944538232817156656971395332458176405505827185894553238497845575680 * 1 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G037082P08LogY * q11EdgeS004G037082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G037082P08LogY * q11EdgeS004G037082P08LogP6) / ((1 : Rat) - (q11EdgeS004G037082P08LogY ^ 2))))) + ((q11EdgeS004G037082P08LogUp - q11EdgeS004G037082P08LogDown) / q11EdgeS004G037082P08LogDown)) + ((q11EdgeS004G037082P08LogK : Rat) * L2.hi)) = N3.frac (1451085449761425120402542142997329455314064128977942557899284079577672268764234075525487390957968512369257721367355934035938067264975997036980265300409) (6471960992963478248804401966497249943610133571855433649797472213517751279724036671298944538232817156656971395332458176405505827185894553238497845575680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (6471960992963478248804401966497249943610133571855433649797472213517751279724036671298944538232817156656971395332458176405505827185894553238497845575680 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (246522704111 : Int) * 6471960992963478248804401966497249943610133571855433649797472213517751279724036671298944538232817156656971395332458176405505827185894553238497845575680 ≤ (1451085449745753554047860474892092653381180295253679174545006658422920749416048280846159537716548324631211652741005901250657201960808793777462866595399 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5753234195508239057629088326340102962804449140237257606563201041184760677424205527541403766918305983508257131434859731071873062892555154737958584582144 rfl
  have hInt114 : (1451085449745753554047860474892092653381180295253679174545006658422920749416048280846159537716548324631211652741005901250657201960808793777462866595399 : Int) * 1099511627776 < ((246522704111 : Int)+1) * 6471960992963478248804401966497249943610133571855433649797472213517751279724036671298944538232817156656971395332458176405505827185894553238497845575680 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 718726797455239191175313640157146980805684431618176043234271172332990602299831143757540771314511173148714263897598445333632764293339398500539260993535 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G037082P08LogY * q11EdgeS004G037082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G037082P08LogY * q11EdgeS004G037082P08LogP6) / ((1 : Rat) - (q11EdgeS004G037082P08LogY ^ 2))))) + ((q11EdgeS004G037082P08LogK : Rat) * L2.lo))) = N3.frac (246522704111) 1099511627776 := root129_rdn_cert (246522704111 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (6471960992963478248804401966497249943610133571855433649797472213517751279724036671298944538232817156656971395332458176405505827185894553238497845575680 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((246522704115 : Int)-1) * 6471960992963478248804401966497249943610133571855433649797472213517751279724036671298944538232817156656971395332458176405505827185894553238497845575680 < (1451085449761425120402542142997329455314064128977942557899284079577672268764234075525487390957968512369257721367355934035938067264975997036980265300409 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3568420649053439767911780190013960252054205403085626883315125035964428458599983368694118678066402914572871818732616505786038593280299509361204594212863 rfl
  have hInt118 : (1451085449761425120402542142997329455314064128977942557899284079577672268764234075525487390957968512369257721367355934035938067264975997036980265300409 : Int) * 1099511627776 ≤ (246522704115 : Int) * 6471960992963478248804401966497249943610133571855433649797472213517751279724036671298944538232817156656971395332458176405505827185894553238497845575680 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2903540343910038480892621776483289691555928168769806766482347177553322821124053302604825860166414242084099576599841670619467233905595043877293251362816 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G037082P08LogY * q11EdgeS004G037082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G037082P08LogY * q11EdgeS004G037082P08LogP6) / ((1 : Rat) - (q11EdgeS004G037082P08LogY ^ 2))))) + ((q11EdgeS004G037082P08LogUp - q11EdgeS004G037082P08LogDown) / q11EdgeS004G037082P08LogDown)) + ((q11EdgeS004G037082P08LogK : Rat) * L2.hi))) = N3.frac (246522704115) 1099511627776 := root129_rup_cert (246522704115 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G037082P08LogPositive.lo = N3.frac (246522704111) (1099511627776) := rfl
  have hBridge121 : q11EdgeS004G037082P08LogPositive.hi = N3.frac (246522704115) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (246522704111 : Int) * 1099511627776 = (246522704111 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G037082P08LogY * q11EdgeS004G037082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G037082P08LogY * q11EdgeS004G037082P08LogP6) / ((1 : Rat) - (q11EdgeS004G037082P08LogY ^ 2))))) + ((q11EdgeS004G037082P08LogK : Rat) * L2.lo))) = q11EdgeS004G037082P08LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (246522704115 : Int) * 1099511627776 = (246522704115 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G037082P08LogY * q11EdgeS004G037082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G037082P08LogY * q11EdgeS004G037082P08LogP6) / ((1 : Rat) - (q11EdgeS004G037082P08LogY ^ 2))))) + ((q11EdgeS004G037082P08LogUp - q11EdgeS004G037082P08LogDown) / q11EdgeS004G037082P08LogDown)) + ((q11EdgeS004G037082P08LogK : Rat) * L2.hi))) = q11EdgeS004G037082P08LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G037082P08LogValue : QI := ⟨((246522704111 : Rat) / 1099511627776), ((246522704115 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G037082P08LogValue_exact : logI q11EdgeS004G037082P08LogArgument = q11EdgeS004G037082P08LogValue := by
  refine q11LogI082_exact q11EdgeS004G037082P08LogArgument q11EdgeS004G037082P08LogK q11EdgeS004G037082P08LogPositive q11EdgeS004G037082P08LogValue q11EdgeS004G037082P08LogK_exact q11EdgeS004G037082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G037082P08LogArgument = N3.frac (60462169173458786071911988465568399920251841) (48318126169862809623498142125536946025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (48318126169862809623498142125536946025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48318126169862809623498142125536946024999999 rfl
  have hInt7 : (0 : Int) * 48318126169862809623498142125536946025000000 < (60462169173458786071911988465568399920251841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60462169173458786071911988465568399920251840 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G037082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G037082P08LogPositive.lo = N3.frac (246522704111) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G037082P08LogPositive.hi = N3.frac (246522704115) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G037082P08LogValue.lo = N3.frac (246522704111) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G037082P08LogValue.hi = N3.frac (246522704115) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (246522704111 : Int) * 1099511627776 = (246522704111 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G037082P08LogPositive.lo = q11EdgeS004G037082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (246522704115 : Int) * 1099511627776 = (246522704115 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G037082P08LogPositive.hi = q11EdgeS004G037082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G037082P08AtanMagnitude : Rat := ((3050036043613883965471 : Rat) / 7152583400850000000000)
def q11EdgeS004G037082P08AtanReduced : Rat := ((3050036043613883965471 : Rat) / 7152583400850000000000)
def q11EdgeS004G037082P08AtanRatio : Rat := ((-1052511313622232069058 : Rat) / 17355202845313883965471)
def q11EdgeS004G037082P08AtanDown : Rat := ((-66680201783 : Rat) / 1099511627776)
def q11EdgeS004G037082P08AtanUp : Rat := ((-33340100891 : Rat) / 549755813888)
def q11EdgeS004G037082P08AtanIndex : Nat := 2
theorem q11EdgeS004G037082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G037082P08AtanArgument = q11EdgeS004G037082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS004G037082P08AtanArgument = N3.frac (3050036043613883965471) (7152583400850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (7152583400850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7152583400849999999999 rfl
  have hInt5 : (0 : Int) * 7152583400850000000000 ≤ (3050036043613883965471 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3050036043613883965471 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G037082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G037082P08AtanMagnitude = N3.frac (3050036043613883965471) (7152583400850000000000) := rfl
  have hInt8 : (7152583400850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7152583400850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3050036043613883965471 : Int) * 7152583400850000000000 = (3050036043613883965471 : Int) * 7152583400850000000000 := rfl
  have hBridge11 : q11EdgeS004G037082P08AtanArgument = q11EdgeS004G037082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G037082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS004G037082P08AtanMagnitude = q11EdgeS004G037082P08AtanReduced := by
  have hBridge1 : q11EdgeS004G037082P08AtanMagnitude = N3.frac (3050036043613883965471) (7152583400850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (7152583400850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7152583400849999999999 rfl
  have hInt4 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt5 : (3050036043613883965471 : Int) * 1 ≤ (1 : Int) * 7152583400850000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4102547357236116034529 rfl
  have hBridge6 : q11EdgeS004G037082P08AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G037082P08AtanReduced = N3.frac (3050036043613883965471) (7152583400850000000000) := rfl
  have hInt8 : (7152583400850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7152583400850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3050036043613883965471 : Int) * 7152583400850000000000 = (3050036043613883965471 : Int) * 7152583400850000000000 := rfl
  have hBridge11 : q11EdgeS004G037082P08AtanMagnitude = q11EdgeS004G037082P08AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G037082P08AtanIndex_exact : atIdx q11EdgeS004G037082P08AtanReduced = q11EdgeS004G037082P08AtanIndex := by
  have hBridge1 : q11EdgeS004G037082P08AtanReduced = N3.frac (3050036043613883965471) (7152583400850000000000) := rfl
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
  have hInt12 : (1 : Int) * 7152583400850000000000 ≤ (3050036043613883965471 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17247704948061071723768 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G037082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (7152583400850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7152583400849999999999 rfl
  have hInt24 : (3 : Int) * 7152583400850000000000 ≤ (3050036043613883965471 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2942538146361071723768 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G037082P08AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (7152583400850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7152583400849999999999 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (3050036043613883965471 : Int) * 8 < (5 : Int) * 7152583400850000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11362628655338928276231 rfl
  have hBridge37 : q11EdgeS004G037082P08AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G037082P08AtanIndex]
theorem q11EdgeS004G037082P08AtanRatio_exact : (q11EdgeS004G037082P08AtanReduced - (q11EdgeS004G037082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS004G037082P08AtanReduced * ((q11EdgeS004G037082P08AtanIndex : Rat) / 4)) = q11EdgeS004G037082P08AtanRatio := by
  have hBridge1 : q11EdgeS004G037082P08AtanReduced = N3.frac (3050036043613883965471) (7152583400850000000000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G037082P08AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G037082P08AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G037082P08AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G037082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (7152583400850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7152583400850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3050036043613883965471 : Int) * 2 - (1 : Int) * 7152583400850000000000) * (7152583400850000000000 : Int) = (-526255656811116034529 : Int) * 7152583400850000000000 * 2 := rfl
  have hBridge16 : (q11EdgeS004G037082P08AtanReduced - ((q11EdgeS004G037082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (-526255656811116034529) (7152583400850000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (7152583400850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14305166801700000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3050036043613883965471 : Int) * (1 : Int) * (14305166801700000000000 : Int) = (3050036043613883965471 : Int) * 7152583400850000000000 * 2 := rfl
  have hBridge22 : (q11EdgeS004G037082P08AtanReduced * ((q11EdgeS004G037082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (3050036043613883965471) (14305166801700000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (14305166801700000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14305166801700000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 14305166801700000000000 + (3050036043613883965471 : Int) * 1) * (14305166801700000000000 : Int) = (17355202845313883965471 : Int) * 1 * 14305166801700000000000 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G037082P08AtanReduced * ((q11EdgeS004G037082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (17355202845313883965471) (14305166801700000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (7152583400850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (14305166801700000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17355202845313883965471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17355202845313883965471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-526255656811116034529 : Int) * 14305166801700000000000 * (17355202845313883965471 : Int) = (-1052511313622232069058 : Int) * 7152583400850000000000 * (17355202845313883965471 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G037082P08AtanReduced - ((q11EdgeS004G037082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G037082P08AtanReduced * ((q11EdgeS004G037082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-1052511313622232069058) (17355202845313883965471) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G037082P08AtanRatio = N3.frac (-1052511313622232069058) (17355202845313883965471) := rfl
  have hInt35 : (17355202845313883965471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (17355202845313883965471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-1052511313622232069058 : Int) * 17355202845313883965471 = (-1052511313622232069058 : Int) * 17355202845313883965471 := rfl
  have hBridge38 : ((q11EdgeS004G037082P08AtanReduced - ((q11EdgeS004G037082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G037082P08AtanReduced * ((q11EdgeS004G037082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G037082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G037082P08AtanDown_exact : rdn q11EdgeS004G037082P08AtanRatio = q11EdgeS004G037082P08AtanDown := by
  have hBridge1 : q11EdgeS004G037082P08AtanRatio = N3.frac (-1052511313622232069058) (17355202845313883965471) := rfl
  have hInt2 : 0 < (17355202845313883965471 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-66680201783 : Int) * 17355202845313883965471 ≤ (-1052511313622232069058 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16989093796664461679785 rfl
  have hInt4 : (-1052511313622232069058 : Int) * 1099511627776 < ((-66680201783 : Int)+1) * 17355202845313883965471 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 366109048649422285685 rfl
  have hBridge5 : (rdn q11EdgeS004G037082P08AtanRatio) = N3.frac (-66680201783) 1099511627776 := root129_rdn_cert (-66680201783 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G037082P08AtanDown = N3.frac (-66680201783) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-66680201783 : Int) * 1099511627776 = (-66680201783 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G037082P08AtanRatio) = q11EdgeS004G037082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G037082P08AtanUp_exact : rup q11EdgeS004G037082P08AtanRatio = q11EdgeS004G037082P08AtanUp := by
  have hBridge1 : q11EdgeS004G037082P08AtanRatio = N3.frac (-1052511313622232069058) (17355202845313883965471) := rfl
  have hInt2 : 0 < (17355202845313883965471 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-66680201782 : Int)-1) * 17355202845313883965471 < (-1052511313622232069058 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16989093796664461679784 rfl
  have hInt4 : (-1052511313622232069058 : Int) * 1099511627776 ≤ (-66680201782 : Int) * 17355202845313883965471 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 366109048649422285686 rfl
  have hBridge5 : (rup q11EdgeS004G037082P08AtanRatio) = N3.frac (-66680201782) 1099511627776 := root129_rup_cert (-66680201782 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G037082P08AtanUp = N3.frac (-33340100891) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-66680201782 : Int) * 549755813888 = (-33340100891 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G037082P08AtanRatio) = q11EdgeS004G037082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G037082P08AtanH0 : Rat := ((8936550783812500705492623164294305010885258318979474861629416008238005856759108702091162146290634261387118237391265456156693 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS004G037082P08AtanH1 : Rat := ((2461635188665730104135043559562853782466592407268566489621103687575026000408779691215043289624028923 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G037082P08AtanH2 : Rat := ((1221217580158344892591488348310813637035713585901270179579037617894798253813 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G037082P08AtanH3 : Rat := ((144276018260619966453406117908572672626546911727519 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G037082P08AtanH4 : Rat := ((13258167771972526554356135 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G037082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G037082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G037082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G037082P08AtanP1 : Rat := ((4446249309821596379089 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G037082P08AtanP2 : Rat := ((19769132925089022147277757209134155796469921 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G037082P08AtanP3 : Rat := ((87898493623948461514801695901369641699726219404749076941901881969 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G037082P08AtanP4 : Rat := ((390818616609838836950613743269206242891427078213792339936896086396547456867845057746241 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G037082P08AtanP5 : Rat := ((1737677004366927011680245724227082968220713903046713478934255912056571861421421692676862048236064716600754449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G037082P08AtanP6 : Rat := ((7726145181359308342950815153837309303431763960787063800142201804924732343784010619532272993659794621626900128406776544744007316961 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G037082P08AtanH6_exact : hsum (-q11EdgeS004G037082P08AtanDown ^ 2) 6 0 = q11EdgeS004G037082P08AtanH6 := by
  have hBridge1 : q11EdgeS004G037082P08AtanDown = N3.frac (-66680201783) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-66680201783 : Int) * (-66680201783 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4446249309821596379089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G037082P08AtanDown * q11EdgeS004G037082P08AtanDown) = N3.frac (4446249309821596379089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P08AtanDown ^ 2) = (q11EdgeS004G037082P08AtanDown * q11EdgeS004G037082P08AtanDown) := pow_two q11EdgeS004G037082P08AtanDown
  have hBridge8 : (q11EdgeS004G037082P08AtanDown ^ 2) = N3.frac (4446249309821596379089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G037082P08AtanDown ^ 2)) = N3.frac (-4446249309821596379089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4446249309821596379089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G037082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G037082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G037082P08AtanH5_exact : hsum (-q11EdgeS004G037082P08AtanDown ^ 2) 5 1 = q11EdgeS004G037082P08AtanH5 := by
  have hBridge1 : q11EdgeS004G037082P08AtanDown = N3.frac (-66680201783) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-66680201783 : Int) * (-66680201783 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4446249309821596379089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G037082P08AtanDown * q11EdgeS004G037082P08AtanDown) = N3.frac (4446249309821596379089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P08AtanDown ^ 2) = (q11EdgeS004G037082P08AtanDown * q11EdgeS004G037082P08AtanDown) := pow_two q11EdgeS004G037082P08AtanDown
  have hBridge8 : (q11EdgeS004G037082P08AtanDown ^ 2) = N3.frac (4446249309821596379089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G037082P08AtanDown ^ 2)) = N3.frac (-4446249309821596379089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4446249309821596379089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G037082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G037082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4446249309821596379089 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G037082P08AtanDown ^ 2)) * q11EdgeS004G037082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G037082P08AtanDown ^ 2)) * q11EdgeS004G037082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G037082P08AtanDown ^ 2)) * q11EdgeS004G037082P08AtanH6)) = q11EdgeS004G037082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G037082P08AtanDown ^ 2) 5 0 q11EdgeS004G037082P08AtanH6 q11EdgeS004G037082P08AtanH5 q11EdgeS004G037082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c6f26e4ae5ecbacc : q11EdgeS004G037082P08AtanH4 = N3.frac (13258167771972526554356135) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G037082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082P08AtanH4_exact : hsum (-q11EdgeS004G037082P08AtanDown ^ 2) 4 2 = q11EdgeS004G037082P08AtanH4 := by
  have hBridge1 : q11EdgeS004G037082P08AtanDown = N3.frac (-66680201783) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-66680201783 : Int) * (-66680201783 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4446249309821596379089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G037082P08AtanDown * q11EdgeS004G037082P08AtanDown) = N3.frac (4446249309821596379089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P08AtanDown ^ 2) = (q11EdgeS004G037082P08AtanDown * q11EdgeS004G037082P08AtanDown) := pow_two q11EdgeS004G037082P08AtanDown
  have hBridge8 : (q11EdgeS004G037082P08AtanDown ^ 2) = N3.frac (4446249309821596379089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G037082P08AtanDown ^ 2)) = N3.frac (-4446249309821596379089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4446249309821596379089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G037082P08AtanH4 = N3.frac (13258167771972526554356135) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c6f26e4ae5ecbacc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G037082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4446249309821596379089 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-4446249309821596379089 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G037082P08AtanDown ^ 2)) * q11EdgeS004G037082P08AtanH5) = N3.frac (-4446249309821596379089) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-4446249309821596379089 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13258167771972526554356135 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G037082P08AtanDown ^ 2)) * q11EdgeS004G037082P08AtanH5)) = N3.frac (13258167771972526554356135) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13258167771972526554356135 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13258167771972526554356135 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G037082P08AtanDown ^ 2)) * q11EdgeS004G037082P08AtanH5)) = q11EdgeS004G037082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G037082P08AtanDown ^ 2) 4 1 q11EdgeS004G037082P08AtanH5 q11EdgeS004G037082P08AtanH4 q11EdgeS004G037082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_65c610970803460e : q11EdgeS004G037082P08AtanH3 = N3.frac (144276018260619966453406117908572672626546911727519) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G037082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082P08AtanH3_exact : hsum (-q11EdgeS004G037082P08AtanDown ^ 2) 3 3 = q11EdgeS004G037082P08AtanH3 := by
  have hBridge1 : q11EdgeS004G037082P08AtanDown = N3.frac (-66680201783) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-66680201783 : Int) * (-66680201783 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4446249309821596379089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G037082P08AtanDown * q11EdgeS004G037082P08AtanDown) = N3.frac (4446249309821596379089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P08AtanDown ^ 2) = (q11EdgeS004G037082P08AtanDown * q11EdgeS004G037082P08AtanDown) := pow_two q11EdgeS004G037082P08AtanDown
  have hBridge8 : (q11EdgeS004G037082P08AtanDown ^ 2) = N3.frac (4446249309821596379089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G037082P08AtanDown ^ 2)) = N3.frac (-4446249309821596379089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4446249309821596379089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G037082P08AtanH3 = N3.frac (144276018260619966453406117908572672626546911727519) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_65c610970803460e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G037082P08AtanH4 = N3.frac (13258167771972526554356135) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c6f26e4ae5ecbacc
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4446249309821596379089 : Int) * (13258167771972526554356135 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-58949119305631778394097218619906617055772861015 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G037082P08AtanDown ^ 2)) * q11EdgeS004G037082P08AtanH4) = N3.frac (-58949119305631778394097218619906617055772861015) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-58949119305631778394097218619906617055772861015 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144276018260619966453406117908572672626546911727519 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G037082P08AtanDown ^ 2)) * q11EdgeS004G037082P08AtanH4)) = N3.frac (144276018260619966453406117908572672626546911727519) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144276018260619966453406117908572672626546911727519 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144276018260619966453406117908572672626546911727519 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G037082P08AtanDown ^ 2)) * q11EdgeS004G037082P08AtanH4)) = q11EdgeS004G037082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G037082P08AtanDown ^ 2) 3 2 q11EdgeS004G037082P08AtanH4 q11EdgeS004G037082P08AtanH3 q11EdgeS004G037082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a4ced6f81ce0a6b2 : q11EdgeS004G037082P08AtanH2 = N3.frac (1221217580158344892591488348310813637035713585901270179579037617894798253813) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G037082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082P08AtanH2_exact : hsum (-q11EdgeS004G037082P08AtanDown ^ 2) 2 4 = q11EdgeS004G037082P08AtanH2 := by
  have hBridge1 : q11EdgeS004G037082P08AtanDown = N3.frac (-66680201783) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-66680201783 : Int) * (-66680201783 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4446249309821596379089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G037082P08AtanDown * q11EdgeS004G037082P08AtanDown) = N3.frac (4446249309821596379089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P08AtanDown ^ 2) = (q11EdgeS004G037082P08AtanDown * q11EdgeS004G037082P08AtanDown) := pow_two q11EdgeS004G037082P08AtanDown
  have hBridge8 : (q11EdgeS004G037082P08AtanDown ^ 2) = N3.frac (4446249309821596379089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G037082P08AtanDown ^ 2)) = N3.frac (-4446249309821596379089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4446249309821596379089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G037082P08AtanH2 = N3.frac (1221217580158344892591488348310813637035713585901270179579037617894798253813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a4ced6f81ce0a6b2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G037082P08AtanH3 = N3.frac (144276018260619966453406117908572672626546911727519) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_65c610970803460e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-4446249309821596379089 : Int) * (144276018260619966453406117908572672626546911727519 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-641487146615089561947363940805778886546550926706751679847095920197450191 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G037082P08AtanDown ^ 2)) * q11EdgeS004G037082P08AtanH3) = N3.frac (-641487146615089561947363940805778886546550926706751679847095920197450191) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-641487146615089561947363940805778886546550926706751679847095920197450191 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1221217580158344892591488348310813637035713585901270179579037617894798253813 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G037082P08AtanDown ^ 2)) * q11EdgeS004G037082P08AtanH3)) = N3.frac (1221217580158344892591488348310813637035713585901270179579037617894798253813) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1221217580158344892591488348310813637035713585901270179579037617894798253813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1221217580158344892591488348310813637035713585901270179579037617894798253813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G037082P08AtanDown ^ 2)) * q11EdgeS004G037082P08AtanH3)) = q11EdgeS004G037082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G037082P08AtanDown ^ 2) 2 3 q11EdgeS004G037082P08AtanH3 q11EdgeS004G037082P08AtanH2 q11EdgeS004G037082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d126a89dca95a6c7 : q11EdgeS004G037082P08AtanH1 = N3.frac (2461635188665730104135043559562853782466592407268566489621103687575026000408779691215043289624028923) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G037082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082P08AtanH1_exact : hsum (-q11EdgeS004G037082P08AtanDown ^ 2) 1 5 = q11EdgeS004G037082P08AtanH1 := by
  have hBridge1 : q11EdgeS004G037082P08AtanDown = N3.frac (-66680201783) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-66680201783 : Int) * (-66680201783 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4446249309821596379089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G037082P08AtanDown * q11EdgeS004G037082P08AtanDown) = N3.frac (4446249309821596379089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P08AtanDown ^ 2) = (q11EdgeS004G037082P08AtanDown * q11EdgeS004G037082P08AtanDown) := pow_two q11EdgeS004G037082P08AtanDown
  have hBridge8 : (q11EdgeS004G037082P08AtanDown ^ 2) = N3.frac (4446249309821596379089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G037082P08AtanDown ^ 2)) = N3.frac (-4446249309821596379089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4446249309821596379089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G037082P08AtanH1 = N3.frac (2461635188665730104135043559562853782466592407268566489621103687575026000408779691215043289624028923) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d126a89dca95a6c7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G037082P08AtanH2 = N3.frac (1221217580158344892591488348310813637035713585901270179579037617894798253813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a4ced6f81ce0a6b2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4446249309821596379089 : Int) * (1221217580158344892591488348310813637035713585901270179579037617894798253813 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-5429837822921041031206511062978909899531316053367459667729369459637782867860144061477920787716357 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G037082P08AtanDown ^ 2)) * q11EdgeS004G037082P08AtanH2) = N3.frac (-5429837822921041031206511062978909899531316053367459667729369459637782867860144061477920787716357) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-5429837822921041031206511062978909899531316053367459667729369459637782867860144061477920787716357 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2461635188665730104135043559562853782466592407268566489621103687575026000408779691215043289624028923 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G037082P08AtanDown ^ 2)) * q11EdgeS004G037082P08AtanH2)) = N3.frac (2461635188665730104135043559562853782466592407268566489621103687575026000408779691215043289624028923) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2461635188665730104135043559562853782466592407268566489621103687575026000408779691215043289624028923 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2461635188665730104135043559562853782466592407268566489621103687575026000408779691215043289624028923 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G037082P08AtanDown ^ 2)) * q11EdgeS004G037082P08AtanH2)) = q11EdgeS004G037082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G037082P08AtanDown ^ 2) 1 4 q11EdgeS004G037082P08AtanH2 q11EdgeS004G037082P08AtanH1 q11EdgeS004G037082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_cba3f3256f4dd5ec : q11EdgeS004G037082P08AtanH0 = N3.frac (8936550783812500705492623164294305010885258318979474861629416008238005856759108702091162146290634261387118237391265456156693) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G037082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082P08AtanH0_exact : hsum (-q11EdgeS004G037082P08AtanDown ^ 2) 0 6 = q11EdgeS004G037082P08AtanH0 := by
  have hBridge1 : q11EdgeS004G037082P08AtanDown = N3.frac (-66680201783) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-66680201783 : Int) * (-66680201783 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4446249309821596379089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G037082P08AtanDown * q11EdgeS004G037082P08AtanDown) = N3.frac (4446249309821596379089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P08AtanDown ^ 2) = (q11EdgeS004G037082P08AtanDown * q11EdgeS004G037082P08AtanDown) := pow_two q11EdgeS004G037082P08AtanDown
  have hBridge8 : (q11EdgeS004G037082P08AtanDown ^ 2) = N3.frac (4446249309821596379089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G037082P08AtanDown ^ 2)) = N3.frac (-4446249309821596379089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4446249309821596379089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G037082P08AtanH0 = N3.frac (8936550783812500705492623164294305010885258318979474861629416008238005856759108702091162146290634261387118237391265456156693) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cba3f3256f4dd5ec
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G037082P08AtanH1 = N3.frac (2461635188665730104135043559562853782466592407268566489621103687575026000408779691215043289624028923) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d126a89dca95a6c7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4446249309821596379089 : Int) * (2461635188665730104135043559562853782466592407268566489621103687575026000408779691215043289624028923 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-10945043758637557665136766696131133667172253173784610328818662175338153529246037300559002825043324538286253494304608391147 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G037082P08AtanDown ^ 2)) * q11EdgeS004G037082P08AtanH1) = N3.frac (-10945043758637557665136766696131133667172253173784610328818662175338153529246037300559002825043324538286253494304608391147) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-10945043758637557665136766696131133667172253173784610328818662175338153529246037300559002825043324538286253494304608391147 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8936550783812500705492623164294305010885258318979474861629416008238005856759108702091162146290634261387118237391265456156693 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G037082P08AtanDown ^ 2)) * q11EdgeS004G037082P08AtanH1)) = N3.frac (8936550783812500705492623164294305010885258318979474861629416008238005856759108702091162146290634261387118237391265456156693) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8936550783812500705492623164294305010885258318979474861629416008238005856759108702091162146290634261387118237391265456156693 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8936550783812500705492623164294305010885258318979474861629416008238005856759108702091162146290634261387118237391265456156693 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G037082P08AtanDown ^ 2)) * q11EdgeS004G037082P08AtanH1)) = q11EdgeS004G037082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G037082P08AtanDown ^ 2) 0 5 q11EdgeS004G037082P08AtanH1 q11EdgeS004G037082P08AtanH0 q11EdgeS004G037082P08AtanH1_exact hBridge33
theorem q11EdgeS004G037082P08AtanP0_exact : (q11EdgeS004G037082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G037082P08AtanP0 := by
  have hBridge1 : q11EdgeS004G037082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G037082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_287a3d69ececc140 : q11EdgeS004G037082P08AtanP1 = N3.frac (4446249309821596379089) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G037082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082P08AtanP1_exact : (q11EdgeS004G037082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G037082P08AtanP1 := by
  have hBridge1 : q11EdgeS004G037082P08AtanP1 = N3.frac (4446249309821596379089) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_287a3d69ececc140
  have hBridge2 : q11EdgeS004G037082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G037082P08AtanDown = N3.frac (-66680201783) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-66680201783 : Int) * (-66680201783 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4446249309821596379089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G037082P08AtanDown * q11EdgeS004G037082P08AtanDown) = N3.frac (4446249309821596379089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082P08AtanDown ^ 2) = (q11EdgeS004G037082P08AtanDown * q11EdgeS004G037082P08AtanDown) := pow_two q11EdgeS004G037082P08AtanDown
  have hBridge10 : (q11EdgeS004G037082P08AtanDown ^ 2) = N3.frac (4446249309821596379089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4446249309821596379089 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4446249309821596379089 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G037082P08AtanP0 * (q11EdgeS004G037082P08AtanDown ^ 2)) = N3.frac (4446249309821596379089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4446249309821596379089 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (4446249309821596379089 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G037082P08AtanP0 * (q11EdgeS004G037082P08AtanDown ^ 2)) = q11EdgeS004G037082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082P08AtanDown ^ 2) 0 q11EdgeS004G037082P08AtanP0 q11EdgeS004G037082P08AtanP1 q11EdgeS004G037082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ccb06ababe0a2594 : q11EdgeS004G037082P08AtanP2 = N3.frac (19769132925089022147277757209134155796469921) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G037082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082P08AtanP2_exact : (q11EdgeS004G037082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G037082P08AtanP2 := by
  have hBridge1 : q11EdgeS004G037082P08AtanP2 = N3.frac (19769132925089022147277757209134155796469921) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ccb06ababe0a2594
  have hBridge2 : q11EdgeS004G037082P08AtanP1 = N3.frac (4446249309821596379089) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_287a3d69ececc140
  have hBridge3 : q11EdgeS004G037082P08AtanDown = N3.frac (-66680201783) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-66680201783 : Int) * (-66680201783 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4446249309821596379089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G037082P08AtanDown * q11EdgeS004G037082P08AtanDown) = N3.frac (4446249309821596379089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082P08AtanDown ^ 2) = (q11EdgeS004G037082P08AtanDown * q11EdgeS004G037082P08AtanDown) := pow_two q11EdgeS004G037082P08AtanDown
  have hBridge10 : (q11EdgeS004G037082P08AtanDown ^ 2) = N3.frac (4446249309821596379089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4446249309821596379089 : Int) * (4446249309821596379089 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (19769132925089022147277757209134155796469921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G037082P08AtanP1 * (q11EdgeS004G037082P08AtanDown ^ 2)) = N3.frac (19769132925089022147277757209134155796469921) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19769132925089022147277757209134155796469921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (19769132925089022147277757209134155796469921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G037082P08AtanP1 * (q11EdgeS004G037082P08AtanDown ^ 2)) = q11EdgeS004G037082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082P08AtanDown ^ 2) 1 q11EdgeS004G037082P08AtanP1 q11EdgeS004G037082P08AtanP2 q11EdgeS004G037082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_92eddea0c4712130 : q11EdgeS004G037082P08AtanP3 = N3.frac (87898493623948461514801695901369641699726219404749076941901881969) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G037082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082P08AtanP3_exact : (q11EdgeS004G037082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G037082P08AtanP3 := by
  have hBridge1 : q11EdgeS004G037082P08AtanP3 = N3.frac (87898493623948461514801695901369641699726219404749076941901881969) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_92eddea0c4712130
  have hBridge2 : q11EdgeS004G037082P08AtanP2 = N3.frac (19769132925089022147277757209134155796469921) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ccb06ababe0a2594
  have hBridge3 : q11EdgeS004G037082P08AtanDown = N3.frac (-66680201783) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-66680201783 : Int) * (-66680201783 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4446249309821596379089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G037082P08AtanDown * q11EdgeS004G037082P08AtanDown) = N3.frac (4446249309821596379089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082P08AtanDown ^ 2) = (q11EdgeS004G037082P08AtanDown * q11EdgeS004G037082P08AtanDown) := pow_two q11EdgeS004G037082P08AtanDown
  have hBridge10 : (q11EdgeS004G037082P08AtanDown ^ 2) = N3.frac (4446249309821596379089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (19769132925089022147277757209134155796469921 : Int) * (4446249309821596379089 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (87898493623948461514801695901369641699726219404749076941901881969 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G037082P08AtanP2 * (q11EdgeS004G037082P08AtanDown ^ 2)) = N3.frac (87898493623948461514801695901369641699726219404749076941901881969) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (87898493623948461514801695901369641699726219404749076941901881969 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (87898493623948461514801695901369641699726219404749076941901881969 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G037082P08AtanP2 * (q11EdgeS004G037082P08AtanDown ^ 2)) = q11EdgeS004G037082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082P08AtanDown ^ 2) 2 q11EdgeS004G037082P08AtanP2 q11EdgeS004G037082P08AtanP3 q11EdgeS004G037082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_489ccf4d79c66f2a : q11EdgeS004G037082P08AtanP4 = N3.frac (390818616609838836950613743269206242891427078213792339936896086396547456867845057746241) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G037082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082P08AtanP4_exact : (q11EdgeS004G037082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G037082P08AtanP4 := by
  have hBridge1 : q11EdgeS004G037082P08AtanP4 = N3.frac (390818616609838836950613743269206242891427078213792339936896086396547456867845057746241) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_489ccf4d79c66f2a
  have hBridge2 : q11EdgeS004G037082P08AtanP3 = N3.frac (87898493623948461514801695901369641699726219404749076941901881969) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_92eddea0c4712130
  have hBridge3 : q11EdgeS004G037082P08AtanDown = N3.frac (-66680201783) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-66680201783 : Int) * (-66680201783 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4446249309821596379089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G037082P08AtanDown * q11EdgeS004G037082P08AtanDown) = N3.frac (4446249309821596379089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082P08AtanDown ^ 2) = (q11EdgeS004G037082P08AtanDown * q11EdgeS004G037082P08AtanDown) := pow_two q11EdgeS004G037082P08AtanDown
  have hBridge10 : (q11EdgeS004G037082P08AtanDown ^ 2) = N3.frac (4446249309821596379089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (87898493623948461514801695901369641699726219404749076941901881969 : Int) * (4446249309821596379089 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (390818616609838836950613743269206242891427078213792339936896086396547456867845057746241 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G037082P08AtanP3 * (q11EdgeS004G037082P08AtanDown ^ 2)) = N3.frac (390818616609838836950613743269206242891427078213792339936896086396547456867845057746241) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (390818616609838836950613743269206242891427078213792339936896086396547456867845057746241 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (390818616609838836950613743269206242891427078213792339936896086396547456867845057746241 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G037082P08AtanP3 * (q11EdgeS004G037082P08AtanDown ^ 2)) = q11EdgeS004G037082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082P08AtanDown ^ 2) 3 q11EdgeS004G037082P08AtanP3 q11EdgeS004G037082P08AtanP4 q11EdgeS004G037082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f7414e140c96a4be : q11EdgeS004G037082P08AtanP5 = N3.frac (1737677004366927011680245724227082968220713903046713478934255912056571861421421692676862048236064716600754449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G037082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082P08AtanP5_exact : (q11EdgeS004G037082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G037082P08AtanP5 := by
  have hBridge1 : q11EdgeS004G037082P08AtanP5 = N3.frac (1737677004366927011680245724227082968220713903046713478934255912056571861421421692676862048236064716600754449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f7414e140c96a4be
  have hBridge2 : q11EdgeS004G037082P08AtanP4 = N3.frac (390818616609838836950613743269206242891427078213792339936896086396547456867845057746241) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_489ccf4d79c66f2a
  have hBridge3 : q11EdgeS004G037082P08AtanDown = N3.frac (-66680201783) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-66680201783 : Int) * (-66680201783 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4446249309821596379089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G037082P08AtanDown * q11EdgeS004G037082P08AtanDown) = N3.frac (4446249309821596379089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082P08AtanDown ^ 2) = (q11EdgeS004G037082P08AtanDown * q11EdgeS004G037082P08AtanDown) := pow_two q11EdgeS004G037082P08AtanDown
  have hBridge10 : (q11EdgeS004G037082P08AtanDown ^ 2) = N3.frac (4446249309821596379089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (390818616609838836950613743269206242891427078213792339936896086396547456867845057746241 : Int) * (4446249309821596379089 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1737677004366927011680245724227082968220713903046713478934255912056571861421421692676862048236064716600754449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G037082P08AtanP4 * (q11EdgeS004G037082P08AtanDown ^ 2)) = N3.frac (1737677004366927011680245724227082968220713903046713478934255912056571861421421692676862048236064716600754449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1737677004366927011680245724227082968220713903046713478934255912056571861421421692676862048236064716600754449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1737677004366927011680245724227082968220713903046713478934255912056571861421421692676862048236064716600754449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G037082P08AtanP4 * (q11EdgeS004G037082P08AtanDown ^ 2)) = q11EdgeS004G037082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082P08AtanDown ^ 2) 4 q11EdgeS004G037082P08AtanP4 q11EdgeS004G037082P08AtanP5 q11EdgeS004G037082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a25ea84cfe60d3f5 : q11EdgeS004G037082P08AtanP6 = N3.frac (7726145181359308342950815153837309303431763960787063800142201804924732343784010619532272993659794621626900128406776544744007316961) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G037082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082P08AtanP6_exact : (q11EdgeS004G037082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G037082P08AtanP6 := by
  have hBridge1 : q11EdgeS004G037082P08AtanP6 = N3.frac (7726145181359308342950815153837309303431763960787063800142201804924732343784010619532272993659794621626900128406776544744007316961) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a25ea84cfe60d3f5
  have hBridge2 : q11EdgeS004G037082P08AtanP5 = N3.frac (1737677004366927011680245724227082968220713903046713478934255912056571861421421692676862048236064716600754449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f7414e140c96a4be
  have hBridge3 : q11EdgeS004G037082P08AtanDown = N3.frac (-66680201783) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-66680201783 : Int) * (-66680201783 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4446249309821596379089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G037082P08AtanDown * q11EdgeS004G037082P08AtanDown) = N3.frac (4446249309821596379089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082P08AtanDown ^ 2) = (q11EdgeS004G037082P08AtanDown * q11EdgeS004G037082P08AtanDown) := pow_two q11EdgeS004G037082P08AtanDown
  have hBridge10 : (q11EdgeS004G037082P08AtanDown ^ 2) = N3.frac (4446249309821596379089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1737677004366927011680245724227082968220713903046713478934255912056571861421421692676862048236064716600754449 : Int) * (4446249309821596379089 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (7726145181359308342950815153837309303431763960787063800142201804924732343784010619532272993659794621626900128406776544744007316961 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G037082P08AtanP5 * (q11EdgeS004G037082P08AtanDown ^ 2)) = N3.frac (7726145181359308342950815153837309303431763960787063800142201804924732343784010619532272993659794621626900128406776544744007316961) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7726145181359308342950815153837309303431763960787063800142201804924732343784010619532272993659794621626900128406776544744007316961 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (7726145181359308342950815153837309303431763960787063800142201804924732343784010619532272993659794621626900128406776544744007316961 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G037082P08AtanP5 * (q11EdgeS004G037082P08AtanDown ^ 2)) = q11EdgeS004G037082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082P08AtanDown ^ 2) 5 q11EdgeS004G037082P08AtanP5 q11EdgeS004G037082P08AtanP6 q11EdgeS004G037082P08AtanP5_exact hBridge19
def q11EdgeS004G037082P08AtanSeries : QI := ⟨((-720388027071226803667419614074838514012618260092683430155008078616328719855751581405103399202585299923514602802466004922272236515907847745583817748792367451659 : Rat) / (3465 * 2 ^ 520)), ((-720388027060409670309515200554851510719020299744235324603793702118802828008555276578128775272285948166572388946648418511362287224450563949469214096646525350389 : Rat) / (3465 * 2 ^ 520))⟩
def q11EdgeS004G037082P08AtanShifted : QI := ⟨((457181400060050971922856105040430573565911431632111570087916787952390766086159135881728314882154700399063356969145260489098299897293549248384961489576396186035444999814716901 : Rat) / (330448150634765625 * 2 ^ 520)), ((91436280012216514830009561680887385858522330414458977441124115211385444028178715389885045481762662165140669525261843930312643132819897295940571046548766007582823033624105887 : Rat) / (66089630126953125 * 2 ^ 520))⟩
def q11EdgeS004G037082P08AtanPositive : QI := ⟨((457181400060050971922856105040430573565911431632111570087916787952390766086159135881728314882154700399063356969145260489098299897293549248384961489576396186035444999814716901 : Rat) / (330448150634765625 * 2 ^ 520)), ((91436280012216514830009561680887385858522330414458977441124115211385444028178715389885045481762662165140669525261843930312643132819897295940571046548766007582823033624105887 : Rat) / (66089630126953125 * 2 ^ 520))⟩
def q11EdgeS004G037082P08AtanValue : QI := ⟨((443187302205 : Rat) / 1099511627776), ((443187302207 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_964cd645456e3ce4 : q11EdgeS004G037082P08AtanSeries.lo = N3.frac (-720388027071226803667419614074838514012618260092683430155008078616328719855751581405103399202585299923514602802466004922272236515907847745583817748792367451659) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G037082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c5d6ae63c2e559dc : q11EdgeS004G037082P08AtanSeries.hi = N3.frac (-720388027060409670309515200554851510719020299744235324603793702118802828008555276578128775272285948166572388946648418511362287224450563949469214096646525350389) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G037082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082P08AtanSeries_exact : atser q11EdgeS004G037082P08AtanRatio = q11EdgeS004G037082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G037082P08AtanRatio q11EdgeS004G037082P08AtanDown q11EdgeS004G037082P08AtanUp q11EdgeS004G037082P08AtanH0 q11EdgeS004G037082P08AtanP6 q11EdgeS004G037082P08AtanSeries
    q11EdgeS004G037082P08AtanDown_exact q11EdgeS004G037082P08AtanUp_exact q11EdgeS004G037082P08AtanH0_exact q11EdgeS004G037082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G037082P08AtanDown = N3.frac (-66680201783) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G037082P08AtanUp = N3.frac (-33340100891) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G037082P08AtanH0 = N3.frac (8936550783812500705492623164294305010885258318979474861629416008238005856759108702091162146290634261387118237391265456156693) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cba3f3256f4dd5ec
  have hBridge7 : q11EdgeS004G037082P08AtanP6 = N3.frac (7726145181359308342950815153837309303431763960787063800142201804924732343784010619532272993659794621626900128406776544744007316961) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a25ea84cfe60d3f5
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-66680201783 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 66680201782 rfl
  have hBridge11 : q11EdgeS004G037082P08AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-66680201783 : Int) * (8936550783812500705492623164294305010885258318979474861629416008238005856759108702091162146290634261387118237391265456156693 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-595891009508644357080077969013124218923577036169630762408825463597760620818233162678669925975630857512346209546128876138245828905983619 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G037082P08AtanDown * q11EdgeS004G037082P08AtanH0) = N3.frac (-595891009508644357080077969013124218923577036169630762408825463597760620818233162678669925975630857512346209546128876138245828905983619) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G037082P08AtanDown) = N3.frac (66680201783) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-66680201783) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (66680201783 : Int) * (7726145181359308342950815153837309303431763960787063800142201804924732343784010619532272993659794621626900128406776544744007316961 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (515180919697791810533275720102205971106613195276908713689576800446287955810784353879426804297876585024419836302952470308121935974987918341463 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G037082P08AtanDown) * q11EdgeS004G037082P08AtanP6) = N3.frac (515180919697791810533275720102205971106613195276908713689576800446287955810784353879426804297876585024419836302952470308121935974987918341463) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (515180919697791810533275720102205971106613195276908713689576800446287955810784353879426804297876585024419836302952470308121935974987918341463 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (39629301515214754656405824623246613162047168867454516437659753880483688908521873375340523407528968078801525869457882331393995074999070641651 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G037082P08AtanDown) * q11EdgeS004G037082P08AtanP6) / (13 : Rat)) = N3.frac (39629301515214754656405824623246613162047168867454516437659753880483688908521873375340523407528968078801525869457882331393995074999070641651) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt32 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt33 : ((-595891009508644357080077969013124218923577036169630762408825463597760620818233162678669925975630857512346209546128876138245828905983619 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (39629301515214754656405824623246613162047168867454516437659753880483688908521873375340523407528968078801525869457882331393995074999070641651 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (-720388027071226803667419614074838514012618260092683430155008078616328719855751581405103399202585299923514602802466004922272236515907847745583817748792367451659 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G037082P08AtanDown * q11EdgeS004G037082P08AtanH0) - (((-q11EdgeS004G037082P08AtanDown) * q11EdgeS004G037082P08AtanP6) / (13 : Rat))) = N3.frac (-720388027071226803667419614074838514012618260092683430155008078616328719855751581405103399202585299923514602802466004922272236515907847745583817748792367451659) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt37 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt38 : ((-595891009508644357080077969013124218923577036169630762408825463597760620818233162678669925975630857512346209546128876138245828905983619 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (39629301515214754656405824623246613162047168867454516437659753880483688908521873375340523407528968078801525869457882331393995074999070641651 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (-720388027071226529036360113636588745120253620993654217168127827156529806873657189653139263146002808813687388626717218827697961172783291185197948005232820810229 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G037082P08AtanDown * q11EdgeS004G037082P08AtanH0) + (((-q11EdgeS004G037082P08AtanDown) * q11EdgeS004G037082P08AtanP6) / (13 : Rat))) = N3.frac (-720388027071226529036360113636588745120253620993654217168127827156529806873657189653139263146002808813687388626717218827697961172783291185197948005232820810229) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-33340100891 : Int) * 1099511627776 - (-66680201783 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G037082P08AtanUp - q11EdgeS004G037082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt48 : ((-720388027071226529036360113636588745120253620993654217168127827156529806873657189653139263146002808813687388626717218827697961172783291185197948005232820810229 : Int) * 1099511627776 + (1 : Int) * ((3465 * 2 ^ 520 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (-720388027060409670309515200554851510719020299744235324603793702118802828008555276578128775272285948166572388946648418511362287224450563949469214096646525350389 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G037082P08AtanDown * q11EdgeS004G037082P08AtanH0) + (((-q11EdgeS004G037082P08AtanDown) * q11EdgeS004G037082P08AtanP6) / (13 : Rat))) + (q11EdgeS004G037082P08AtanUp - q11EdgeS004G037082P08AtanDown)) = N3.frac (-720388027060409670309515200554851510719020299744235324603793702118802828008555276578128775272285948166572388946648418511362287224450563949469214096646525350389) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G037082P08AtanSeries.lo = N3.frac (-720388027071226803667419614074838514012618260092683430155008078616328719855751581405103399202585299923514602802466004922272236515907847745583817748792367451659) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_964cd645456e3ce4
  have hBridge53 : q11EdgeS004G037082P08AtanSeries.hi = N3.frac (-720388027060409670309515200554851510719020299744235324603793702118802828008555276578128775272285948166572388946648418511362287224450563949469214096646525350389) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c5d6ae63c2e559dc
  have hInt54 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt55 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt56 : (-720388027071226803667419614074838514012618260092683430155008078616328719855751581405103399202585299923514602802466004922272236515907847745583817748792367451659 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (-720388027071226803667419614074838514012618260092683430155008078616328719855751581405103399202585299923514602802466004922272236515907847745583817748792367451659 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G037082P08AtanDown * q11EdgeS004G037082P08AtanH0) - (((-q11EdgeS004G037082P08AtanDown) * q11EdgeS004G037082P08AtanP6) / (13 : Rat))) = q11EdgeS004G037082P08AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt59 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt60 : (-720388027060409670309515200554851510719020299744235324603793702118802828008555276578128775272285948166572388946648418511362287224450563949469214096646525350389 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (-720388027060409670309515200554851510719020299744235324603793702118802828008555276578128775272285948166572388946648418511362287224450563949469214096646525350389 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G037082P08AtanDown * q11EdgeS004G037082P08AtanH0) + (((-q11EdgeS004G037082P08AtanDown) * q11EdgeS004G037082P08AtanP6) / (13 : Rat))) + (q11EdgeS004G037082P08AtanUp - q11EdgeS004G037082P08AtanDown)) = q11EdgeS004G037082P08AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_7d2a705aadf92a2d : q11EdgeS004G037082P08AtanShifted.lo = N3.frac (457181400060050971922856105040430573565911431632111570087916787952390766086159135881728314882154700399063356969145260489098299897293549248384961489576396186035444999814716901) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G037082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9054aa19017ac657 : q11EdgeS004G037082P08AtanShifted.hi = N3.frac (91436280012216514830009561680887385858522330414458977441124115211385444028178715389885045481762662165140669525261843930312643132819897295940571046548766007582823033624105887) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G037082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082P08AtanShifted_exact : atanS q11EdgeS004G037082P08AtanReduced = q11EdgeS004G037082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G037082P08AtanReduced q11EdgeS004G037082P08AtanRatio q11EdgeS004G037082P08AtanIndex q11EdgeS004G037082P08AtanSeries q11EdgeS004G037082P08AtanShifted
    q11EdgeS004G037082P08AtanIndex_exact q11EdgeS004G037082P08AtanRatio_exact q11EdgeS004G037082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G037082P08AtanSeries.lo = N3.frac (-720388027071226803667419614074838514012618260092683430155008078616328719855751581405103399202585299923514602802466004922272236515907847745583817748792367451659) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_964cd645456e3ce4
  have hBridge9 : q11EdgeS004G037082P08AtanSeries.hi = N3.frac (-720388027060409670309515200554851510719020299744235324603793702118802828008555276578128775272285948166572388946648418511362287224450563949469214096646525350389) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c5d6ae63c2e559dc
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt12 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt13 : ((463647609000806116214 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) + (-720388027071226803667419614074838514012618260092683430155008078616328719855751581405103399202585299923514602802466004922272236515907847745583817748792367451659 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (457181400060050971922856105040430573565911431632111570087916787952390766086159135881728314882154700399063356969145260489098299897293549248384961489576396186035444999814716901 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G037082P08AtanSeries.lo) = N3.frac (457181400060050971922856105040430573565911431632111570087916787952390766086159135881728314882154700399063356969145260489098299897293549248384961489576396186035444999814716901) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt17 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt18 : ((463647609000806116215 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) + (-720388027060409670309515200554851510719020299744235324603793702118802828008555276578128775272285948166572388946648418511362287224450563949469214096646525350389 : Int) * 1000000000000000000000) * (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) = (91436280012216514830009561680887385858522330414458977441124115211385444028178715389885045481762662165140669525261843930312643132819897295940571046548766007582823033624105887 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G037082P08AtanSeries.hi) = N3.frac (91436280012216514830009561680887385858522330414458977441124115211385444028178715389885045481762662165140669525261843930312643132819897295940571046548766007582823033624105887) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G037082P08AtanShifted.lo = N3.frac (457181400060050971922856105040430573565911431632111570087916787952390766086159135881728314882154700399063356969145260489098299897293549248384961489576396186035444999814716901) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7d2a705aadf92a2d
  have hBridge21 : q11EdgeS004G037082P08AtanShifted.hi = N3.frac (91436280012216514830009561680887385858522330414458977441124115211385444028178715389885045481762662165140669525261843930312643132819897295940571046548766007582823033624105887) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9054aa19017ac657
  have hInt22 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt23 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt24 : (457181400060050971922856105040430573565911431632111570087916787952390766086159135881728314882154700399063356969145260489098299897293549248384961489576396186035444999814716901 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (457181400060050971922856105040430573565911431632111570087916787952390766086159135881728314882154700399063356969145260489098299897293549248384961489576396186035444999814716901 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G037082P08AtanSeries.lo) = q11EdgeS004G037082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt27 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt28 : (91436280012216514830009561680887385858522330414458977441124115211385444028178715389885045481762662165140669525261843930312643132819897295940571046548766007582823033624105887 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) = (91436280012216514830009561680887385858522330414458977441124115211385444028178715389885045481762662165140669525261843930312643132819897295940571046548766007582823033624105887 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G037082P08AtanSeries.hi) = q11EdgeS004G037082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G037082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_3660219252ebae14 : q11EdgeS004G037082P08AtanPositive.lo = N3.frac (457181400060050971922856105040430573565911431632111570087916787952390766086159135881728314882154700399063356969145260489098299897293549248384961489576396186035444999814716901) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G037082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b339c4e0c35d31dd : q11EdgeS004G037082P08AtanPositive.hi = N3.frac (91436280012216514830009561680887385858522330414458977441124115211385444028178715389885045481762662165140669525261843930312643132819897295940571046548766007582823033624105887) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G037082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082P08AtanPositive_exact : atanP q11EdgeS004G037082P08AtanMagnitude = q11EdgeS004G037082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G037082P08AtanMagnitude q11EdgeS004G037082P08AtanReduced q11EdgeS004G037082P08AtanShifted q11EdgeS004G037082P08AtanPositive
    q11EdgeS004G037082P08AtanReduced_exact q11EdgeS004G037082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G037082P08AtanMagnitude = N3.frac (3050036043613883965471) (7152583400850000000000) := rfl
  have hInt5 : 0 < (7152583400850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7152583400849999999999 rfl
  have hInt6 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt7 : (3050036043613883965471 : Int) * 1 ≤ (1 : Int) * 7152583400850000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4102547357236116034529 rfl
  have hBridge8 : q11EdgeS004G037082P08AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G037082P08AtanShifted.lo = N3.frac (457181400060050971922856105040430573565911431632111570087916787952390766086159135881728314882154700399063356969145260489098299897293549248384961489576396186035444999814716901) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7d2a705aadf92a2d
  have hBridge10 : q11EdgeS004G037082P08AtanShifted.hi = N3.frac (91436280012216514830009561680887385858522330414458977441124115211385444028178715389885045481762662165140669525261843930312643132819897295940571046548766007582823033624105887) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9054aa19017ac657
  have hBridge11 : q11EdgeS004G037082P08AtanPositive.lo = N3.frac (457181400060050971922856105040430573565911431632111570087916787952390766086159135881728314882154700399063356969145260489098299897293549248384961489576396186035444999814716901) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3660219252ebae14
  have hBridge12 : q11EdgeS004G037082P08AtanPositive.hi = N3.frac (91436280012216514830009561680887385858522330414458977441124115211385444028178715389885045481762662165140669525261843930312643132819897295940571046548766007582823033624105887) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b339c4e0c35d31dd
  have hInt13 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt14 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt15 : (457181400060050971922856105040430573565911431632111570087916787952390766086159135881728314882154700399063356969145260489098299897293549248384961489576396186035444999814716901 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (457181400060050971922856105040430573565911431632111570087916787952390766086159135881728314882154700399063356969145260489098299897293549248384961489576396186035444999814716901 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS004G037082P08AtanShifted.lo = q11EdgeS004G037082P08AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt18 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt19 : (91436280012216514830009561680887385858522330414458977441124115211385444028178715389885045481762662165140669525261843930312643132819897295940571046548766007582823033624105887 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) = (91436280012216514830009561680887385858522330414458977441124115211385444028178715389885045481762662165140669525261843930312643132819897295940571046548766007582823033624105887 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS004G037082P08AtanShifted.hi = q11EdgeS004G037082P08AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS004G037082P08AtanValue_exact : atanI q11EdgeS004G037082P08AtanArgument = q11EdgeS004G037082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G037082P08AtanArgument q11EdgeS004G037082P08AtanMagnitude q11EdgeS004G037082P08AtanPositive q11EdgeS004G037082P08AtanValue
    q11EdgeS004G037082P08AtanMagnitude_exact q11EdgeS004G037082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G037082P08AtanArgument = N3.frac (3050036043613883965471) (7152583400850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7152583400850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7152583400849999999999 rfl
  have hInt7 : (0 : Int) * 7152583400850000000000 ≤ (3050036043613883965471 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3050036043613883965471 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G037082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G037082P08AtanPositive.lo = N3.frac (457181400060050971922856105040430573565911431632111570087916787952390766086159135881728314882154700399063356969145260489098299897293549248384961489576396186035444999814716901) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3660219252ebae14
  have hBridge10 : q11EdgeS004G037082P08AtanPositive.hi = N3.frac (91436280012216514830009561680887385858522330414458977441124115211385444028178715389885045481762662165140669525261843930312643132819897295940571046548766007582823033624105887) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b339c4e0c35d31dd
  have hInt11 : 0 < ((330448150634765625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt12 : (443187302205 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) ≤ (457181400060050971922856105040430573565911431632111570087916787952390766086159135881728314882154700399063356969145260489098299897293549248384961489576396186035444999814716901 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1119044420445936078912867196462173656685471541568285428426108703582726162192720078241817863898043775464419178744166253152188636340391615650707131542591531778799398219128242176 rfl
  have hInt13 : (457181400060050971922856105040430573565911431632111570087916787952390766086159135881728314882154700399063356969145260489098299897293549248384961489576396186035444999814716901 : Int) * 1099511627776 < ((443187302205 : Int)+1) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 15185425190077079046703033488589449557594927385636521129851755462584198261499655025235223092882014988363057306033311452505143052757673042271203267127252221200601780871757823 rfl
  have hBridge14 : (rdn q11EdgeS004G037082P08AtanPositive.lo) = N3.frac (443187302205) 1099511627776 := root129_rdn_cert (443187302205 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((66089630126953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt16 : ((443187302207 : Int)-1) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) < (91436280012216514830009561680887385858522330414458977441124115211385444028178715389885045481762662165140669525261843930312643132819897295940571046548766007582823033624105887 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 223814643769363931182812040077053862361278263308012025018082098437903299898295209714131704269659989361482727427311172759803626090972464444711933864959012037387044327954317311 rfl
  have hInt17 : (91436280012216514830009561680887385858522330414458977441124115211385444028178715389885045481762662165140669525261843930312643132819897295940571046548766007582823033624105887 : Int) * 1099511627776 ≤ (443187302207 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3031325357838700409102005913098758887335030482772364893109993371158772192548736939278913128525168729073719782728740161135129787657393293883733096984744762612955672045682688 rfl
  have hBridge18 : (rup q11EdgeS004G037082P08AtanPositive.hi) = N3.frac (443187302207) 1099511627776 := root129_rup_cert (443187302207 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G037082P08AtanValue.lo = N3.frac (443187302205) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G037082P08AtanValue.hi = N3.frac (443187302207) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (443187302205 : Int) * 1099511627776 = (443187302205 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G037082P08AtanPositive.lo) = q11EdgeS004G037082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (443187302207 : Int) * 1099511627776 = (443187302207 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G037082P08AtanPositive.hi) = q11EdgeS004G037082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G037082P08 : EV := ⟨⟨((27669713571 : Rat) / 1099511627776), ((27669713575 : Rat) / 1099511627776)⟩, ⟨((246522704111 : Rat) / 2199023255552), ((246522704115 : Rat) / 2199023255552)⟩, ⟨((443187302205 : Rat) / 1099511627776), ((443187302207 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G037082P08AtU_exact : edge q11EdgeS004G037082P08U q11EdgeS004G037082Y = q11EdgeS004G037082P08 := by
  refine q11Edge082_exact q11EdgeS004G037082P08U q11EdgeS004G037082Y q11EdgeS004G037082P08LogArgument q11EdgeS004G037082P08AtanArgument q11EdgeS004G037082P08LogValue q11EdgeS004G037082P08AtanValue q11EdgeS004G037082P08
    q11EdgeS004G037082P08LogArgument_exact q11EdgeS004G037082P08AtanArgument_exact q11EdgeS004G037082P08LogValue_exact q11EdgeS004G037082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G037082P08U = N3.frac (3050036043613883965471) (6951124093976657645000) := rfl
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
  have hInt18 : (0 : Int) * 6951124093976657645000 ≤ (3050036043613883965471 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3050036043613883965471 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G037082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1390224818795331529 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1390224818795331528 rfl
  have hInt22 : (0 : Int) * 1390224818795331529 ≤ (1430516680170000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1430516680170000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G037082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G037082P08LogValue.lo = N3.frac (246522704111) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G037082P08LogValue.hi = N3.frac (246522704115) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (246522704111 : Int) * (2199023255552 : Int) = (246522704111 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082P08LogValue.lo) = N3.frac (246522704111) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (246522704115 : Int) * (2199023255552 : Int) = (246522704115 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082P08LogValue.hi) = N3.frac (246522704115) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G037082P08AtanValue.lo = N3.frac (443187302205) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G037082P08AtanValue.hi = N3.frac (443187302207) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((246522704111 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1952500551441 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082P08LogValue.lo) - (1 : Rat)) = N3.frac (-1952500551441) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (6951124093976657645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (15285683534882496088403649495040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3050036043613883965471 : Int) * (-1952500551441 : Int) * (15285683534882496088403649495040000 : Int) = (-5955197057071034369065915303293711 : Int) * 6951124093976657645000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G037082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082P08LogValue.lo) - (1 : Rat))) = N3.frac (-5955197057071034369065915303293711) (15285683534882496088403649495040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1390224818795331529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (11941940261626950069065351168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1430516680170000000 : Int) * (443187302205 : Int) * (11941940261626950069065351168 : Int) = (4953022095654649381053515625 : Int) * 1390224818795331529 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G037082Y * q11EdgeS004G037082P08AtanValue.lo) = N3.frac (4953022095654649381053515625) (11941940261626950069065351168) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (15285683534882496088403649495040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (11941940261626950069065351168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (15285683534882496088403649495040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-5955197057071034369065915303293711 : Int) * 11941940261626950069065351168 + (4953022095654649381053515625 : Int) * 15285683534882496088403649495040000) * (15285683534882496088403649495040000 : Int) = (384671225366916838682584696706289 : Int) * 15285683534882496088403649495040000 * 11941940261626950069065351168 := rfl
  have hBridge57 : ((q11EdgeS004G037082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS004G037082Y * q11EdgeS004G037082P08AtanValue.lo)) = N3.frac (384671225366916838682584696706289) (15285683534882496088403649495040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((246522704115 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1952500551437 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082P08LogValue.hi) - (1 : Rat)) = N3.frac (-1952500551437) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (6951124093976657645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (15285683534882496088403649495040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3050036043613883965471 : Int) * (-1952500551437 : Int) * (15285683534882496088403649495040000 : Int) = (-5955197057058834224891459767431827 : Int) * 6951124093976657645000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G037082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082P08LogValue.hi) - (1 : Rat))) = N3.frac (-5955197057058834224891459767431827) (15285683534882496088403649495040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1390224818795331529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (11941940261626950069065351168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1430516680170000000 : Int) * (443187302207 : Int) * (11941940261626950069065351168 : Int) = (4953022095677001204181171875 : Int) * 1390224818795331529 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G037082Y * q11EdgeS004G037082P08AtanValue.hi) = N3.frac (4953022095677001204181171875) (11941940261626950069065351168) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (15285683534882496088403649495040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (11941940261626950069065351168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (15285683534882496088403649495040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-5955197057058834224891459767431827 : Int) * 11941940261626950069065351168 + (4953022095677001204181171875 : Int) * 15285683534882496088403649495040000) * (15285683534882496088403649495040000 : Int) = (384671225407727316460440232568173 : Int) * 15285683534882496088403649495040000 * 11941940261626950069065351168 := rfl
  have hBridge77 : ((q11EdgeS004G037082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS004G037082Y * q11EdgeS004G037082P08AtanValue.hi)) = N3.frac (384671225407727316460440232568173) (15285683534882496088403649495040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (15285683534882496088403649495040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (27669713571 : Int) * 15285683534882496088403649495040000 ≤ (384671225366916838682584696706289 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14617822250655827099683498978443264 rfl
  have hInt80 : (384671225366916838682584696706289 : Int) * 1099511627776 < ((27669713571 : Int)+1) * 15285683534882496088403649495040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 667861284226668988720150516596735 rfl
  have hBridge81 : (rdn ((q11EdgeS004G037082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS004G037082Y * q11EdgeS004G037082P08AtanValue.lo))) = N3.frac (27669713571) 1099511627776 := root129_rdn_cert (27669713571 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (15285683534882496088403649495040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((27669713575 : Int)-1) * 15285683534882496088403649495040000 < (384671225407727316460440232568173 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13632366497854554396545370447413247 rfl
  have hInt84 : (384671225407727316460440232568173 : Int) * 1099511627776 ≤ (27669713575 : Int) * 15285683534882496088403649495040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1653317037027941691858279047626752 rfl
  have hBridge85 : (rup ((q11EdgeS004G037082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS004G037082Y * q11EdgeS004G037082P08AtanValue.hi))) = N3.frac (27669713575) 1099511627776 := root129_rup_cert (27669713575 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G037082P08.g.lo = N3.frac (27669713571) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (27669713571 : Int) * 1099511627776 = (27669713571 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G037082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS004G037082Y * q11EdgeS004G037082P08AtanValue.lo))) = q11EdgeS004G037082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G037082P08.g.hi = N3.frac (27669713575) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (27669713575 : Int) * 1099511627776 = (27669713575 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G037082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS004G037082Y * q11EdgeS004G037082P08AtanValue.hi))) = q11EdgeS004G037082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G037082P08.l.lo = N3.frac (246522704111) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (246522704111 : Int) * 2199023255552 = (246522704111 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082P08LogValue.lo) = q11EdgeS004G037082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G037082P08.l.hi = N3.frac (246522704115) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (246522704115 : Int) * 2199023255552 = (246522704115 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082P08LogValue.hi) = q11EdgeS004G037082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G037082P08.a.lo = N3.frac (443187302205) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (443187302205 : Int) * 1099511627776 = (443187302205 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G037082P08AtanValue.lo = q11EdgeS004G037082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G037082P08.a.hi = N3.frac (443187302207) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (443187302207 : Int) * 1099511627776 = (443187302207 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G037082P08AtanValue.hi = q11EdgeS004G037082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G037082P08_exact : edge (q11EdgeS004G037082X - pinnedEdge 8) q11EdgeS004G037082Y = q11EdgeS004G037082P08 := by
  rw [q11EdgeS004G037082P08U_exact]
  exact q11EdgeS004G037082P08AtU_exact

end Li2Lean.P0.Q11Data
end
