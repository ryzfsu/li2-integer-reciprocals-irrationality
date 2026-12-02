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
def q11EdgeS004G037082F04U : Rat := ((43018999583979665424221 : Rat) / 6951124093976657645000)
def q11EdgeS004G037082F04LogArgument : Rat := ((1901793774512557578622767678543100111893456841 : Rat) / 48318126169862809623498142125536946025000000)
def q11EdgeS004G037082F04AtanArgument : Rat := ((43018999583979665424221 : Rat) / 7152583400850000000000)
theorem q11EdgeS004G037082F04U_exact : q11EdgeS004G037082X + frequencyEdge 4 = q11EdgeS004G037082F04U := by
  have hBridge1 : q11EdgeS004G037082X = N3.frac (11738941161084706021721) (6951124093976657645000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (6951124093976657645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6951124093976657645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11738941161084706021721 : Int) * 2 + (9 : Int) * 6951124093976657645000) * (6951124093976657645000 : Int) = (43018999583979665424221 : Int) * 6951124093976657645000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G037082X + frequencyEdge 4) = N3.frac (43018999583979665424221) (6951124093976657645000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G037082F04U = N3.frac (43018999583979665424221) (6951124093976657645000) := rfl
  have hInt9 : (6951124093976657645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6951124093976657645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (43018999583979665424221 : Int) * 6951124093976657645000 = (43018999583979665424221 : Int) * 6951124093976657645000 := rfl
  have hBridge12 : (q11EdgeS004G037082X + frequencyEdge 4) = q11EdgeS004G037082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G037082F04LogArgument_exact : q11EdgeS004G037082F04U ^ 2 + q11EdgeS004G037082Y ^ 2 = q11EdgeS004G037082F04LogArgument := by
  have hBridge1 : q11EdgeS004G037082F04U = N3.frac (43018999583979665424221) (6951124093976657645000) := rfl
  have hInt2 : (6951124093976657645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (6951124093976657645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (48318126169862809623498142125536946025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (43018999583979665424221 : Int) * (43018999583979665424221 : Int) * (48318126169862809623498142125536946025000000 : Int) = (1850634325206442626842045178543100111893456841 : Int) * 6951124093976657645000 * 6951124093976657645000 := rfl
  have hBridge6 : (q11EdgeS004G037082F04U * q11EdgeS004G037082F04U) = N3.frac (1850634325206442626842045178543100111893456841) (48318126169862809623498142125536946025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082F04U ^ 2) = (q11EdgeS004G037082F04U * q11EdgeS004G037082F04U) := pow_two q11EdgeS004G037082F04U
  have hBridge8 : (q11EdgeS004G037082F04U ^ 2) = N3.frac (1850634325206442626842045178543100111893456841) (48318126169862809623498142125536946025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1850634325206442626842045178543100111893456841 : Int) * 1932725046794512384939925685021477841 + (2046377972244598071228900000000000000 : Int) * 48318126169862809623498142125536946025000000) * (48318126169862809623498142125536946025000000 : Int) = (1901793774512557578622767678543100111893456841 : Int) * 48318126169862809623498142125536946025000000 * 1932725046794512384939925685021477841 := rfl
  have hBridge21 : ((q11EdgeS004G037082F04U ^ 2) + (q11EdgeS004G037082Y ^ 2)) = N3.frac (1901793774512557578622767678543100111893456841) (48318126169862809623498142125536946025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G037082F04LogArgument = N3.frac (1901793774512557578622767678543100111893456841) (48318126169862809623498142125536946025000000) := rfl
  have hInt23 : (48318126169862809623498142125536946025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (48318126169862809623498142125536946025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1901793774512557578622767678543100111893456841 : Int) * 48318126169862809623498142125536946025000000 = (1901793774512557578622767678543100111893456841 : Int) * 48318126169862809623498142125536946025000000 := rfl
  have hBridge26 : ((q11EdgeS004G037082F04U ^ 2) + (q11EdgeS004G037082Y ^ 2)) = q11EdgeS004G037082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G037082F04AtanArgument_exact : q11EdgeS004G037082F04U / q11EdgeS004G037082Y = q11EdgeS004G037082F04AtanArgument := by
  have hBridge1 : q11EdgeS004G037082F04U = N3.frac (43018999583979665424221) (6951124093976657645000) := rfl
  have hBridge2 : q11EdgeS004G037082Y = N3.frac (1430516680170000000) (1390224818795331529) := rfl
  have hInt3 : (6951124093976657645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1390224818795331529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7152583400850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1430516680170000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (43018999583979665424221 : Int) * 1390224818795331529 * (7152583400850000000000 : Int) = (43018999583979665424221 : Int) * 6951124093976657645000 * (1430516680170000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G037082F04U / q11EdgeS004G037082Y) = N3.frac (43018999583979665424221) (7152583400850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G037082F04AtanArgument = N3.frac (43018999583979665424221) (7152583400850000000000) := rfl
  have hInt10 : (7152583400850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7152583400850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (43018999583979665424221 : Int) * 7152583400850000000000 = (43018999583979665424221 : Int) * 7152583400850000000000 := rfl
  have hBridge13 : (q11EdgeS004G037082F04U / q11EdgeS004G037082Y) = q11EdgeS004G037082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G037082F04LogK : Int := 5
def q11EdgeS004G037082F04LogDown : Rat := ((1352393846823 : Rat) / 1099511627776)
def q11EdgeS004G037082F04LogUp : Rat := ((169049230853 : Rat) / 137438953472)
def q11EdgeS004G037082F04LogY : Rat := ((252882219047 : Rat) / 2451905474599)
theorem q11EdgeS004G037082F04LogK_exact : logRed q11EdgeS004G037082F04LogArgument = q11EdgeS004G037082F04LogK := by
  have hBridge1 : q11EdgeS004G037082F04LogArgument = N3.frac (1901793774512557578622767678543100111893456841) (48318126169862809623498142125536946025000000) := rfl
  have hInt2 : (48318126169862809623498142125536946025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (15555408485988208691225953082331507226784761 : Int) * 1901793774512557578622767678543100111893456841 + (-612258408255573707319482029046743540398874326 : Int) * 48318126169862809623498142125536946025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G037082F04LogArgument.num = (1901793774512557578622767678543100111893456841 : Int) ∧ q11EdgeS004G037082F04LogArgument.den = (48318126169862809623498142125536946025000000 : Nat) := N3.canonical hInt2 (15555408485988208691225953082331507226784761) (-612258408255573707319482029046743540398874326) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 150 ≤ 1901793774512557578622767678543100111893456841 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1901793774512557578622767678543100111893456841 : Nat) < 2 ^ (150 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1901793774512557578622767678543100111893456841 = 150 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 145 ≤ 48318126169862809623498142125536946025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (48318126169862809623498142125536946025000000 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 48318126169862809623498142125536946025000000 = 145 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (48318126169862809623498142125536946025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1546180037435609907951940548017182272800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1901793774512557578622767678543100111893456841 : Int) * 1 * (1546180037435609907951940548017182272800000000 : Int) = (1901793774512557578622767678543100111893456841 : Int) * 48318126169862809623498142125536946025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS004G037082F04LogArgument / pow2z (5 : Int)) = N3.frac (1901793774512557578622767678543100111893456841) (1546180037435609907951940548017182272800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1546180037435609907951940548017182272800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1546180037435609907951940548017182272799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1901793774512557578622767678543100111893456841 : Int) * 3 ≤ (4 : Int) * 1546180037435609907951940548017182272800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 479338826204766895939459156439428755519629477 rfl
  have hBridge42 : (q11EdgeS004G037082F04LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1546180037435609907951940548017182272800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1546180037435609907951940548017182272799999999 rfl
  have hInt45 : (2 : Int) * 1546180037435609907951940548017182272800000000 ≤ (1901793774512557578622767678543100111893456841 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2613021248666452919964421939594935790080370523 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G037082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (150 : Int) - 145 = 5 := rfl
  have he : (Nat.log2 q11EdgeS004G037082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G037082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1901793774512557578622767678543100111893456841 : Int) - (Nat.log2 48318126169862809623498142125536946025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G037082F04LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS004G037082F04LogDown_exact : rdn (q11EdgeS004G037082F04LogArgument / pow2z q11EdgeS004G037082F04LogK) = q11EdgeS004G037082F04LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G037082F04LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G037082F04LogK]
  have hBridge8 : pow2z q11EdgeS004G037082F04LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082F04LogArgument = N3.frac (1901793774512557578622767678543100111893456841) (48318126169862809623498142125536946025000000) := rfl
  have hInt10 : (48318126169862809623498142125536946025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1546180037435609907951940548017182272800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1901793774512557578622767678543100111893456841 : Int) * 1 * (1546180037435609907951940548017182272800000000 : Int) = (1901793774512557578622767678543100111893456841 : Int) * 48318126169862809623498142125536946025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G037082F04LogArgument / pow2z q11EdgeS004G037082F04LogK) = N3.frac (1901793774512557578622767678543100111893456841) (1546180037435609907951940548017182272800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1546180037435609907951940548017182272800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1352393846823 : Int) * 1546180037435609907951940548017182272800000000 ≤ (1901793774512557578622767678543100111893456841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 90652644106575348452833188148269417112815616 rfl
  have hInt18 : (1901793774512557578622767678543100111893456841 : Int) * 1099511627776 < ((1352393846823 : Int)+1) * 1546180037435609907951940548017182272800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1455527393329034559499107359868912855687184383 rfl
  have hBridge19 : (rdn (q11EdgeS004G037082F04LogArgument / pow2z q11EdgeS004G037082F04LogK)) = N3.frac (1352393846823) 1099511627776 := root129_rdn_cert (1352393846823 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G037082F04LogDown = N3.frac (1352393846823) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1352393846823 : Int) * 1099511627776 = (1352393846823 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G037082F04LogArgument / pow2z q11EdgeS004G037082F04LogK)) = q11EdgeS004G037082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G037082F04LogUp_exact : rup (q11EdgeS004G037082F04LogArgument / pow2z q11EdgeS004G037082F04LogK) = q11EdgeS004G037082F04LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G037082F04LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G037082F04LogK]
  have hBridge8 : pow2z q11EdgeS004G037082F04LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082F04LogArgument = N3.frac (1901793774512557578622767678543100111893456841) (48318126169862809623498142125536946025000000) := rfl
  have hInt10 : (48318126169862809623498142125536946025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1546180037435609907951940548017182272800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1901793774512557578622767678543100111893456841 : Int) * 1 * (1546180037435609907951940548017182272800000000 : Int) = (1901793774512557578622767678543100111893456841 : Int) * 48318126169862809623498142125536946025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G037082F04LogArgument / pow2z q11EdgeS004G037082F04LogK) = N3.frac (1901793774512557578622767678543100111893456841) (1546180037435609907951940548017182272800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1546180037435609907951940548017182272800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1352393846824 : Int)-1) * 1546180037435609907951940548017182272800000000 < (1901793774512557578622767678543100111893456841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 90652644106575348452833188148269417112815615 rfl
  have hInt18 : (1901793774512557578622767678543100111893456841 : Int) * 1099511627776 ≤ (1352393846824 : Int) * 1546180037435609907951940548017182272800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1455527393329034559499107359868912855687184384 rfl
  have hBridge19 : (rup (q11EdgeS004G037082F04LogArgument / pow2z q11EdgeS004G037082F04LogK)) = N3.frac (1352393846824) 1099511627776 := root129_rup_cert (1352393846824 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G037082F04LogUp = N3.frac (169049230853) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1352393846824 : Int) * 137438953472 = (169049230853 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G037082F04LogArgument / pow2z q11EdgeS004G037082F04LogK)) = q11EdgeS004G037082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G037082F04LogY_exact : logCoordinate q11EdgeS004G037082F04LogDown = q11EdgeS004G037082F04LogY := by
  have hBridge1 : q11EdgeS004G037082F04LogDown = N3.frac (1352393846823) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1352393846823 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (252882219047 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G037082F04LogDown - (1 : Rat)) = N3.frac (252882219047) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1352393846823 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2451905474599 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G037082F04LogDown + (1 : Rat)) = N3.frac (2451905474599) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2451905474599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2451905474599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (252882219047 : Int) * 1099511627776 * (2451905474599 : Int) = (252882219047 : Int) * 1099511627776 * (2451905474599 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G037082F04LogDown - (1 : Rat)) / (q11EdgeS004G037082F04LogDown + (1 : Rat))) = N3.frac (252882219047) (2451905474599) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G037082F04LogDown = ((q11EdgeS004G037082F04LogDown - (1 : Rat)) / (q11EdgeS004G037082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G037082F04LogDown = N3.frac (252882219047) (2451905474599) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G037082F04LogY = N3.frac (252882219047) (2451905474599) := rfl
  have hInt23 : (2451905474599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2451905474599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (252882219047 : Int) * 2451905474599 = (252882219047 : Int) * 2451905474599 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G037082F04LogDown = q11EdgeS004G037082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G037082F04LogH0 : Rat := ((3901121493398379060225308016031064445567833699996328486763619011962869882231822647937974078126183735086956943578811321257998324 : Rat) / 3887249641948244388611408407288305643730195677839964939633398632290926585393543845137044731658616792865721523895393875439730495)
def q11EdgeS004G037082F04LogH1 : Rat := ((216919123954045701922005700967823200162526112462715336642154564185354049655808198123319582683602578181 : Rat) / 646598935909942253101329645886211509245462647627491053356554318569209991467649144890376763166318184495)
def q11EdgeS004G037082F04LogH2 : Rat := ((21675652237475433914055650526682390870164400991509488719920629218907324037024 : Rat) / 107554240769143826665012043141203455676313378642968464267874003007149653438495)
def q11EdgeS004G037082F04LogH3 : Rat := ((515420130862741553244132405915763870492159845676985 : Rat) / 3578080341610128883916258286940193792440056801098499)
def q11EdgeS004G037082F04LogH4 : Rat := ((66705789770445235782612692 : Rat) / 595172205180486195986869299)
def q11EdgeS004G037082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G037082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G037082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G037082F04LogP1 : Rat := ((63949416710134889588209 : Rat) / 6011840456368547434210801)
def q11EdgeS004G037082F04LogP2 : Rat := ((4089527897566479445072453482345787193591827681 : Rat) / 36142225672829584686022810979193876691313705061601)
def q11EdgeS004G037082F04LogP3 : Rat := ((261522923669200623694659843830169059640388161308671496909517777413329 : Rat) / 217281294483118841747499077052936274093562381096905988419947480822524552401)
def q11EdgeS004G037082F04LogP4 : Rat := ((16724238424974509596722654366265382299178605027464677213070074877716982598455638869997837761 : Rat) / 1306260476585741925457231607850932341910025550762608188599099633473151497914442716950256087204683201)
def q11EdgeS004G037082F04LogP5 : Rat := ((1069505292198344910962965020706429536601077476897387797575357444230589741785374292359516943703690408730301680560049 : Rat) / 7853029579693423007295774560178395239858981167353464524511916428870558758370795646741504508401246046193376815950290657454001)
def q11EdgeS004G037082F04LogP6 : Rat := ((68394239604486535811930478451700386133647262043577244211980054179265290140782446938530766945968218728242633208695132971249875670106862241 : Rat) / 47211160932259810414759456703180457336699229437785672406261499851753246108413002361655386790881276902314854105985129020537981090402438262465394864801)
theorem q11EdgeS004G037082F04LogH6_exact : hsum (q11EdgeS004G037082F04LogY ^ 2) 6 0 = q11EdgeS004G037082F04LogH6 := by
  have hBridge1 : q11EdgeS004G037082F04LogY = N3.frac (252882219047) (2451905474599) := rfl
  have hInt2 : (2451905474599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2451905474599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6011840456368547434210801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (252882219047 : Int) * (252882219047 : Int) * (6011840456368547434210801 : Int) = (63949416710134889588209 : Int) * 2451905474599 * 2451905474599 := rfl
  have hBridge6 : (q11EdgeS004G037082F04LogY * q11EdgeS004G037082F04LogY) = N3.frac (63949416710134889588209) (6011840456368547434210801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082F04LogY ^ 2) = (q11EdgeS004G037082F04LogY * q11EdgeS004G037082F04LogY) := pow_two q11EdgeS004G037082F04LogY
  have hBridge8 : (q11EdgeS004G037082F04LogY ^ 2) = N3.frac (63949416710134889588209) (6011840456368547434210801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G037082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G037082F04LogH5_exact : hsum (q11EdgeS004G037082F04LogY ^ 2) 5 1 = q11EdgeS004G037082F04LogH5 := by
  have hBridge1 : q11EdgeS004G037082F04LogY = N3.frac (252882219047) (2451905474599) := rfl
  have hInt2 : (2451905474599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2451905474599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6011840456368547434210801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (252882219047 : Int) * (252882219047 : Int) * (6011840456368547434210801 : Int) = (63949416710134889588209 : Int) * 2451905474599 * 2451905474599 := rfl
  have hBridge6 : (q11EdgeS004G037082F04LogY * q11EdgeS004G037082F04LogY) = N3.frac (63949416710134889588209) (6011840456368547434210801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082F04LogY ^ 2) = (q11EdgeS004G037082F04LogY * q11EdgeS004G037082F04LogY) := pow_two q11EdgeS004G037082F04LogY
  have hBridge8 : (q11EdgeS004G037082F04LogY ^ 2) = N3.frac (63949416710134889588209) (6011840456368547434210801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G037082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (6011840456368547434210801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (63949416710134889588209 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6011840456368547434210801 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G037082F04LogY ^ 2) * q11EdgeS004G037082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G037082F04LogY ^ 2) * q11EdgeS004G037082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G037082F04LogY ^ 2) * q11EdgeS004G037082F04LogH6)) = q11EdgeS004G037082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G037082F04LogY ^ 2) 5 0 q11EdgeS004G037082F04LogH6 q11EdgeS004G037082F04LogH5 q11EdgeS004G037082F04LogH6_exact hBridge32
theorem q11EdgeS004G037082F04LogH4_exact : hsum (q11EdgeS004G037082F04LogY ^ 2) 4 2 = q11EdgeS004G037082F04LogH4 := by
  have hBridge1 : q11EdgeS004G037082F04LogY = N3.frac (252882219047) (2451905474599) := rfl
  have hInt2 : (2451905474599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2451905474599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6011840456368547434210801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (252882219047 : Int) * (252882219047 : Int) * (6011840456368547434210801 : Int) = (63949416710134889588209 : Int) * 2451905474599 * 2451905474599 := rfl
  have hBridge6 : (q11EdgeS004G037082F04LogY * q11EdgeS004G037082F04LogY) = N3.frac (63949416710134889588209) (6011840456368547434210801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082F04LogY ^ 2) = (q11EdgeS004G037082F04LogY * q11EdgeS004G037082F04LogY) := pow_two q11EdgeS004G037082F04LogY
  have hBridge8 : (q11EdgeS004G037082F04LogY ^ 2) = N3.frac (63949416710134889588209) (6011840456368547434210801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082F04LogH4 = N3.frac (66705789770445235782612692) (595172205180486195986869299) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G037082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (6011840456368547434210801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (66130245020054021776318811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (63949416710134889588209 : Int) * (1 : Int) * (66130245020054021776318811 : Int) = (63949416710134889588209 : Int) * 6011840456368547434210801 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G037082F04LogY ^ 2) * q11EdgeS004G037082F04LogH5) = N3.frac (63949416710134889588209) (66130245020054021776318811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (66130245020054021776318811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (595172205180486195986869299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 66130245020054021776318811 + (63949416710134889588209 : Int) * 9) * (595172205180486195986869299 : Int) = (66705789770445235782612692 : Int) * 9 * 66130245020054021776318811 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G037082F04LogY ^ 2) * q11EdgeS004G037082F04LogH5)) = N3.frac (66705789770445235782612692) (595172205180486195986869299) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (595172205180486195986869299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (595172205180486195986869299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (66705789770445235782612692 : Int) * 595172205180486195986869299 = (66705789770445235782612692 : Int) * 595172205180486195986869299 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G037082F04LogY ^ 2) * q11EdgeS004G037082F04LogH5)) = q11EdgeS004G037082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G037082F04LogY ^ 2) 4 1 q11EdgeS004G037082F04LogH5 q11EdgeS004G037082F04LogH4 q11EdgeS004G037082F04LogH5_exact hBridge32
theorem q11EdgeS004G037082F04LogH3_exact : hsum (q11EdgeS004G037082F04LogY ^ 2) 3 3 = q11EdgeS004G037082F04LogH3 := by
  have hBridge1 : q11EdgeS004G037082F04LogY = N3.frac (252882219047) (2451905474599) := rfl
  have hInt2 : (2451905474599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2451905474599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6011840456368547434210801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (252882219047 : Int) * (252882219047 : Int) * (6011840456368547434210801 : Int) = (63949416710134889588209 : Int) * 2451905474599 * 2451905474599 := rfl
  have hBridge6 : (q11EdgeS004G037082F04LogY * q11EdgeS004G037082F04LogY) = N3.frac (63949416710134889588209) (6011840456368547434210801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082F04LogY ^ 2) = (q11EdgeS004G037082F04LogY * q11EdgeS004G037082F04LogY) := pow_two q11EdgeS004G037082F04LogY
  have hBridge8 : (q11EdgeS004G037082F04LogY ^ 2) = N3.frac (63949416710134889588209) (6011840456368547434210801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082F04LogH3 = N3.frac (515420130862741553244132405915763870492159845676985) (3578080341610128883916258286940193792440056801098499) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G037082F04LogH4 = N3.frac (66705789770445235782612692) (595172205180486195986869299) := rfl
  have hInt19 : (6011840456368547434210801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (595172205180486195986869299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3578080341610128883916258286940193792440056801098499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (63949416710134889588209 : Int) * (66705789770445235782612692 : Int) * (3578080341610128883916258286940193792440056801098499 : Int) = (4265796347008855541809793495736185857866016948628 : Int) * 6011840456368547434210801 * 595172205180486195986869299 := rfl
  have hBridge23 : ((q11EdgeS004G037082F04LogY ^ 2) * q11EdgeS004G037082F04LogH4) = N3.frac (4265796347008855541809793495736185857866016948628) (3578080341610128883916258286940193792440056801098499) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3578080341610128883916258286940193792440056801098499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3578080341610128883916258286940193792440056801098499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3578080341610128883916258286940193792440056801098499 + (4265796347008855541809793495736185857866016948628 : Int) * 7) * (3578080341610128883916258286940193792440056801098499 : Int) = (515420130862741553244132405915763870492159845676985 : Int) * 7 * 3578080341610128883916258286940193792440056801098499 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G037082F04LogY ^ 2) * q11EdgeS004G037082F04LogH4)) = N3.frac (515420130862741553244132405915763870492159845676985) (3578080341610128883916258286940193792440056801098499) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3578080341610128883916258286940193792440056801098499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3578080341610128883916258286940193792440056801098499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (515420130862741553244132405915763870492159845676985 : Int) * 3578080341610128883916258286940193792440056801098499 = (515420130862741553244132405915763870492159845676985 : Int) * 3578080341610128883916258286940193792440056801098499 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G037082F04LogY ^ 2) * q11EdgeS004G037082F04LogH4)) = q11EdgeS004G037082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G037082F04LogY ^ 2) 3 2 q11EdgeS004G037082F04LogH4 q11EdgeS004G037082F04LogH3 q11EdgeS004G037082F04LogH4_exact hBridge32
theorem q11EdgeS004G037082F04LogH2_exact : hsum (q11EdgeS004G037082F04LogY ^ 2) 2 4 = q11EdgeS004G037082F04LogH2 := by
  have hBridge1 : q11EdgeS004G037082F04LogY = N3.frac (252882219047) (2451905474599) := rfl
  have hInt2 : (2451905474599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2451905474599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6011840456368547434210801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (252882219047 : Int) * (252882219047 : Int) * (6011840456368547434210801 : Int) = (63949416710134889588209 : Int) * 2451905474599 * 2451905474599 := rfl
  have hBridge6 : (q11EdgeS004G037082F04LogY * q11EdgeS004G037082F04LogY) = N3.frac (63949416710134889588209) (6011840456368547434210801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082F04LogY ^ 2) = (q11EdgeS004G037082F04LogY * q11EdgeS004G037082F04LogY) := pow_two q11EdgeS004G037082F04LogY
  have hBridge8 : (q11EdgeS004G037082F04LogY ^ 2) = N3.frac (63949416710134889588209) (6011840456368547434210801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082F04LogH2 = N3.frac (21675652237475433914055650526682390870164400991509488719920629218907324037024) (107554240769143826665012043141203455676313378642968464267874003007149653438495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G037082F04LogH3 = N3.frac (515420130862741553244132405915763870492159845676985) (3578080341610128883916258286940193792440056801098499) := rfl
  have hInt19 : (6011840456368547434210801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3578080341610128883916258286940193792440056801098499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (21510848153828765333002408628240691135262675728593692853574800601429930687699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (63949416710134889588209 : Int) * (515420130862741553244132405915763870492159845676985 : Int) * (21510848153828765333002408628240691135262675728593692853574800601429930687699 : Int) = (32960816729333716210648379688339946980345052583159173269165723495478669865 : Int) * 6011840456368547434210801 * 3578080341610128883916258286940193792440056801098499 := rfl
  have hBridge23 : ((q11EdgeS004G037082F04LogY ^ 2) * q11EdgeS004G037082F04LogH3) = N3.frac (32960816729333716210648379688339946980345052583159173269165723495478669865) (21510848153828765333002408628240691135262675728593692853574800601429930687699) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (21510848153828765333002408628240691135262675728593692853574800601429930687699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (107554240769143826665012043141203455676313378642968464267874003007149653438495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 21510848153828765333002408628240691135262675728593692853574800601429930687699 + (32960816729333716210648379688339946980345052583159173269165723495478669865 : Int) * 5) * (107554240769143826665012043141203455676313378642968464267874003007149653438495 : Int) = (21675652237475433914055650526682390870164400991509488719920629218907324037024 : Int) * 5 * 21510848153828765333002408628240691135262675728593692853574800601429930687699 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G037082F04LogY ^ 2) * q11EdgeS004G037082F04LogH3)) = N3.frac (21675652237475433914055650526682390870164400991509488719920629218907324037024) (107554240769143826665012043141203455676313378642968464267874003007149653438495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (107554240769143826665012043141203455676313378642968464267874003007149653438495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (107554240769143826665012043141203455676313378642968464267874003007149653438495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (21675652237475433914055650526682390870164400991509488719920629218907324037024 : Int) * 107554240769143826665012043141203455676313378642968464267874003007149653438495 = (21675652237475433914055650526682390870164400991509488719920629218907324037024 : Int) * 107554240769143826665012043141203455676313378642968464267874003007149653438495 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G037082F04LogY ^ 2) * q11EdgeS004G037082F04LogH3)) = q11EdgeS004G037082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G037082F04LogY ^ 2) 2 3 q11EdgeS004G037082F04LogH3 q11EdgeS004G037082F04LogH2 q11EdgeS004G037082F04LogH3_exact hBridge32
theorem q11EdgeS004G037082F04LogH1_exact : hsum (q11EdgeS004G037082F04LogY ^ 2) 1 5 = q11EdgeS004G037082F04LogH1 := by
  have hBridge1 : q11EdgeS004G037082F04LogY = N3.frac (252882219047) (2451905474599) := rfl
  have hInt2 : (2451905474599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2451905474599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6011840456368547434210801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (252882219047 : Int) * (252882219047 : Int) * (6011840456368547434210801 : Int) = (63949416710134889588209 : Int) * 2451905474599 * 2451905474599 := rfl
  have hBridge6 : (q11EdgeS004G037082F04LogY * q11EdgeS004G037082F04LogY) = N3.frac (63949416710134889588209) (6011840456368547434210801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082F04LogY ^ 2) = (q11EdgeS004G037082F04LogY * q11EdgeS004G037082F04LogY) := pow_two q11EdgeS004G037082F04LogY
  have hBridge8 : (q11EdgeS004G037082F04LogY ^ 2) = N3.frac (63949416710134889588209) (6011840456368547434210801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082F04LogH1 = N3.frac (216919123954045701922005700967823200162526112462715336642154564185354049655808198123319582683602578181) (646598935909942253101329645886211509245462647627491053356554318569209991467649144890376763166318184495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G037082F04LogH2 = N3.frac (21675652237475433914055650526682390870164400991509488719920629218907324037024) (107554240769143826665012043141203455676313378642968464267874003007149653438495) := rfl
  have hInt19 : (6011840456368547434210801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (107554240769143826665012043141203455676313378642968464267874003007149653438495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (646598935909942253101329645886211509245462647627491053356554318569209991467649144890376763166318184495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (63949416710134889588209 : Int) * (21675652237475433914055650526682390870164400991509488719920629218907324037024 : Int) * (646598935909942253101329645886211509245462647627491053356554318569209991467649144890376763166318184495 : Int) = (1386145317398284221562485672419363747371896586884985523303124662284052499925149826527328294829850016 : Int) * 6011840456368547434210801 * 107554240769143826665012043141203455676313378642968464267874003007149653438495 := rfl
  have hBridge23 : ((q11EdgeS004G037082F04LogY ^ 2) * q11EdgeS004G037082F04LogH2) = N3.frac (1386145317398284221562485672419363747371896586884985523303124662284052499925149826527328294829850016) (646598935909942253101329645886211509245462647627491053356554318569209991467649144890376763166318184495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (646598935909942253101329645886211509245462647627491053356554318569209991467649144890376763166318184495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (646598935909942253101329645886211509245462647627491053356554318569209991467649144890376763166318184495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 646598935909942253101329645886211509245462647627491053356554318569209991467649144890376763166318184495 + (1386145317398284221562485672419363747371896586884985523303124662284052499925149826527328294829850016 : Int) * 3) * (646598935909942253101329645886211509245462647627491053356554318569209991467649144890376763166318184495 : Int) = (216919123954045701922005700967823200162526112462715336642154564185354049655808198123319582683602578181 : Int) * 3 * 646598935909942253101329645886211509245462647627491053356554318569209991467649144890376763166318184495 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G037082F04LogY ^ 2) * q11EdgeS004G037082F04LogH2)) = N3.frac (216919123954045701922005700967823200162526112462715336642154564185354049655808198123319582683602578181) (646598935909942253101329645886211509245462647627491053356554318569209991467649144890376763166318184495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (646598935909942253101329645886211509245462647627491053356554318569209991467649144890376763166318184495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (646598935909942253101329645886211509245462647627491053356554318569209991467649144890376763166318184495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (216919123954045701922005700967823200162526112462715336642154564185354049655808198123319582683602578181 : Int) * 646598935909942253101329645886211509245462647627491053356554318569209991467649144890376763166318184495 = (216919123954045701922005700967823200162526112462715336642154564185354049655808198123319582683602578181 : Int) * 646598935909942253101329645886211509245462647627491053356554318569209991467649144890376763166318184495 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G037082F04LogY ^ 2) * q11EdgeS004G037082F04LogH2)) = q11EdgeS004G037082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G037082F04LogY ^ 2) 1 4 q11EdgeS004G037082F04LogH2 q11EdgeS004G037082F04LogH1 q11EdgeS004G037082F04LogH2_exact hBridge32
theorem q11EdgeS004G037082F04LogH0_exact : hsum (q11EdgeS004G037082F04LogY ^ 2) 0 6 = q11EdgeS004G037082F04LogH0 := by
  have hBridge1 : q11EdgeS004G037082F04LogY = N3.frac (252882219047) (2451905474599) := rfl
  have hInt2 : (2451905474599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2451905474599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6011840456368547434210801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (252882219047 : Int) * (252882219047 : Int) * (6011840456368547434210801 : Int) = (63949416710134889588209 : Int) * 2451905474599 * 2451905474599 := rfl
  have hBridge6 : (q11EdgeS004G037082F04LogY * q11EdgeS004G037082F04LogY) = N3.frac (63949416710134889588209) (6011840456368547434210801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082F04LogY ^ 2) = (q11EdgeS004G037082F04LogY * q11EdgeS004G037082F04LogY) := pow_two q11EdgeS004G037082F04LogY
  have hBridge8 : (q11EdgeS004G037082F04LogY ^ 2) = N3.frac (63949416710134889588209) (6011840456368547434210801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082F04LogH0 = N3.frac (3901121493398379060225308016031064445567833699996328486763619011962869882231822647937974078126183735086956943578811321257998324) (3887249641948244388611408407288305643730195677839964939633398632290926585393543845137044731658616792865721523895393875439730495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G037082F04LogH1 = N3.frac (216919123954045701922005700967823200162526112462715336642154564185354049655808198123319582683602578181) (646598935909942253101329645886211509245462647627491053356554318569209991467649144890376763166318184495) := rfl
  have hInt19 : (6011840456368547434210801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (646598935909942253101329645886211509245462647627491053356554318569209991467649144890376763166318184495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3887249641948244388611408407288305643730195677839964939633398632290926585393543845137044731658616792865721523895393875439730495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (63949416710134889588209 : Int) * (216919123954045701922005700967823200162526112462715336642154564185354049655808198123319582683602578181 : Int) * (3887249641948244388611408407288305643730195677839964939633398632290926585393543845137044731658616792865721523895393875439730495 : Int) = (13871851450134671613899608742758801837638022156363547130220379671943296838278802800929346467566942221235419683417445818267829 : Int) * 6011840456368547434210801 * 646598935909942253101329645886211509245462647627491053356554318569209991467649144890376763166318184495 := rfl
  have hBridge23 : ((q11EdgeS004G037082F04LogY ^ 2) * q11EdgeS004G037082F04LogH1) = N3.frac (13871851450134671613899608742758801837638022156363547130220379671943296838278802800929346467566942221235419683417445818267829) (3887249641948244388611408407288305643730195677839964939633398632290926585393543845137044731658616792865721523895393875439730495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3887249641948244388611408407288305643730195677839964939633398632290926585393543845137044731658616792865721523895393875439730495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3887249641948244388611408407288305643730195677839964939633398632290926585393543845137044731658616792865721523895393875439730495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3887249641948244388611408407288305643730195677839964939633398632290926585393543845137044731658616792865721523895393875439730495 + (13871851450134671613899608742758801837638022156363547130220379671943296838278802800929346467566942221235419683417445818267829 : Int) * 1) * (3887249641948244388611408407288305643730195677839964939633398632290926585393543845137044731658616792865721523895393875439730495 : Int) = (3901121493398379060225308016031064445567833699996328486763619011962869882231822647937974078126183735086956943578811321257998324 : Int) * 1 * 3887249641948244388611408407288305643730195677839964939633398632290926585393543845137044731658616792865721523895393875439730495 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G037082F04LogY ^ 2) * q11EdgeS004G037082F04LogH1)) = N3.frac (3901121493398379060225308016031064445567833699996328486763619011962869882231822647937974078126183735086956943578811321257998324) (3887249641948244388611408407288305643730195677839964939633398632290926585393543845137044731658616792865721523895393875439730495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3887249641948244388611408407288305643730195677839964939633398632290926585393543845137044731658616792865721523895393875439730495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3887249641948244388611408407288305643730195677839964939633398632290926585393543845137044731658616792865721523895393875439730495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3901121493398379060225308016031064445567833699996328486763619011962869882231822647937974078126183735086956943578811321257998324 : Int) * 3887249641948244388611408407288305643730195677839964939633398632290926585393543845137044731658616792865721523895393875439730495 = (3901121493398379060225308016031064445567833699996328486763619011962869882231822647937974078126183735086956943578811321257998324 : Int) * 3887249641948244388611408407288305643730195677839964939633398632290926585393543845137044731658616792865721523895393875439730495 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G037082F04LogY ^ 2) * q11EdgeS004G037082F04LogH1)) = q11EdgeS004G037082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G037082F04LogY ^ 2) 0 5 q11EdgeS004G037082F04LogH1 q11EdgeS004G037082F04LogH0 q11EdgeS004G037082F04LogH1_exact hBridge32
theorem q11EdgeS004G037082F04LogP0_exact : (q11EdgeS004G037082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G037082F04LogP0 := by
  have hBridge1 : q11EdgeS004G037082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G037082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G037082F04LogP1_exact : (q11EdgeS004G037082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G037082F04LogP1 := by
  have hBridge1 : q11EdgeS004G037082F04LogP1 = N3.frac (63949416710134889588209) (6011840456368547434210801) := rfl
  have hBridge2 : q11EdgeS004G037082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G037082F04LogY = N3.frac (252882219047) (2451905474599) := rfl
  have hInt4 : (2451905474599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2451905474599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6011840456368547434210801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (252882219047 : Int) * (252882219047 : Int) * (6011840456368547434210801 : Int) = (63949416710134889588209 : Int) * 2451905474599 * 2451905474599 := rfl
  have hBridge8 : (q11EdgeS004G037082F04LogY * q11EdgeS004G037082F04LogY) = N3.frac (63949416710134889588209) (6011840456368547434210801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082F04LogY ^ 2) = (q11EdgeS004G037082F04LogY * q11EdgeS004G037082F04LogY) := pow_two q11EdgeS004G037082F04LogY
  have hBridge10 : (q11EdgeS004G037082F04LogY ^ 2) = N3.frac (63949416710134889588209) (6011840456368547434210801) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6011840456368547434210801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6011840456368547434210801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (63949416710134889588209 : Int) * (6011840456368547434210801 : Int) = (63949416710134889588209 : Int) * 1 * 6011840456368547434210801 := rfl
  have hBridge15 : (q11EdgeS004G037082F04LogP0 * (q11EdgeS004G037082F04LogY ^ 2)) = N3.frac (63949416710134889588209) (6011840456368547434210801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6011840456368547434210801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6011840456368547434210801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63949416710134889588209 : Int) * 6011840456368547434210801 = (63949416710134889588209 : Int) * 6011840456368547434210801 := rfl
  have hBridge19 : (q11EdgeS004G037082F04LogP0 * (q11EdgeS004G037082F04LogY ^ 2)) = q11EdgeS004G037082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082F04LogY ^ 2) 0 q11EdgeS004G037082F04LogP0 q11EdgeS004G037082F04LogP1 q11EdgeS004G037082F04LogP0_exact hBridge19
theorem q11EdgeS004G037082F04LogP2_exact : (q11EdgeS004G037082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G037082F04LogP2 := by
  have hBridge1 : q11EdgeS004G037082F04LogP2 = N3.frac (4089527897566479445072453482345787193591827681) (36142225672829584686022810979193876691313705061601) := rfl
  have hBridge2 : q11EdgeS004G037082F04LogP1 = N3.frac (63949416710134889588209) (6011840456368547434210801) := rfl
  have hBridge3 : q11EdgeS004G037082F04LogY = N3.frac (252882219047) (2451905474599) := rfl
  have hInt4 : (2451905474599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2451905474599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6011840456368547434210801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (252882219047 : Int) * (252882219047 : Int) * (6011840456368547434210801 : Int) = (63949416710134889588209 : Int) * 2451905474599 * 2451905474599 := rfl
  have hBridge8 : (q11EdgeS004G037082F04LogY * q11EdgeS004G037082F04LogY) = N3.frac (63949416710134889588209) (6011840456368547434210801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082F04LogY ^ 2) = (q11EdgeS004G037082F04LogY * q11EdgeS004G037082F04LogY) := pow_two q11EdgeS004G037082F04LogY
  have hBridge10 : (q11EdgeS004G037082F04LogY ^ 2) = N3.frac (63949416710134889588209) (6011840456368547434210801) := hBridge9.trans hBridge8
  have hInt11 : (6011840456368547434210801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6011840456368547434210801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (36142225672829584686022810979193876691313705061601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (63949416710134889588209 : Int) * (63949416710134889588209 : Int) * (36142225672829584686022810979193876691313705061601 : Int) = (4089527897566479445072453482345787193591827681 : Int) * 6011840456368547434210801 * 6011840456368547434210801 := rfl
  have hBridge15 : (q11EdgeS004G037082F04LogP1 * (q11EdgeS004G037082F04LogY ^ 2)) = N3.frac (4089527897566479445072453482345787193591827681) (36142225672829584686022810979193876691313705061601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (36142225672829584686022810979193876691313705061601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (36142225672829584686022810979193876691313705061601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4089527897566479445072453482345787193591827681 : Int) * 36142225672829584686022810979193876691313705061601 = (4089527897566479445072453482345787193591827681 : Int) * 36142225672829584686022810979193876691313705061601 := rfl
  have hBridge19 : (q11EdgeS004G037082F04LogP1 * (q11EdgeS004G037082F04LogY ^ 2)) = q11EdgeS004G037082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082F04LogY ^ 2) 1 q11EdgeS004G037082F04LogP1 q11EdgeS004G037082F04LogP2 q11EdgeS004G037082F04LogP1_exact hBridge19
theorem q11EdgeS004G037082F04LogP3_exact : (q11EdgeS004G037082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G037082F04LogP3 := by
  have hBridge1 : q11EdgeS004G037082F04LogP3 = N3.frac (261522923669200623694659843830169059640388161308671496909517777413329) (217281294483118841747499077052936274093562381096905988419947480822524552401) := rfl
  have hBridge2 : q11EdgeS004G037082F04LogP2 = N3.frac (4089527897566479445072453482345787193591827681) (36142225672829584686022810979193876691313705061601) := rfl
  have hBridge3 : q11EdgeS004G037082F04LogY = N3.frac (252882219047) (2451905474599) := rfl
  have hInt4 : (2451905474599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2451905474599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6011840456368547434210801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (252882219047 : Int) * (252882219047 : Int) * (6011840456368547434210801 : Int) = (63949416710134889588209 : Int) * 2451905474599 * 2451905474599 := rfl
  have hBridge8 : (q11EdgeS004G037082F04LogY * q11EdgeS004G037082F04LogY) = N3.frac (63949416710134889588209) (6011840456368547434210801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082F04LogY ^ 2) = (q11EdgeS004G037082F04LogY * q11EdgeS004G037082F04LogY) := pow_two q11EdgeS004G037082F04LogY
  have hBridge10 : (q11EdgeS004G037082F04LogY ^ 2) = N3.frac (63949416710134889588209) (6011840456368547434210801) := hBridge9.trans hBridge8
  have hInt11 : (36142225672829584686022810979193876691313705061601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6011840456368547434210801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (217281294483118841747499077052936274093562381096905988419947480822524552401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4089527897566479445072453482345787193591827681 : Int) * (63949416710134889588209 : Int) * (217281294483118841747499077052936274093562381096905988419947480822524552401 : Int) = (261522923669200623694659843830169059640388161308671496909517777413329 : Int) * 36142225672829584686022810979193876691313705061601 * 6011840456368547434210801 := rfl
  have hBridge15 : (q11EdgeS004G037082F04LogP2 * (q11EdgeS004G037082F04LogY ^ 2)) = N3.frac (261522923669200623694659843830169059640388161308671496909517777413329) (217281294483118841747499077052936274093562381096905988419947480822524552401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (217281294483118841747499077052936274093562381096905988419947480822524552401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (217281294483118841747499077052936274093562381096905988419947480822524552401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (261522923669200623694659843830169059640388161308671496909517777413329 : Int) * 217281294483118841747499077052936274093562381096905988419947480822524552401 = (261522923669200623694659843830169059640388161308671496909517777413329 : Int) * 217281294483118841747499077052936274093562381096905988419947480822524552401 := rfl
  have hBridge19 : (q11EdgeS004G037082F04LogP2 * (q11EdgeS004G037082F04LogY ^ 2)) = q11EdgeS004G037082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082F04LogY ^ 2) 2 q11EdgeS004G037082F04LogP2 q11EdgeS004G037082F04LogP3 q11EdgeS004G037082F04LogP2_exact hBridge19
theorem q11EdgeS004G037082F04LogP4_exact : (q11EdgeS004G037082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G037082F04LogP4 := by
  have hBridge1 : q11EdgeS004G037082F04LogP4 = N3.frac (16724238424974509596722654366265382299178605027464677213070074877716982598455638869997837761) (1306260476585741925457231607850932341910025550762608188599099633473151497914442716950256087204683201) := rfl
  have hBridge2 : q11EdgeS004G037082F04LogP3 = N3.frac (261522923669200623694659843830169059640388161308671496909517777413329) (217281294483118841747499077052936274093562381096905988419947480822524552401) := rfl
  have hBridge3 : q11EdgeS004G037082F04LogY = N3.frac (252882219047) (2451905474599) := rfl
  have hInt4 : (2451905474599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2451905474599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6011840456368547434210801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (252882219047 : Int) * (252882219047 : Int) * (6011840456368547434210801 : Int) = (63949416710134889588209 : Int) * 2451905474599 * 2451905474599 := rfl
  have hBridge8 : (q11EdgeS004G037082F04LogY * q11EdgeS004G037082F04LogY) = N3.frac (63949416710134889588209) (6011840456368547434210801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082F04LogY ^ 2) = (q11EdgeS004G037082F04LogY * q11EdgeS004G037082F04LogY) := pow_two q11EdgeS004G037082F04LogY
  have hBridge10 : (q11EdgeS004G037082F04LogY ^ 2) = N3.frac (63949416710134889588209) (6011840456368547434210801) := hBridge9.trans hBridge8
  have hInt11 : (217281294483118841747499077052936274093562381096905988419947480822524552401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6011840456368547434210801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1306260476585741925457231607850932341910025550762608188599099633473151497914442716950256087204683201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (261522923669200623694659843830169059640388161308671496909517777413329 : Int) * (63949416710134889588209 : Int) * (1306260476585741925457231607850932341910025550762608188599099633473151497914442716950256087204683201 : Int) = (16724238424974509596722654366265382299178605027464677213070074877716982598455638869997837761 : Int) * 217281294483118841747499077052936274093562381096905988419947480822524552401 * 6011840456368547434210801 := rfl
  have hBridge15 : (q11EdgeS004G037082F04LogP3 * (q11EdgeS004G037082F04LogY ^ 2)) = N3.frac (16724238424974509596722654366265382299178605027464677213070074877716982598455638869997837761) (1306260476585741925457231607850932341910025550762608188599099633473151497914442716950256087204683201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1306260476585741925457231607850932341910025550762608188599099633473151497914442716950256087204683201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1306260476585741925457231607850932341910025550762608188599099633473151497914442716950256087204683201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16724238424974509596722654366265382299178605027464677213070074877716982598455638869997837761 : Int) * 1306260476585741925457231607850932341910025550762608188599099633473151497914442716950256087204683201 = (16724238424974509596722654366265382299178605027464677213070074877716982598455638869997837761 : Int) * 1306260476585741925457231607850932341910025550762608188599099633473151497914442716950256087204683201 := rfl
  have hBridge19 : (q11EdgeS004G037082F04LogP3 * (q11EdgeS004G037082F04LogY ^ 2)) = q11EdgeS004G037082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082F04LogY ^ 2) 3 q11EdgeS004G037082F04LogP3 q11EdgeS004G037082F04LogP4 q11EdgeS004G037082F04LogP3_exact hBridge19
theorem q11EdgeS004G037082F04LogP5_exact : (q11EdgeS004G037082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G037082F04LogP5 := by
  have hBridge1 : q11EdgeS004G037082F04LogP5 = N3.frac (1069505292198344910962965020706429536601077476897387797575357444230589741785374292359516943703690408730301680560049) (7853029579693423007295774560178395239858981167353464524511916428870558758370795646741504508401246046193376815950290657454001) := rfl
  have hBridge2 : q11EdgeS004G037082F04LogP4 = N3.frac (16724238424974509596722654366265382299178605027464677213070074877716982598455638869997837761) (1306260476585741925457231607850932341910025550762608188599099633473151497914442716950256087204683201) := rfl
  have hBridge3 : q11EdgeS004G037082F04LogY = N3.frac (252882219047) (2451905474599) := rfl
  have hInt4 : (2451905474599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2451905474599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6011840456368547434210801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (252882219047 : Int) * (252882219047 : Int) * (6011840456368547434210801 : Int) = (63949416710134889588209 : Int) * 2451905474599 * 2451905474599 := rfl
  have hBridge8 : (q11EdgeS004G037082F04LogY * q11EdgeS004G037082F04LogY) = N3.frac (63949416710134889588209) (6011840456368547434210801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082F04LogY ^ 2) = (q11EdgeS004G037082F04LogY * q11EdgeS004G037082F04LogY) := pow_two q11EdgeS004G037082F04LogY
  have hBridge10 : (q11EdgeS004G037082F04LogY ^ 2) = N3.frac (63949416710134889588209) (6011840456368547434210801) := hBridge9.trans hBridge8
  have hInt11 : (1306260476585741925457231607850932341910025550762608188599099633473151497914442716950256087204683201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6011840456368547434210801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7853029579693423007295774560178395239858981167353464524511916428870558758370795646741504508401246046193376815950290657454001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16724238424974509596722654366265382299178605027464677213070074877716982598455638869997837761 : Int) * (63949416710134889588209 : Int) * (7853029579693423007295774560178395239858981167353464524511916428870558758370795646741504508401246046193376815950290657454001 : Int) = (1069505292198344910962965020706429536601077476897387797575357444230589741785374292359516943703690408730301680560049 : Int) * 1306260476585741925457231607850932341910025550762608188599099633473151497914442716950256087204683201 * 6011840456368547434210801 := rfl
  have hBridge15 : (q11EdgeS004G037082F04LogP4 * (q11EdgeS004G037082F04LogY ^ 2)) = N3.frac (1069505292198344910962965020706429536601077476897387797575357444230589741785374292359516943703690408730301680560049) (7853029579693423007295774560178395239858981167353464524511916428870558758370795646741504508401246046193376815950290657454001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7853029579693423007295774560178395239858981167353464524511916428870558758370795646741504508401246046193376815950290657454001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7853029579693423007295774560178395239858981167353464524511916428870558758370795646741504508401246046193376815950290657454001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1069505292198344910962965020706429536601077476897387797575357444230589741785374292359516943703690408730301680560049 : Int) * 7853029579693423007295774560178395239858981167353464524511916428870558758370795646741504508401246046193376815950290657454001 = (1069505292198344910962965020706429536601077476897387797575357444230589741785374292359516943703690408730301680560049 : Int) * 7853029579693423007295774560178395239858981167353464524511916428870558758370795646741504508401246046193376815950290657454001 := rfl
  have hBridge19 : (q11EdgeS004G037082F04LogP4 * (q11EdgeS004G037082F04LogY ^ 2)) = q11EdgeS004G037082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082F04LogY ^ 2) 4 q11EdgeS004G037082F04LogP4 q11EdgeS004G037082F04LogP5 q11EdgeS004G037082F04LogP4_exact hBridge19
theorem q11EdgeS004G037082F04LogP6_exact : (q11EdgeS004G037082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G037082F04LogP6 := by
  have hBridge1 : q11EdgeS004G037082F04LogP6 = N3.frac (68394239604486535811930478451700386133647262043577244211980054179265290140782446938530766945968218728242633208695132971249875670106862241) (47211160932259810414759456703180457336699229437785672406261499851753246108413002361655386790881276902314854105985129020537981090402438262465394864801) := rfl
  have hBridge2 : q11EdgeS004G037082F04LogP5 = N3.frac (1069505292198344910962965020706429536601077476897387797575357444230589741785374292359516943703690408730301680560049) (7853029579693423007295774560178395239858981167353464524511916428870558758370795646741504508401246046193376815950290657454001) := rfl
  have hBridge3 : q11EdgeS004G037082F04LogY = N3.frac (252882219047) (2451905474599) := rfl
  have hInt4 : (2451905474599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2451905474599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6011840456368547434210801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (252882219047 : Int) * (252882219047 : Int) * (6011840456368547434210801 : Int) = (63949416710134889588209 : Int) * 2451905474599 * 2451905474599 := rfl
  have hBridge8 : (q11EdgeS004G037082F04LogY * q11EdgeS004G037082F04LogY) = N3.frac (63949416710134889588209) (6011840456368547434210801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082F04LogY ^ 2) = (q11EdgeS004G037082F04LogY * q11EdgeS004G037082F04LogY) := pow_two q11EdgeS004G037082F04LogY
  have hBridge10 : (q11EdgeS004G037082F04LogY ^ 2) = N3.frac (63949416710134889588209) (6011840456368547434210801) := hBridge9.trans hBridge8
  have hInt11 : (7853029579693423007295774560178395239858981167353464524511916428870558758370795646741504508401246046193376815950290657454001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6011840456368547434210801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (47211160932259810414759456703180457336699229437785672406261499851753246108413002361655386790881276902314854105985129020537981090402438262465394864801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1069505292198344910962965020706429536601077476897387797575357444230589741785374292359516943703690408730301680560049 : Int) * (63949416710134889588209 : Int) * (47211160932259810414759456703180457336699229437785672406261499851753246108413002361655386790881276902314854105985129020537981090402438262465394864801 : Int) = (68394239604486535811930478451700386133647262043577244211980054179265290140782446938530766945968218728242633208695132971249875670106862241 : Int) * 7853029579693423007295774560178395239858981167353464524511916428870558758370795646741504508401246046193376815950290657454001 * 6011840456368547434210801 := rfl
  have hBridge15 : (q11EdgeS004G037082F04LogP5 * (q11EdgeS004G037082F04LogY ^ 2)) = N3.frac (68394239604486535811930478451700386133647262043577244211980054179265290140782446938530766945968218728242633208695132971249875670106862241) (47211160932259810414759456703180457336699229437785672406261499851753246108413002361655386790881276902314854105985129020537981090402438262465394864801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (47211160932259810414759456703180457336699229437785672406261499851753246108413002361655386790881276902314854105985129020537981090402438262465394864801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (47211160932259810414759456703180457336699229437785672406261499851753246108413002361655386790881276902314854105985129020537981090402438262465394864801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68394239604486535811930478451700386133647262043577244211980054179265290140782446938530766945968218728242633208695132971249875670106862241 : Int) * 47211160932259810414759456703180457336699229437785672406261499851753246108413002361655386790881276902314854105985129020537981090402438262465394864801 = (68394239604486535811930478451700386133647262043577244211980054179265290140782446938530766945968218728242633208695132971249875670106862241 : Int) * 47211160932259810414759456703180457336699229437785672406261499851753246108413002361655386790881276902314854105985129020537981090402438262465394864801 := rfl
  have hBridge19 : (q11EdgeS004G037082F04LogP5 * (q11EdgeS004G037082F04LogY ^ 2)) = q11EdgeS004G037082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082F04LogY ^ 2) 5 q11EdgeS004G037082F04LogP5 q11EdgeS004G037082F04LogP6 q11EdgeS004G037082F04LogP5_exact hBridge19
def q11EdgeS004G037082F04LogPositive : QI := ⟨((4038226975035 : Rat) / 1099511627776), ((4038226975037 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G037082F04LogPositive_exact : logPos q11EdgeS004G037082F04LogArgument q11EdgeS004G037082F04LogK = q11EdgeS004G037082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G037082F04LogArgument q11EdgeS004G037082F04LogK q11EdgeS004G037082F04LogDown q11EdgeS004G037082F04LogUp q11EdgeS004G037082F04LogY q11EdgeS004G037082F04LogH0 q11EdgeS004G037082F04LogP6 q11EdgeS004G037082F04LogPositive
    q11EdgeS004G037082F04LogDown_exact q11EdgeS004G037082F04LogUp_exact q11EdgeS004G037082F04LogY_exact q11EdgeS004G037082F04LogH0_exact q11EdgeS004G037082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G037082F04LogDown = N3.frac (1352393846823) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G037082F04LogUp = N3.frac (169049230853) (137438953472) := rfl
  have hBridge6 : q11EdgeS004G037082F04LogY = N3.frac (252882219047) (2451905474599) := rfl
  have hBridge7 : q11EdgeS004G037082F04LogH0 = N3.frac (3901121493398379060225308016031064445567833699996328486763619011962869882231822647937974078126183735086956943578811321257998324) (3887249641948244388611408407288305643730195677839964939633398632290926585393543845137044731658616792865721523895393875439730495) := rfl
  have hBridge8 : q11EdgeS004G037082F04LogP6 = N3.frac (68394239604486535811930478451700386133647262043577244211980054179265290140782446938530766945968218728242633208695132971249875670106862241) (47211160932259810414759456703180457336699229437785672406261499851753246108413002361655386790881276902314854105985129020537981090402438262465394864801) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1352393846823 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1352393846822 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G037082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2451905474599 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2451905474598 rfl
  have hInt15 : (0 : Int) * 2451905474599 ≤ (252882219047 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 252882219047 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G037082F04LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2451905474599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3887249641948244388611408407288305643730195677839964939633398632290926585393543845137044731658616792865721523895393875439730495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (9531168678225902976653093921458051740012855642181337742481348658578641836000823622801261020973713407959298210325305239390090289163628196505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (252882219047 : Int) * (3901121493398379060225308016031064445567833699996328486763619011962869882231822647937974078126183735086956943578811321257998324 : Int) * (9531168678225902976653093921458051740012855642181337742481348658578641836000823622801261020973713407959298210325305239390090289163628196505 : Int) = (986524260022528657942634346883012626680658530019740023485523543093648174989306868089906323694113486602428465398754584650248619770526877228 : Int) * 2451905474599 * 3887249641948244388611408407288305643730195677839964939633398632290926585393543845137044731658616792865721523895393875439730495 := rfl
  have hBridge21 : (q11EdgeS004G037082F04LogY * q11EdgeS004G037082F04LogH0) = N3.frac (986524260022528657942634346883012626680658530019740023485523543093648174989306868089906323694113486602428465398754584650248619770526877228) (9531168678225902976653093921458051740012855642181337742481348658578641836000823622801261020973713407959298210325305239390090289163628196505) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (9531168678225902976653093921458051740012855642181337742481348658578641836000823622801261020973713407959298210325305239390090289163628196505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (9531168678225902976653093921458051740012855642181337742481348658578641836000823622801261020973713407959298210325305239390090289163628196505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (986524260022528657942634346883012626680658530019740023485523543093648174989306868089906323694113486602428465398754584650248619770526877228 : Int) * (9531168678225902976653093921458051740012855642181337742481348658578641836000823622801261020973713407959298210325305239390090289163628196505 : Int) = (1973048520045057315885268693766025253361317060039480046971047086187296349978613736179812647388226973204856930797509169300497239541053754456 : Int) * 1 * 9531168678225902976653093921458051740012855642181337742481348658578641836000823622801261020973713407959298210325305239390090289163628196505 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G037082F04LogY * q11EdgeS004G037082F04LogH0)) = N3.frac (1973048520045057315885268693766025253361317060039480046971047086187296349978613736179812647388226973204856930797509169300497239541053754456) (9531168678225902976653093921458051740012855642181337742481348658578641836000823622801261020973713407959298210325305239390090289163628196505) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2451905474599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (47211160932259810414759456703180457336699229437785672406261499851753246108413002361655386790881276902314854105985129020537981090402438262465394864801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (115757303951982257744574548722235071118881395694771471044916941133314611041687232362257158988780672808633438918462911617538426543768477911837010923793833344689799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (252882219047 : Int) * (68394239604486535811930478451700386133647262043577244211980054179265290140782446938530766945968218728242633208695132971249875670106862241 : Int) * (115757303951982257744574548722235071118881395694771471044916941133314611041687232362257158988780672808633438918462911617538426543768477911837010923793833344689799 : Int) = (17295687081214766793154813247758410455863468337135709530278552962555892906905356214682191951179242301935861336445319081078403012579479447126415304327 : Int) * 2451905474599 * 47211160932259810414759456703180457336699229437785672406261499851753246108413002361655386790881276902314854105985129020537981090402438262465394864801 := rfl
  have hBridge31 : (q11EdgeS004G037082F04LogY * q11EdgeS004G037082F04LogP6) = N3.frac (17295687081214766793154813247758410455863468337135709530278552962555892906905356214682191951179242301935861336445319081078403012579479447126415304327) (115757303951982257744574548722235071118881395694771471044916941133314611041687232362257158988780672808633438918462911617538426543768477911837010923793833344689799) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2451905474599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2451905474599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (6011840456368547434210801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (252882219047 : Int) * (252882219047 : Int) * (6011840456368547434210801 : Int) = (63949416710134889588209 : Int) * 2451905474599 * 2451905474599 := rfl
  have hBridge36 : (q11EdgeS004G037082F04LogY * q11EdgeS004G037082F04LogY) = N3.frac (63949416710134889588209) (6011840456368547434210801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G037082F04LogY ^ 2) = (q11EdgeS004G037082F04LogY * q11EdgeS004G037082F04LogY) := pow_two q11EdgeS004G037082F04LogY
  have hBridge38 : (q11EdgeS004G037082F04LogY ^ 2) = N3.frac (63949416710134889588209) (6011840456368547434210801) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (6011840456368547434210801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (6011840456368547434210801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 6011840456368547434210801 - (63949416710134889588209 : Int) * 1) * (6011840456368547434210801 : Int) = (5947891039658412544622592 : Int) * 1 * 6011840456368547434210801 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G037082F04LogY ^ 2)) = N3.frac (5947891039658412544622592) (6011840456368547434210801) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (115757303951982257744574548722235071118881395694771471044916941133314611041687232362257158988780672808633438918462911617538426543768477911837010923793833344689799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6011840456368547434210801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (114525965209480330818537832529969845089210822030514891710159101865296766310611121701064774444632000989797341021321369433355948561461563131313324818458485989572608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5947891039658412544622592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (17295687081214766793154813247758410455863468337135709530278552962555892906905356214682191951179242301935861336445319081078403012579479447126415304327 : Int) * 6011840456368547434210801 * (114525965209480330818537832529969845089210822030514891710159101865296766310611121701064774444632000989797341021321369433355948561461563131313324818458485989572608 : Int) = (17295687081214766793154813247758410455863468337135709530278552962555892906905356214682191951179242301935861336445319081078403012579479447126415304327 : Int) * 115757303951982257744574548722235071118881395694771471044916941133314611041687232362257158988780672808633438918462911617538426543768477911837010923793833344689799 * (5947891039658412544622592 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G037082F04LogY * q11EdgeS004G037082F04LogP6) / ((1 : Rat) - (q11EdgeS004G037082F04LogY ^ 2))) = N3.frac (17295687081214766793154813247758410455863468337135709530278552962555892906905356214682191951179242301935861336445319081078403012579479447126415304327) (114525965209480330818537832529969845089210822030514891710159101865296766310611121701064774444632000989797341021321369433355948561461563131313324818458485989572608) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (114525965209480330818537832529969845089210822030514891710159101865296766310611121701064774444632000989797341021321369433355948561461563131313324818458485989572608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (57262982604740165409268916264984922544605411015257445855079550932648383155305560850532387222316000494898670510660684716677974280730781565656662409229242994786304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (17295687081214766793154813247758410455863468337135709530278552962555892906905356214682191951179242301935861336445319081078403012579479447126415304327 : Int) * (57262982604740165409268916264984922544605411015257445855079550932648383155305560850532387222316000494898670510660684716677974280730781565656662409229242994786304 : Int) = (17295687081214766793154813247758410455863468337135709530278552962555892906905356214682191951179242301935861336445319081078403012579479447126415304327 : Int) * 1 * 114525965209480330818537832529969845089210822030514891710159101865296766310611121701064774444632000989797341021321369433355948561461563131313324818458485989572608 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G037082F04LogY * q11EdgeS004G037082F04LogP6) / ((1 : Rat) - (q11EdgeS004G037082F04LogY ^ 2)))) = N3.frac (17295687081214766793154813247758410455863468337135709530278552962555892906905356214682191951179242301935861336445319081078403012579479447126415304327) (57262982604740165409268916264984922544605411015257445855079550932648383155305560850532387222316000494898670510660684716677974280730781565656662409229242994786304) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS004G037082F04LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS004G037082F04LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS004G037082F04LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G037082F04LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((169049230853 : Int) * 1099511627776 - (1352393846823 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS004G037082F04LogUp - q11EdgeS004G037082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1352393846823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1352393846823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1352393846823 : Int) = (1 : Int) * 1099511627776 * (1352393846823 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G037082F04LogUp - q11EdgeS004G037082F04LogDown) / q11EdgeS004G037082F04LogDown) = N3.frac (1) (1352393846823) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (9531168678225902976653093921458051740012855642181337742481348658578641836000823622801261020973713407959298210325305239390090289163628196505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (57262982604740165409268916264984922544605411015257445855079550932648383155305560850532387222316000494898670510660684716677974280730781565656662409229242994786304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (9448392129782127292529371183722512219859892817517478566088125903886983220625417540337843891682140081658280634259012978251865756320578958333349297522825094139740160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((1973048520045057315885268693766025253361317060039480046971047086187296349978613736179812647388226973204856930797509169300497239541053754456 : Int) * 57262982604740165409268916264984922544605411015257445855079550932648383155305560850532387222316000494898670510660684716677974280730781565656662409229242994786304 - (17295687081214766793154813247758410455863468337135709530278552962555892906905356214682191951179242301935861336445319081078403012579479447126415304327 : Int) * 9531168678225902976653093921458051740012855642181337742481348658578641836000823622801261020973713407959298210325305239390090289163628196505) * (9448392129782127292529371183722512219859892817517478566088125903886983220625417540337843891682140081658280634259012978251865756320578958333349297522825094139740160 : Int) = (1955912935528360908655280800467112866532981396453065005862758268858841906001072891140539343367357827972918932154765350257276468450292066074672134567302480667831037 : Int) * 9531168678225902976653093921458051740012855642181337742481348658578641836000823622801261020973713407959298210325305239390090289163628196505 * 57262982604740165409268916264984922544605411015257445855079550932648383155305560850532387222316000494898670510660684716677974280730781565656662409229242994786304 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G037082F04LogY * q11EdgeS004G037082F04LogH0)) - ((2 : Rat) * ((q11EdgeS004G037082F04LogY * q11EdgeS004G037082F04LogP6) / ((1 : Rat) - (q11EdgeS004G037082F04LogY ^ 2))))) = N3.frac (1955912935528360908655280800467112866532981396453065005862758268858841906001072891140539343367357827972918932154765350257276468450292066074672134567302480667831037) (9448392129782127292529371183722512219859892817517478566088125903886983220625417540337843891682140081658280634259012978251865756320578958333349297522825094139740160) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G037082F04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (9448392129782127292529371183722512219859892817517478566088125903886983220625417540337843891682140081658280634259012978251865756320578958333349297522825094139740160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (180213778110163255549037383722734684369275909757947512933504598691692032253750181967503431161539842255750286755733737530743899465953425566355691862541677363200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((1955912935528360908655280800467112866532981396453065005862758268858841906001072891140539343367357827972918932154765350257276468450292066074672134567302480667831037 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 9448392129782127292529371183722512219859892817517478566088125903886983220625417540337843891682140081658280634259012978251865756320578958333349297522825094139740160) * (180213778110163255549037383722734684369275909757947512933504598691692032253750181967503431161539842255750286755733737530743899465953425566355691862541677363200000000000000000000 : Int) = (661879439610379274707109999740198425392910636870681675535226841834055231268471737395058365855452108021124848590191164180805149560021835024977331229680492286788894099693084461897 : Int) * 9448392129782127292529371183722512219859892817517478566088125903886983220625417540337843891682140081658280634259012978251865756320578958333349297522825094139740160 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G037082F04LogY * q11EdgeS004G037082F04LogH0)) - ((2 : Rat) * ((q11EdgeS004G037082F04LogY * q11EdgeS004G037082F04LogP6) / ((1 : Rat) - (q11EdgeS004G037082F04LogY ^ 2))))) + ((q11EdgeS004G037082F04LogK : Rat) * L2.lo)) = N3.frac (661879439610379274707109999740198425392910636870681675535226841834055231268471737395058365855452108021124848590191164180805149560021835024977331229680492286788894099693084461897) (180213778110163255549037383722734684369275909757947512933504598691692032253750181967503431161539842255750286755733737530743899465953425566355691862541677363200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (9531168678225902976653093921458051740012855642181337742481348658578641836000823622801261020973713407959298210325305239390090289163628196505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (57262982604740165409268916264984922544605411015257445855079550932648383155305560850532387222316000494898670510660684716677974280730781565656662409229242994786304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (9448392129782127292529371183722512219859892817517478566088125903886983220625417540337843891682140081658280634259012978251865756320578958333349297522825094139740160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((1973048520045057315885268693766025253361317060039480046971047086187296349978613736179812647388226973204856930797509169300497239541053754456 : Int) * 57262982604740165409268916264984922544605411015257445855079550932648383155305560850532387222316000494898670510660684716677974280730781565656662409229242994786304 + (17295687081214766793154813247758410455863468337135709530278552962555892906905356214682191951179242301935861336445319081078403012579479447126415304327 : Int) * 9531168678225902976653093921458051740012855642181337742481348658578641836000823622801261020973713407959298210325305239390090289163628196505) * (9448392129782127292529371183722512219859892817517478566088125903886983220625417540337843891682140081658280634259012978251865756320578958333349297522825094139740160 : Int) = (1955912935534068485392081673508853954904741671903499950414013053003833828478716335799818110918202951316808082114404184498303423747047939068823362784854197718258947 : Int) * 9531168678225902976653093921458051740012855642181337742481348658578641836000823622801261020973713407959298210325305239390090289163628196505 * 57262982604740165409268916264984922544605411015257445855079550932648383155305560850532387222316000494898670510660684716677974280730781565656662409229242994786304 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G037082F04LogY * q11EdgeS004G037082F04LogH0)) + ((2 : Rat) * ((q11EdgeS004G037082F04LogY * q11EdgeS004G037082F04LogP6) / ((1 : Rat) - (q11EdgeS004G037082F04LogY ^ 2))))) = N3.frac (1955912935534068485392081673508853954904741671903499950414013053003833828478716335799818110918202951316808082114404184498303423747047939068823362784854197718258947) (9448392129782127292529371183722512219859892817517478566088125903886983220625417540337843891682140081658280634259012978251865756320578958333349297522825094139740160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (9448392129782127292529371183722512219859892817517478566088125903886983220625417540337843891682140081658280634259012978251865756320578958333349297522825094139740160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1352393846823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (9448392129782127292529371183722512219859892817517478566088125903886983220625417540337843891682140081658280634259012978251865756320578958333349297522825094139740160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((1955912935534068485392081673508853954904741671903499950414013053003833828478716335799818110918202951316808082114404184498303423747047939068823362784854197718258947 : Int) * 1352393846823 + (1 : Int) * 9448392129782127292529371183722512219859892817517478566088125903886983220625417540337843891682140081658280634259012978251865756320578958333349297522825094139740160) * (9448392129782127292529371183722512219859892817517478566088125903886983220625417540337843891682140081658280634259012978251865756320578958333349297522825094139740160 : Int) = (1955912935541054905917417532808658812919440974279475393119546991982903756991325400167557150131258209939552260318199280718029677063211845420344637032823040214340867 : Int) * 9448392129782127292529371183722512219859892817517478566088125903886983220625417540337843891682140081658280634259012978251865756320578958333349297522825094139740160 * 1352393846823 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G037082F04LogY * q11EdgeS004G037082F04LogH0)) + ((2 : Rat) * ((q11EdgeS004G037082F04LogY * q11EdgeS004G037082F04LogP6) / ((1 : Rat) - (q11EdgeS004G037082F04LogY ^ 2))))) + ((q11EdgeS004G037082F04LogUp - q11EdgeS004G037082F04LogDown) / q11EdgeS004G037082F04LogDown)) = N3.frac (1955912935541054905917417532808658812919440974279475393119546991982903756991325400167557150131258209939552260318199280718029677063211845420344637032823040214340867) (9448392129782127292529371183722512219859892817517478566088125903886983220625417540337843891682140081658280634259012978251865756320578958333349297522825094139740160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G037082F04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (9448392129782127292529371183722512219859892817517478566088125903886983220625417540337843891682140081658280634259012978251865756320578958333349297522825094139740160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (180213778110163255549037383722734684369275909757947512933504598691692032253750181967503431161539842255750286755733737530743899465953425566355691862541677363200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((1955912935541054905917417532808658812919440974279475393119546991982903756991325400167557150131258209939552260318199280718029677063211845420344637032823040214340867 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 9448392129782127292529371183722512219859892817517478566088125903886983220625417540337843891682140081658280634259012978251865756320578958333349297522825094139740160) * (180213778110163255549037383722734684369275909757947512933504598691692032253750181967503431161539842255750286755733737530743899465953425566355691862541677363200000000000000000000 : Int) = (661879439610621393491239689776790080796984474794590346882961067816943438586218722612085128300273036016202411830659086980278809300168755119218126961170121161342127751571710817463 : Int) * 9448392129782127292529371183722512219859892817517478566088125903886983220625417540337843891682140081658280634259012978251865756320578958333349297522825094139740160 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G037082F04LogY * q11EdgeS004G037082F04LogH0)) + ((2 : Rat) * ((q11EdgeS004G037082F04LogY * q11EdgeS004G037082F04LogP6) / ((1 : Rat) - (q11EdgeS004G037082F04LogY ^ 2))))) + ((q11EdgeS004G037082F04LogUp - q11EdgeS004G037082F04LogDown) / q11EdgeS004G037082F04LogDown)) + ((q11EdgeS004G037082F04LogK : Rat) * L2.hi)) = N3.frac (661879439610621393491239689776790080796984474794590346882961067816943438586218722612085128300273036016202411830659086980278809300168755119218126961170121161342127751571710817463) (180213778110163255549037383722734684369275909757947512933504598691692032253750181967503431161539842255750286755733737530743899465953425566355691862541677363200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (180213778110163255549037383722734684369275909757947512933504598691692032253750181967503431161539842255750286755733737530743899465953425566355691862541677363200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (4038226975035 : Int) * 180213778110163255549037383722734684369275909757947512933504598691692032253750181967503431161539842255750286755733737530743899465953425566355691862541677363200000000000000000000 ≤ (661879439610379274707109999740198425392910636870681675535226841834055231268471737395058365855452108021124848590191164180805149560021835024977331229680492286788894099693084461897 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41545112151869278243076186574712761054027674704526218356626609212242389879248329806292389648017147982150824778948113345484345394777858920074993630198543920425318710623518851072 rfl
  have hInt114 : (661879439610379274707109999740198425392910636870681675535226841834055231268471737395058365855452108021124848590191164180805149560021835024977331229680492286788894099693084461897 : Int) * 1099511627776 < ((4038226975035 : Int)+1) * 180213778110163255549037383722734684369275909757947512933504598691692032253750181967503431161539842255750286755733737530743899465953425566355691862541677363200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 138668665958293977305961197148021923315248235053421294576877989479449642374501852161211041513522694273599461976785624185259554071175566646280698232343133442774681289376481148927 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G037082F04LogY * q11EdgeS004G037082F04LogH0)) - ((2 : Rat) * ((q11EdgeS004G037082F04LogY * q11EdgeS004G037082F04LogP6) / ((1 : Rat) - (q11EdgeS004G037082F04LogY ^ 2))))) + ((q11EdgeS004G037082F04LogK : Rat) * L2.lo))) = N3.frac (4038226975035) 1099511627776 := root129_rdn_cert (4038226975035 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (180213778110163255549037383722734684369275909757947512933504598691692032253750181967503431161539842255750286755733737530743899465953425566355691862541677363200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((4038226975037 : Int)-1) * 180213778110163255549037383722734684369275909757947512933504598691692032253750181967503431161539842255750286755733737530743899465953425566355691862541677363200000000000000000000 < (661879439610621393491239689776790080796984474794590346882961067816943438586218722612085128300273036016202411830659086980278809300168755119218126961170121161342127751571710817463 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 127543752495287470317258839203670634097175426855249245295968360291092926515202354499112879185096979628867651186000832739637736140525070989393766889813703898754703301890736652287 rfl
  have hInt118 : (661879439610621393491239689776790080796984474794590346882961067816943438586218722612085128300273036016202411830659086980278809300168755119218126961170121161342127751571710817463 : Int) * 1099511627776 ≤ (4038226975037 : Int) * 180213778110163255549037383722734684369275909757947512933504598691692032253750181967503431161539842255750286755733737530743899465953425566355691862541677363200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52670025614875785231778544519064050272100482902698267637536238400599105738547827468390551976442862626882635569732904791106163325428354576961924972727973464445296698109263347712 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G037082F04LogY * q11EdgeS004G037082F04LogH0)) + ((2 : Rat) * ((q11EdgeS004G037082F04LogY * q11EdgeS004G037082F04LogP6) / ((1 : Rat) - (q11EdgeS004G037082F04LogY ^ 2))))) + ((q11EdgeS004G037082F04LogUp - q11EdgeS004G037082F04LogDown) / q11EdgeS004G037082F04LogDown)) + ((q11EdgeS004G037082F04LogK : Rat) * L2.hi))) = N3.frac (4038226975037) 1099511627776 := root129_rup_cert (4038226975037 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G037082F04LogPositive.lo = N3.frac (4038226975035) (1099511627776) := rfl
  have hBridge121 : q11EdgeS004G037082F04LogPositive.hi = N3.frac (4038226975037) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (4038226975035 : Int) * 1099511627776 = (4038226975035 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G037082F04LogY * q11EdgeS004G037082F04LogH0)) - ((2 : Rat) * ((q11EdgeS004G037082F04LogY * q11EdgeS004G037082F04LogP6) / ((1 : Rat) - (q11EdgeS004G037082F04LogY ^ 2))))) + ((q11EdgeS004G037082F04LogK : Rat) * L2.lo))) = q11EdgeS004G037082F04LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (4038226975037 : Int) * 1099511627776 = (4038226975037 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G037082F04LogY * q11EdgeS004G037082F04LogH0)) + ((2 : Rat) * ((q11EdgeS004G037082F04LogY * q11EdgeS004G037082F04LogP6) / ((1 : Rat) - (q11EdgeS004G037082F04LogY ^ 2))))) + ((q11EdgeS004G037082F04LogUp - q11EdgeS004G037082F04LogDown) / q11EdgeS004G037082F04LogDown)) + ((q11EdgeS004G037082F04LogK : Rat) * L2.hi))) = q11EdgeS004G037082F04LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G037082F04LogValue : QI := ⟨((4038226975035 : Rat) / 1099511627776), ((4038226975037 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G037082F04LogValue_exact : logI q11EdgeS004G037082F04LogArgument = q11EdgeS004G037082F04LogValue := by
  refine q11LogI082_exact q11EdgeS004G037082F04LogArgument q11EdgeS004G037082F04LogK q11EdgeS004G037082F04LogPositive q11EdgeS004G037082F04LogValue q11EdgeS004G037082F04LogK_exact q11EdgeS004G037082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G037082F04LogArgument = N3.frac (1901793774512557578622767678543100111893456841) (48318126169862809623498142125536946025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (48318126169862809623498142125536946025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48318126169862809623498142125536946024999999 rfl
  have hInt7 : (0 : Int) * 48318126169862809623498142125536946025000000 < (1901793774512557578622767678543100111893456841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1901793774512557578622767678543100111893456840 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G037082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G037082F04LogPositive.lo = N3.frac (4038226975035) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G037082F04LogPositive.hi = N3.frac (4038226975037) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G037082F04LogValue.lo = N3.frac (4038226975035) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G037082F04LogValue.hi = N3.frac (4038226975037) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4038226975035 : Int) * 1099511627776 = (4038226975035 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G037082F04LogPositive.lo = q11EdgeS004G037082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4038226975037 : Int) * 1099511627776 = (4038226975037 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G037082F04LogPositive.hi = q11EdgeS004G037082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G037082F04AtanMagnitude : Rat := ((43018999583979665424221 : Rat) / 7152583400850000000000)
def q11EdgeS004G037082F04AtanReduced : Rat := ((7152583400850000000000 : Rat) / 43018999583979665424221)
def q11EdgeS004G037082F04AtanRatio : Rat := ((-14408665980579665424221 : Rat) / 179228581736768661696884)
def q11EdgeS004G037082F04AtanDown : Rat := ((-11049085777 : Rat) / 137438953472)
def q11EdgeS004G037082F04AtanUp : Rat := ((-88392686215 : Rat) / 1099511627776)
def q11EdgeS004G037082F04AtanIndex : Nat := 1
theorem q11EdgeS004G037082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G037082F04AtanArgument = q11EdgeS004G037082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS004G037082F04AtanArgument = N3.frac (43018999583979665424221) (7152583400850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (7152583400850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7152583400849999999999 rfl
  have hInt5 : (0 : Int) * 7152583400850000000000 ≤ (43018999583979665424221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43018999583979665424221 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G037082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G037082F04AtanMagnitude = N3.frac (43018999583979665424221) (7152583400850000000000) := rfl
  have hInt8 : (7152583400850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7152583400850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (43018999583979665424221 : Int) * 7152583400850000000000 = (43018999583979665424221 : Int) * 7152583400850000000000 := rfl
  have hBridge11 : q11EdgeS004G037082F04AtanArgument = q11EdgeS004G037082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G037082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS004G037082F04AtanMagnitude = q11EdgeS004G037082F04AtanReduced := by
  have hBridge1 : q11EdgeS004G037082F04AtanMagnitude = N3.frac (43018999583979665424221) (7152583400850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (7152583400850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7152583400849999999999 rfl
  have hInt5 : (1 : Int) * 7152583400850000000000 < (43018999583979665424221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35866416183129665424220 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G037082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (7152583400850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (43018999583979665424221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (43018999583979665424221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 7152583400850000000000 * (43018999583979665424221 : Int) = (7152583400850000000000 : Int) * 1 * (43018999583979665424221 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G037082F04AtanMagnitude) = N3.frac (7152583400850000000000) (43018999583979665424221) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G037082F04AtanReduced = N3.frac (7152583400850000000000) (43018999583979665424221) := rfl
  have hInt14 : (43018999583979665424221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (43018999583979665424221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7152583400850000000000 : Int) * 43018999583979665424221 = (7152583400850000000000 : Int) * 43018999583979665424221 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G037082F04AtanMagnitude) = q11EdgeS004G037082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G037082F04AtanIndex_exact : atIdx q11EdgeS004G037082F04AtanReduced = q11EdgeS004G037082F04AtanIndex := by
  have hBridge1 : q11EdgeS004G037082F04AtanReduced = N3.frac (7152583400850000000000) (43018999583979665424221) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (43018999583979665424221 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43018999583979665424220 rfl
  have hInt12 : (1 : Int) * 43018999583979665424221 ≤ (7152583400850000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14201667622820334575779 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G037082F04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (43018999583979665424221 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43018999583979665424220 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (7152583400850000000000 : Int) * 8 < (3 : Int) * 43018999583979665424221 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 71836331545138996272662 rfl
  have hBridge25 : q11EdgeS004G037082F04AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G037082F04AtanIndex]
theorem q11EdgeS004G037082F04AtanRatio_exact : (q11EdgeS004G037082F04AtanReduced - (q11EdgeS004G037082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS004G037082F04AtanReduced * ((q11EdgeS004G037082F04AtanIndex : Rat) / 4)) = q11EdgeS004G037082F04AtanRatio := by
  have hBridge1 : q11EdgeS004G037082F04AtanReduced = N3.frac (7152583400850000000000) (43018999583979665424221) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G037082F04AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G037082F04AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G037082F04AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G037082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (43018999583979665424221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (172075998335918661696884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((7152583400850000000000 : Int) * 4 - (1 : Int) * 43018999583979665424221) * (172075998335918661696884 : Int) = (-14408665980579665424221 : Int) * 43018999583979665424221 * 4 := rfl
  have hBridge16 : (q11EdgeS004G037082F04AtanReduced - ((q11EdgeS004G037082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (-14408665980579665424221) (172075998335918661696884) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (43018999583979665424221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (43018999583979665424221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7152583400850000000000 : Int) * (1 : Int) * (43018999583979665424221 : Int) = (1788145850212500000000 : Int) * 43018999583979665424221 * 4 := rfl
  have hBridge22 : (q11EdgeS004G037082F04AtanReduced * ((q11EdgeS004G037082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (1788145850212500000000) (43018999583979665424221) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (43018999583979665424221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (43018999583979665424221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 43018999583979665424221 + (1788145850212500000000 : Int) * 1) * (43018999583979665424221 : Int) = (44807145434192165424221 : Int) * 1 * 43018999583979665424221 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G037082F04AtanReduced * ((q11EdgeS004G037082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (44807145434192165424221) (43018999583979665424221) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (172075998335918661696884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (43018999583979665424221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (179228581736768661696884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (44807145434192165424221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-14408665980579665424221 : Int) * 43018999583979665424221 * (179228581736768661696884 : Int) = (-14408665980579665424221 : Int) * 172075998335918661696884 * (44807145434192165424221 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G037082F04AtanReduced - ((q11EdgeS004G037082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G037082F04AtanReduced * ((q11EdgeS004G037082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-14408665980579665424221) (179228581736768661696884) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G037082F04AtanRatio = N3.frac (-14408665980579665424221) (179228581736768661696884) := rfl
  have hInt35 : (179228581736768661696884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (179228581736768661696884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-14408665980579665424221 : Int) * 179228581736768661696884 = (-14408665980579665424221 : Int) * 179228581736768661696884 := rfl
  have hBridge38 : ((q11EdgeS004G037082F04AtanReduced - ((q11EdgeS004G037082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G037082F04AtanReduced * ((q11EdgeS004G037082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G037082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G037082F04AtanDown_exact : rdn q11EdgeS004G037082F04AtanRatio = q11EdgeS004G037082F04AtanDown := by
  have hBridge1 : q11EdgeS004G037082F04AtanRatio = N3.frac (-14408665980579665424221) (179228581736768661696884) := rfl
  have hInt2 : 0 < (179228581736768661696884 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-88392686216 : Int) * 179228581736768661696884 ≤ (-14408665980579665424221 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9077488524228230188448 rfl
  have hInt4 : (-14408665980579665424221 : Int) * 1099511627776 < ((-88392686216 : Int)+1) * 179228581736768661696884 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 170151093212540431508435 rfl
  have hBridge5 : (rdn q11EdgeS004G037082F04AtanRatio) = N3.frac (-88392686216) 1099511627776 := root129_rdn_cert (-88392686216 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G037082F04AtanDown = N3.frac (-11049085777) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-88392686216 : Int) * 137438953472 = (-11049085777 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G037082F04AtanRatio) = q11EdgeS004G037082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G037082F04AtanUp_exact : rup q11EdgeS004G037082F04AtanRatio = q11EdgeS004G037082F04AtanUp := by
  have hBridge1 : q11EdgeS004G037082F04AtanRatio = N3.frac (-14408665980579665424221) (179228581736768661696884) := rfl
  have hInt2 : 0 < (179228581736768661696884 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-88392686215 : Int)-1) * 179228581736768661696884 < (-14408665980579665424221 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9077488524228230188447 rfl
  have hInt4 : (-14408665980579665424221 : Int) * 1099511627776 ≤ (-88392686215 : Int) * 179228581736768661696884 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 170151093212540431508436 rfl
  have hBridge5 : (rup q11EdgeS004G037082F04AtanRatio) = N3.frac (-88392686215) 1099511627776 := root129_rup_cert (-88392686215 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G037082F04AtanUp = N3.frac (-88392686215) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-88392686215 : Int) * 1099511627776 = (-88392686215 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G037082F04AtanRatio) = q11EdgeS004G037082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G037082F04AtanH0 : Rat := ((8315122122109289347391459706252664642231808866892423265958238075914435931435367295113486335659823465837991125263717 : Rat) / (3465 * 2 ^ 370))
def q11EdgeS004G037082F04AtanH1 : Rat := ((146480930463292934840427676518497520641930547595638194650905271005710184105712711711697121467 : Rat) / (3465 * 2 ^ 296))
def q11EdgeS004G037082F04AtanH2 : Rat := ((4649356168671779264481617260765588687111092856539683387240050511228197 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS004G037082F04AtanH3 : Rat := ((35147752009646034325258556361087981693055667455 : Rat) / (693 * 2 ^ 148))
def q11EdgeS004G037082F04AtanH4 : Rat := ((206685384577696856159063 : Rat) / (99 * 2 ^ 74))
def q11EdgeS004G037082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G037082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G037082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G037082F04AtanP1 : Rat := ((122082296507503693729 : Rat) / (1 * 2 ^ 74))
def q11EdgeS004G037082F04AtanP2 : Rat := ((14904087120546048575394242716578633925441 : Rat) / (1 * 2 ^ 148))
def q11EdgeS004G037082F04AtanP3 : Rat := ((1819525183024169649147593595469233415225742074978218285259489 : Rat) / (1 * 2 ^ 222))
def q11EdgeS004G037082F04AtanP4 : Rat := ((222131812896826605479153532635316938683059708020282729670156019895183260747044481 : Rat) / (1 * 2 ^ 296))
def q11EdgeS004G037082F04AtanP5 : Rat := ((27118361845819718650639865263741470282841439358459136867025700945536613725296581699103986027363759649 : Rat) / (1 * 2 ^ 370))
def q11EdgeS004G037082F04AtanP6 : Rat := ((3310671891659138059577226233551487573232729263884775294949716304365184687484479296376889895285182363696386994180064541121 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS004G037082F04AtanH6_exact : hsum (-q11EdgeS004G037082F04AtanDown ^ 2) 6 0 = q11EdgeS004G037082F04AtanH6 := by
  have hBridge1 : q11EdgeS004G037082F04AtanDown = N3.frac (-11049085777) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11049085777 : Int) * (-11049085777 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (122082296507503693729 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G037082F04AtanDown * q11EdgeS004G037082F04AtanDown) = N3.frac (122082296507503693729) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082F04AtanDown ^ 2) = (q11EdgeS004G037082F04AtanDown * q11EdgeS004G037082F04AtanDown) := pow_two q11EdgeS004G037082F04AtanDown
  have hBridge8 : (q11EdgeS004G037082F04AtanDown ^ 2) = N3.frac (122082296507503693729) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G037082F04AtanDown ^ 2)) = N3.frac (-122082296507503693729) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (122082296507503693729) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G037082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G037082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G037082F04AtanH5_exact : hsum (-q11EdgeS004G037082F04AtanDown ^ 2) 5 1 = q11EdgeS004G037082F04AtanH5 := by
  have hBridge1 : q11EdgeS004G037082F04AtanDown = N3.frac (-11049085777) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11049085777 : Int) * (-11049085777 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (122082296507503693729 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G037082F04AtanDown * q11EdgeS004G037082F04AtanDown) = N3.frac (122082296507503693729) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082F04AtanDown ^ 2) = (q11EdgeS004G037082F04AtanDown * q11EdgeS004G037082F04AtanDown) := pow_two q11EdgeS004G037082F04AtanDown
  have hBridge8 : (q11EdgeS004G037082F04AtanDown ^ 2) = N3.frac (122082296507503693729) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G037082F04AtanDown ^ 2)) = N3.frac (-122082296507503693729) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (122082296507503693729) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G037082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G037082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-122082296507503693729 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G037082F04AtanDown ^ 2)) * q11EdgeS004G037082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G037082F04AtanDown ^ 2)) * q11EdgeS004G037082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G037082F04AtanDown ^ 2)) * q11EdgeS004G037082F04AtanH6)) = q11EdgeS004G037082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G037082F04AtanDown ^ 2) 5 0 q11EdgeS004G037082F04AtanH6 q11EdgeS004G037082F04AtanH5 q11EdgeS004G037082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_19a0a11f96bc3033 : q11EdgeS004G037082F04AtanH4 = N3.frac (206685384577696856159063) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS004G037082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082F04AtanH4_exact : hsum (-q11EdgeS004G037082F04AtanDown ^ 2) 4 2 = q11EdgeS004G037082F04AtanH4 := by
  have hBridge1 : q11EdgeS004G037082F04AtanDown = N3.frac (-11049085777) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11049085777 : Int) * (-11049085777 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (122082296507503693729 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G037082F04AtanDown * q11EdgeS004G037082F04AtanDown) = N3.frac (122082296507503693729) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082F04AtanDown ^ 2) = (q11EdgeS004G037082F04AtanDown * q11EdgeS004G037082F04AtanDown) := pow_two q11EdgeS004G037082F04AtanDown
  have hBridge8 : (q11EdgeS004G037082F04AtanDown ^ 2) = N3.frac (122082296507503693729) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G037082F04AtanDown ^ 2)) = N3.frac (-122082296507503693729) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (122082296507503693729) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G037082F04AtanH4 = N3.frac (206685384577696856159063) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_19a0a11f96bc3033
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G037082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-122082296507503693729 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-122082296507503693729 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G037082F04AtanDown ^ 2)) * q11EdgeS004G037082F04AtanH5) = N3.frac (-122082296507503693729) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-122082296507503693729 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (206685384577696856159063 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G037082F04AtanDown ^ 2)) * q11EdgeS004G037082F04AtanH5)) = N3.frac (206685384577696856159063) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (206685384577696856159063 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (206685384577696856159063 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G037082F04AtanDown ^ 2)) * q11EdgeS004G037082F04AtanH5)) = q11EdgeS004G037082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G037082F04AtanDown ^ 2) 4 1 q11EdgeS004G037082F04AtanH5 q11EdgeS004G037082F04AtanH4 q11EdgeS004G037082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_cbf2dd633374d092 : q11EdgeS004G037082F04AtanH3 = N3.frac (35147752009646034325258556361087981693055667455) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS004G037082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082F04AtanH3_exact : hsum (-q11EdgeS004G037082F04AtanDown ^ 2) 3 3 = q11EdgeS004G037082F04AtanH3 := by
  have hBridge1 : q11EdgeS004G037082F04AtanDown = N3.frac (-11049085777) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11049085777 : Int) * (-11049085777 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (122082296507503693729 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G037082F04AtanDown * q11EdgeS004G037082F04AtanDown) = N3.frac (122082296507503693729) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082F04AtanDown ^ 2) = (q11EdgeS004G037082F04AtanDown * q11EdgeS004G037082F04AtanDown) := pow_two q11EdgeS004G037082F04AtanDown
  have hBridge8 : (q11EdgeS004G037082F04AtanDown ^ 2) = N3.frac (122082296507503693729) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G037082F04AtanDown ^ 2)) = N3.frac (-122082296507503693729) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (122082296507503693729) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G037082F04AtanH3 = N3.frac (35147752009646034325258556361087981693055667455) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_cbf2dd633374d092
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G037082F04AtanH4 = N3.frac (206685384577696856159063) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_19a0a11f96bc3033
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-122082296507503693729 : Int) * (206685384577696856159063 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-25232626403781818704860197541003276059615927 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G037082F04AtanDown ^ 2)) * q11EdgeS004G037082F04AtanH4) = N3.frac (-25232626403781818704860197541003276059615927) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-25232626403781818704860197541003276059615927 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35147752009646034325258556361087981693055667455 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G037082F04AtanDown ^ 2)) * q11EdgeS004G037082F04AtanH4)) = N3.frac (35147752009646034325258556361087981693055667455) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35147752009646034325258556361087981693055667455 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35147752009646034325258556361087981693055667455 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G037082F04AtanDown ^ 2)) * q11EdgeS004G037082F04AtanH4)) = q11EdgeS004G037082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G037082F04AtanDown ^ 2) 3 2 q11EdgeS004G037082F04AtanH4 q11EdgeS004G037082F04AtanH3 q11EdgeS004G037082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_9c028b36d4bf7070 : q11EdgeS004G037082F04AtanH2 = N3.frac (4649356168671779264481617260765588687111092856539683387240050511228197) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS004G037082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082F04AtanH2_exact : hsum (-q11EdgeS004G037082F04AtanDown ^ 2) 2 4 = q11EdgeS004G037082F04AtanH2 := by
  have hBridge1 : q11EdgeS004G037082F04AtanDown = N3.frac (-11049085777) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11049085777 : Int) * (-11049085777 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (122082296507503693729 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G037082F04AtanDown * q11EdgeS004G037082F04AtanDown) = N3.frac (122082296507503693729) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082F04AtanDown ^ 2) = (q11EdgeS004G037082F04AtanDown * q11EdgeS004G037082F04AtanDown) := pow_two q11EdgeS004G037082F04AtanDown
  have hBridge8 : (q11EdgeS004G037082F04AtanDown ^ 2) = N3.frac (122082296507503693729) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G037082F04AtanDown ^ 2)) = N3.frac (-122082296507503693729) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (122082296507503693729) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G037082F04AtanH2 = N3.frac (4649356168671779264481617260765588687111092856539683387240050511228197) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_9c028b36d4bf7070
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G037082F04AtanH3 = N3.frac (35147752009646034325258556361087981693055667455) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_cbf2dd633374d092
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-122082296507503693729 : Int) * (35147752009646034325258556361087981693055667455 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-4290918282413815988888620612112465419308482933094159022229992889695 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G037082F04AtanDown ^ 2)) * q11EdgeS004G037082F04AtanH3) = N3.frac (-4290918282413815988888620612112465419308482933094159022229992889695) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-4290918282413815988888620612112465419308482933094159022229992889695 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4649356168671779264481617260765588687111092856539683387240050511228197 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G037082F04AtanDown ^ 2)) * q11EdgeS004G037082F04AtanH3)) = N3.frac (4649356168671779264481617260765588687111092856539683387240050511228197) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4649356168671779264481617260765588687111092856539683387240050511228197 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4649356168671779264481617260765588687111092856539683387240050511228197 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G037082F04AtanDown ^ 2)) * q11EdgeS004G037082F04AtanH3)) = q11EdgeS004G037082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G037082F04AtanDown ^ 2) 2 3 q11EdgeS004G037082F04AtanH3 q11EdgeS004G037082F04AtanH2 q11EdgeS004G037082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_2cc78940a767bab3 : q11EdgeS004G037082F04AtanH1 = N3.frac (146480930463292934840427676518497520641930547595638194650905271005710184105712711711697121467) (((3465 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS004G037082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082F04AtanH1_exact : hsum (-q11EdgeS004G037082F04AtanDown ^ 2) 1 5 = q11EdgeS004G037082F04AtanH1 := by
  have hBridge1 : q11EdgeS004G037082F04AtanDown = N3.frac (-11049085777) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11049085777 : Int) * (-11049085777 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (122082296507503693729 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G037082F04AtanDown * q11EdgeS004G037082F04AtanDown) = N3.frac (122082296507503693729) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082F04AtanDown ^ 2) = (q11EdgeS004G037082F04AtanDown * q11EdgeS004G037082F04AtanDown) := pow_two q11EdgeS004G037082F04AtanDown
  have hBridge8 : (q11EdgeS004G037082F04AtanDown ^ 2) = N3.frac (122082296507503693729) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G037082F04AtanDown ^ 2)) = N3.frac (-122082296507503693729) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (122082296507503693729) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G037082F04AtanH1 = N3.frac (146480930463292934840427676518497520641930547595638194650905271005710184105712711711697121467) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_2cc78940a767bab3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G037082F04AtanH2 = N3.frac (4649356168671779264481617260765588687111092856539683387240050511228197) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_9c028b36d4bf7070
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-122082296507503693729 : Int) * (4649356168671779264481617260765588687111092856539683387240050511228197 : Int) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (-567604078352779512075746613554465358972327072121578441891117682059215970953156765916876613 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G037082F04AtanDown ^ 2)) * q11EdgeS004G037082F04AtanH2) = N3.frac (-567604078352779512075746613554465358972327072121578441891117682059215970953156765916876613) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) + (-567604078352779512075746613554465358972327072121578441891117682059215970953156765916876613 : Int) * 3) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (146480930463292934840427676518497520641930547595638194650905271005710184105712711711697121467 : Int) * 3 * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G037082F04AtanDown ^ 2)) * q11EdgeS004G037082F04AtanH2)) = N3.frac (146480930463292934840427676518497520641930547595638194650905271005710184105712711711697121467) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (146480930463292934840427676518497520641930547595638194650905271005710184105712711711697121467 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) = (146480930463292934840427676518497520641930547595638194650905271005710184105712711711697121467 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G037082F04AtanDown ^ 2)) * q11EdgeS004G037082F04AtanH2)) = q11EdgeS004G037082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G037082F04AtanDown ^ 2) 1 4 q11EdgeS004G037082F04AtanH2 q11EdgeS004G037082F04AtanH1 q11EdgeS004G037082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e86b3b05cd592da3 : q11EdgeS004G037082F04AtanH0 = N3.frac (8315122122109289347391459706252664642231808866892423265958238075914435931435367295113486335659823465837991125263717) (((3465 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS004G037082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082F04AtanH0_exact : hsum (-q11EdgeS004G037082F04AtanDown ^ 2) 0 6 = q11EdgeS004G037082F04AtanH0 := by
  have hBridge1 : q11EdgeS004G037082F04AtanDown = N3.frac (-11049085777) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11049085777 : Int) * (-11049085777 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (122082296507503693729 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G037082F04AtanDown * q11EdgeS004G037082F04AtanDown) = N3.frac (122082296507503693729) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082F04AtanDown ^ 2) = (q11EdgeS004G037082F04AtanDown * q11EdgeS004G037082F04AtanDown) := pow_two q11EdgeS004G037082F04AtanDown
  have hBridge8 : (q11EdgeS004G037082F04AtanDown ^ 2) = N3.frac (122082296507503693729) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G037082F04AtanDown ^ 2)) = N3.frac (-122082296507503693729) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (122082296507503693729) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G037082F04AtanH0 = N3.frac (8315122122109289347391459706252664642231808866892423265958238075914435931435367295113486335659823465837991125263717) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_e86b3b05cd592da3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G037082F04AtanH1 = N3.frac (146480930463292934840427676518497520641930547595638194650905271005710184105712711711697121467) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_2cc78940a767bab3
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-122082296507503693729 : Int) * (146480930463292934840427676518497520641930547595638194650905271005710184105712711711697121467 : Int) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (-17882728385514758476879768051389424821492925842120966490543457637286843115281799646671902449077455511799279180443 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G037082F04AtanDown ^ 2)) * q11EdgeS004G037082F04AtanH1) = N3.frac (-17882728385514758476879768051389424821492925842120966490543457637286843115281799646671902449077455511799279180443) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) + (-17882728385514758476879768051389424821492925842120966490543457637286843115281799646671902449077455511799279180443 : Int) * 1) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (8315122122109289347391459706252664642231808866892423265958238075914435931435367295113486335659823465837991125263717 : Int) * 1 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G037082F04AtanDown ^ 2)) * q11EdgeS004G037082F04AtanH1)) = N3.frac (8315122122109289347391459706252664642231808866892423265958238075914435931435367295113486335659823465837991125263717) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8315122122109289347391459706252664642231808866892423265958238075914435931435367295113486335659823465837991125263717 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) = (8315122122109289347391459706252664642231808866892423265958238075914435931435367295113486335659823465837991125263717 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G037082F04AtanDown ^ 2)) * q11EdgeS004G037082F04AtanH1)) = q11EdgeS004G037082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G037082F04AtanDown ^ 2) 0 5 q11EdgeS004G037082F04AtanH1 q11EdgeS004G037082F04AtanH0 q11EdgeS004G037082F04AtanH1_exact hBridge33
theorem q11EdgeS004G037082F04AtanP0_exact : (q11EdgeS004G037082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G037082F04AtanP0 := by
  have hBridge1 : q11EdgeS004G037082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G037082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_32f3a82c48f0adc3 : q11EdgeS004G037082F04AtanP1 = N3.frac (122082296507503693729) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS004G037082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082F04AtanP1_exact : (q11EdgeS004G037082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G037082F04AtanP1 := by
  have hBridge1 : q11EdgeS004G037082F04AtanP1 = N3.frac (122082296507503693729) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_32f3a82c48f0adc3
  have hBridge2 : q11EdgeS004G037082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G037082F04AtanDown = N3.frac (-11049085777) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-11049085777 : Int) * (-11049085777 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (122082296507503693729 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G037082F04AtanDown * q11EdgeS004G037082F04AtanDown) = N3.frac (122082296507503693729) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082F04AtanDown ^ 2) = (q11EdgeS004G037082F04AtanDown * q11EdgeS004G037082F04AtanDown) := pow_two q11EdgeS004G037082F04AtanDown
  have hBridge10 : (q11EdgeS004G037082F04AtanDown ^ 2) = N3.frac (122082296507503693729) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (122082296507503693729 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (122082296507503693729 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G037082F04AtanP0 * (q11EdgeS004G037082F04AtanDown ^ 2)) = N3.frac (122082296507503693729) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (122082296507503693729 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (122082296507503693729 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G037082F04AtanP0 * (q11EdgeS004G037082F04AtanDown ^ 2)) = q11EdgeS004G037082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082F04AtanDown ^ 2) 0 q11EdgeS004G037082F04AtanP0 q11EdgeS004G037082F04AtanP1 q11EdgeS004G037082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_7f237b834b683bfe : q11EdgeS004G037082F04AtanP2 = N3.frac (14904087120546048575394242716578633925441) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS004G037082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082F04AtanP2_exact : (q11EdgeS004G037082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G037082F04AtanP2 := by
  have hBridge1 : q11EdgeS004G037082F04AtanP2 = N3.frac (14904087120546048575394242716578633925441) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_7f237b834b683bfe
  have hBridge2 : q11EdgeS004G037082F04AtanP1 = N3.frac (122082296507503693729) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_32f3a82c48f0adc3
  have hBridge3 : q11EdgeS004G037082F04AtanDown = N3.frac (-11049085777) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-11049085777 : Int) * (-11049085777 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (122082296507503693729 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G037082F04AtanDown * q11EdgeS004G037082F04AtanDown) = N3.frac (122082296507503693729) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082F04AtanDown ^ 2) = (q11EdgeS004G037082F04AtanDown * q11EdgeS004G037082F04AtanDown) := pow_two q11EdgeS004G037082F04AtanDown
  have hBridge10 : (q11EdgeS004G037082F04AtanDown ^ 2) = N3.frac (122082296507503693729) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (122082296507503693729 : Int) * (122082296507503693729 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (14904087120546048575394242716578633925441 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G037082F04AtanP1 * (q11EdgeS004G037082F04AtanDown ^ 2)) = N3.frac (14904087120546048575394242716578633925441) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14904087120546048575394242716578633925441 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (14904087120546048575394242716578633925441 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G037082F04AtanP1 * (q11EdgeS004G037082F04AtanDown ^ 2)) = q11EdgeS004G037082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082F04AtanDown ^ 2) 1 q11EdgeS004G037082F04AtanP1 q11EdgeS004G037082F04AtanP2 q11EdgeS004G037082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_2800145af614c92f : q11EdgeS004G037082F04AtanP3 = N3.frac (1819525183024169649147593595469233415225742074978218285259489) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS004G037082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082F04AtanP3_exact : (q11EdgeS004G037082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G037082F04AtanP3 := by
  have hBridge1 : q11EdgeS004G037082F04AtanP3 = N3.frac (1819525183024169649147593595469233415225742074978218285259489) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_2800145af614c92f
  have hBridge2 : q11EdgeS004G037082F04AtanP2 = N3.frac (14904087120546048575394242716578633925441) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_7f237b834b683bfe
  have hBridge3 : q11EdgeS004G037082F04AtanDown = N3.frac (-11049085777) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-11049085777 : Int) * (-11049085777 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (122082296507503693729 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G037082F04AtanDown * q11EdgeS004G037082F04AtanDown) = N3.frac (122082296507503693729) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082F04AtanDown ^ 2) = (q11EdgeS004G037082F04AtanDown * q11EdgeS004G037082F04AtanDown) := pow_two q11EdgeS004G037082F04AtanDown
  have hBridge10 : (q11EdgeS004G037082F04AtanDown ^ 2) = N3.frac (122082296507503693729) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14904087120546048575394242716578633925441 : Int) * (122082296507503693729 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (1819525183024169649147593595469233415225742074978218285259489 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G037082F04AtanP2 * (q11EdgeS004G037082F04AtanDown ^ 2)) = N3.frac (1819525183024169649147593595469233415225742074978218285259489) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1819525183024169649147593595469233415225742074978218285259489 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (1819525183024169649147593595469233415225742074978218285259489 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G037082F04AtanP2 * (q11EdgeS004G037082F04AtanDown ^ 2)) = q11EdgeS004G037082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082F04AtanDown ^ 2) 2 q11EdgeS004G037082F04AtanP2 q11EdgeS004G037082F04AtanP3 q11EdgeS004G037082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_abbac0a96ae73efa : q11EdgeS004G037082F04AtanP4 = N3.frac (222131812896826605479153532635316938683059708020282729670156019895183260747044481) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS004G037082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082F04AtanP4_exact : (q11EdgeS004G037082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G037082F04AtanP4 := by
  have hBridge1 : q11EdgeS004G037082F04AtanP4 = N3.frac (222131812896826605479153532635316938683059708020282729670156019895183260747044481) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_abbac0a96ae73efa
  have hBridge2 : q11EdgeS004G037082F04AtanP3 = N3.frac (1819525183024169649147593595469233415225742074978218285259489) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_2800145af614c92f
  have hBridge3 : q11EdgeS004G037082F04AtanDown = N3.frac (-11049085777) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-11049085777 : Int) * (-11049085777 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (122082296507503693729 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G037082F04AtanDown * q11EdgeS004G037082F04AtanDown) = N3.frac (122082296507503693729) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082F04AtanDown ^ 2) = (q11EdgeS004G037082F04AtanDown * q11EdgeS004G037082F04AtanDown) := pow_two q11EdgeS004G037082F04AtanDown
  have hBridge10 : (q11EdgeS004G037082F04AtanDown ^ 2) = N3.frac (122082296507503693729) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1819525183024169649147593595469233415225742074978218285259489 : Int) * (122082296507503693729 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (222131812896826605479153532635316938683059708020282729670156019895183260747044481 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G037082F04AtanP3 * (q11EdgeS004G037082F04AtanDown ^ 2)) = N3.frac (222131812896826605479153532635316938683059708020282729670156019895183260747044481) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (222131812896826605479153532635316938683059708020282729670156019895183260747044481 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (222131812896826605479153532635316938683059708020282729670156019895183260747044481 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G037082F04AtanP3 * (q11EdgeS004G037082F04AtanDown ^ 2)) = q11EdgeS004G037082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082F04AtanDown ^ 2) 3 q11EdgeS004G037082F04AtanP3 q11EdgeS004G037082F04AtanP4 q11EdgeS004G037082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_7a1ef6b75453e970 : q11EdgeS004G037082F04AtanP5 = N3.frac (27118361845819718650639865263741470282841439358459136867025700945536613725296581699103986027363759649) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS004G037082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082F04AtanP5_exact : (q11EdgeS004G037082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G037082F04AtanP5 := by
  have hBridge1 : q11EdgeS004G037082F04AtanP5 = N3.frac (27118361845819718650639865263741470282841439358459136867025700945536613725296581699103986027363759649) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_7a1ef6b75453e970
  have hBridge2 : q11EdgeS004G037082F04AtanP4 = N3.frac (222131812896826605479153532635316938683059708020282729670156019895183260747044481) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_abbac0a96ae73efa
  have hBridge3 : q11EdgeS004G037082F04AtanDown = N3.frac (-11049085777) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-11049085777 : Int) * (-11049085777 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (122082296507503693729 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G037082F04AtanDown * q11EdgeS004G037082F04AtanDown) = N3.frac (122082296507503693729) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082F04AtanDown ^ 2) = (q11EdgeS004G037082F04AtanDown * q11EdgeS004G037082F04AtanDown) := pow_two q11EdgeS004G037082F04AtanDown
  have hBridge10 : (q11EdgeS004G037082F04AtanDown ^ 2) = N3.frac (122082296507503693729) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (222131812896826605479153532635316938683059708020282729670156019895183260747044481 : Int) * (122082296507503693729 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (27118361845819718650639865263741470282841439358459136867025700945536613725296581699103986027363759649 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G037082F04AtanP4 * (q11EdgeS004G037082F04AtanDown ^ 2)) = N3.frac (27118361845819718650639865263741470282841439358459136867025700945536613725296581699103986027363759649) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (27118361845819718650639865263741470282841439358459136867025700945536613725296581699103986027363759649 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (27118361845819718650639865263741470282841439358459136867025700945536613725296581699103986027363759649 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G037082F04AtanP4 * (q11EdgeS004G037082F04AtanDown ^ 2)) = q11EdgeS004G037082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082F04AtanDown ^ 2) 4 q11EdgeS004G037082F04AtanP4 q11EdgeS004G037082F04AtanP5 q11EdgeS004G037082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_6a97e2e1f8e11f14 : q11EdgeS004G037082F04AtanP6 = N3.frac (3310671891659138059577226233551487573232729263884775294949716304365184687484479296376889895285182363696386994180064541121) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS004G037082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082F04AtanP6_exact : (q11EdgeS004G037082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G037082F04AtanP6 := by
  have hBridge1 : q11EdgeS004G037082F04AtanP6 = N3.frac (3310671891659138059577226233551487573232729263884775294949716304365184687484479296376889895285182363696386994180064541121) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_6a97e2e1f8e11f14
  have hBridge2 : q11EdgeS004G037082F04AtanP5 = N3.frac (27118361845819718650639865263741470282841439358459136867025700945536613725296581699103986027363759649) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_7a1ef6b75453e970
  have hBridge3 : q11EdgeS004G037082F04AtanDown = N3.frac (-11049085777) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-11049085777 : Int) * (-11049085777 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (122082296507503693729 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G037082F04AtanDown * q11EdgeS004G037082F04AtanDown) = N3.frac (122082296507503693729) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082F04AtanDown ^ 2) = (q11EdgeS004G037082F04AtanDown * q11EdgeS004G037082F04AtanDown) := pow_two q11EdgeS004G037082F04AtanDown
  have hBridge10 : (q11EdgeS004G037082F04AtanDown ^ 2) = N3.frac (122082296507503693729) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (27118361845819718650639865263741470282841439358459136867025700945536613725296581699103986027363759649 : Int) * (122082296507503693729 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (3310671891659138059577226233551487573232729263884775294949716304365184687484479296376889895285182363696386994180064541121 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G037082F04AtanP5 * (q11EdgeS004G037082F04AtanDown ^ 2)) = N3.frac (3310671891659138059577226233551487573232729263884775294949716304365184687484479296376889895285182363696386994180064541121) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3310671891659138059577226233551487573232729263884775294949716304365184687484479296376889895285182363696386994180064541121 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (3310671891659138059577226233551487573232729263884775294949716304365184687484479296376889895285182363696386994180064541121 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G037082F04AtanP5 * (q11EdgeS004G037082F04AtanDown ^ 2)) = q11EdgeS004G037082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082F04AtanDown ^ 2) 5 q11EdgeS004G037082F04AtanP5 q11EdgeS004G037082F04AtanP6 q11EdgeS004G037082F04AtanP5_exact hBridge19
def q11EdgeS004G037082F04AtanSeries : QI := ⟨((-22560982494501869176661751284341148846664238590032288229007861880733293562302108059415062780897481114644673660385399053333680671636817377054377303833 : Rat) / (45045 * 2 ^ 481)), ((-22560982494245830909721433431040789000826960371330187281996254056923200042414398303877517828776491896724759310006677990652037594164894542846871806183 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS004G037082F04AtanShifted : QI := ⟨((4418984112644030349635362151775929090673089737250923774472210363931338396153576153729881488371916886047213763613434402252277461675019655877521538160949967221319223 : Rat) / (4295825958251953125 * 2 ^ 481)), ((4418984112668448061608818964357591776647936997493980420054542043957914249677737745881794600251411990584528283879843422299009476705058287271031146802373589662276041 : Rat) / (4295825958251953125 * 2 ^ 481))⟩
def q11EdgeS004G037082F04AtanPositive : QI := ⟨((37711307906724528537534490881510539705571664485320936975185689239779856385274259257870183204425536574820721009806100234320609110905057241619831499380376122041460279 : Rat) / (4295825958251953125 * 2 ^ 481)), ((37711307906748946249642052578668030819874629161198180533535856158583920590134376207808584725323678246090746548074537715671905033665545321911966914891758184129731017 : Rat) / (4295825958251953125 * 2 ^ 481))⟩
def q11EdgeS004G037082F04AtanValue : QI := ⟨((1545954931963 : Rat) / 1099511627776), ((1545954931965 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_09cec318b36db64e : q11EdgeS004G037082F04AtanSeries.lo = N3.frac (-22560982494501869176661751284341148846664238590032288229007861880733293562302108059415062780897481114644673660385399053333680671636817377054377303833) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G037082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_edbfac3bf54c43d2 : q11EdgeS004G037082F04AtanSeries.hi = N3.frac (-22560982494245830909721433431040789000826960371330187281996254056923200042414398303877517828776491896724759310006677990652037594164894542846871806183) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G037082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082F04AtanSeries_exact : atser q11EdgeS004G037082F04AtanRatio = q11EdgeS004G037082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G037082F04AtanRatio q11EdgeS004G037082F04AtanDown q11EdgeS004G037082F04AtanUp q11EdgeS004G037082F04AtanH0 q11EdgeS004G037082F04AtanP6 q11EdgeS004G037082F04AtanSeries
    q11EdgeS004G037082F04AtanDown_exact q11EdgeS004G037082F04AtanUp_exact q11EdgeS004G037082F04AtanH0_exact q11EdgeS004G037082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G037082F04AtanDown = N3.frac (-11049085777) (137438953472) := rfl
  have hBridge5 : q11EdgeS004G037082F04AtanUp = N3.frac (-88392686215) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G037082F04AtanH0 = N3.frac (8315122122109289347391459706252664642231808866892423265958238075914435931435367295113486335659823465837991125263717) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_e86b3b05cd592da3
  have hBridge7 : q11EdgeS004G037082F04AtanP6 = N3.frac (3310671891659138059577226233551487573232729263884775294949716304365184687484479296376889895285182363696386994180064541121) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_6a97e2e1f8e11f14
  have hInt8 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-11049085777 : Int) * 1 < (0 : Int) * 137438953472 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11049085776 rfl
  have hBridge11 : q11EdgeS004G037082F04AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-11049085777 : Int) * (8315122122109289347391459706252664642231808866892423265958238075914435931435367295113486335659823465837991125263717 : Int) * (((3465 * 2 ^ 407 : Nat) : Int) : Int) = (-91874497573415806167840589491624914866834272888163560096963056600566040319000263975209383472222803366721393128403560878853109 : Int) * 137438953472 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G037082F04AtanDown * q11EdgeS004G037082F04AtanH0) = N3.frac (-91874497573415806167840589491624914866834272888163560096963056600566040319000263975209383472222803366721393128403560878853109) (((3465 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G037082F04AtanDown) = N3.frac (11049085777) (137438953472) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-11049085777) (137438953472))
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11049085777 : Int) * (3310671891659138059577226233551487573232729263884775294949716304365184687484479296376889895285182363696386994180064541121 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (36579897710444667266154109010245021542597994820480950478269890348746365144462950101848861773490527813568990683682732898242072736017 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G037082F04AtanDown) * q11EdgeS004G037082F04AtanP6) = N3.frac (36579897710444667266154109010245021542597994820480950478269890348746365144462950101848861773490527813568990683682732898242072736017) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (36579897710444667266154109010245021542597994820480950478269890348746365144462950101848861773490527813568990683682732898242072736017 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (36579897710444667266154109010245021542597994820480950478269890348746365144462950101848861773490527813568990683682732898242072736017 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G037082F04AtanDown) * q11EdgeS004G037082F04AtanP6) / (13 : Rat)) = N3.frac (36579897710444667266154109010245021542597994820480950478269890348746365144462950101848861773490527813568990683682732898242072736017) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-91874497573415806167840589491624914866834272888163560096963056600566040319000263975209383472222803366721393128403560878853109 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (36579897710444667266154109010245021542597994820480950478269890348746365144462950101848861773490527813568990683682732898242072736017 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (-22560982494501869176661751284341148846664238590032288229007861880733293562302108059415062780897481114644673660385399053333680671636817377054377303833 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G037082F04AtanDown * q11EdgeS004G037082F04AtanH0) - (((-q11EdgeS004G037082F04AtanDown) * q11EdgeS004G037082F04AtanP6) / (13 : Rat))) = N3.frac (-22560982494501869176661751284341148846664238590032288229007861880733293562302108059415062780897481114644673660385399053333680671636817377054377303833) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-91874497573415806167840589491624914866834272888163560096963056600566040319000263975209383472222803366721393128403560878853109 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (36579897710444667266154109010245021542597994820480950478269890348746365144462950101848861773490527813568990683682732898242072736017 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (-22560982494501615677970617902796994398688797592032998024903755947746479151961991247104611652653275302032583371027651020228242750297832559490316706023 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G037082F04AtanDown * q11EdgeS004G037082F04AtanH0) + (((-q11EdgeS004G037082F04AtanDown) * q11EdgeS004G037082F04AtanP6) / (13 : Rat))) = N3.frac (-22560982494501615677970617902796994398688797592032998024903755947746479151961991247104611652653275302032583371027651020228242750297832559490316706023) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-88392686215 : Int) * 137438953472 - (-11049085777 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge44 : (q11EdgeS004G037082F04AtanUp - q11EdgeS004G037082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-22560982494501615677970617902796994398688797592032998024903755947746479151961991247104611652653275302032583371027651020228242750297832559490316706023 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 481 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (-22560982494245830909721433431040789000826960371330187281996254056923200042414398303877517828776491896724759310006677990652037594164894542846871806183 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G037082F04AtanDown * q11EdgeS004G037082F04AtanH0) + (((-q11EdgeS004G037082F04AtanDown) * q11EdgeS004G037082F04AtanP6) / (13 : Rat))) + (q11EdgeS004G037082F04AtanUp - q11EdgeS004G037082F04AtanDown)) = N3.frac (-22560982494245830909721433431040789000826960371330187281996254056923200042414398303877517828776491896724759310006677990652037594164894542846871806183) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G037082F04AtanSeries.lo = N3.frac (-22560982494501869176661751284341148846664238590032288229007861880733293562302108059415062780897481114644673660385399053333680671636817377054377303833) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_09cec318b36db64e
  have hBridge53 : q11EdgeS004G037082F04AtanSeries.hi = N3.frac (-22560982494245830909721433431040789000826960371330187281996254056923200042414398303877517828776491896724759310006677990652037594164894542846871806183) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_edbfac3bf54c43d2
  have hInt54 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-22560982494501869176661751284341148846664238590032288229007861880733293562302108059415062780897481114644673660385399053333680671636817377054377303833 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (-22560982494501869176661751284341148846664238590032288229007861880733293562302108059415062780897481114644673660385399053333680671636817377054377303833 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G037082F04AtanDown * q11EdgeS004G037082F04AtanH0) - (((-q11EdgeS004G037082F04AtanDown) * q11EdgeS004G037082F04AtanP6) / (13 : Rat))) = q11EdgeS004G037082F04AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-22560982494245830909721433431040789000826960371330187281996254056923200042414398303877517828776491896724759310006677990652037594164894542846871806183 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (-22560982494245830909721433431040789000826960371330187281996254056923200042414398303877517828776491896724759310006677990652037594164894542846871806183 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G037082F04AtanDown * q11EdgeS004G037082F04AtanH0) + (((-q11EdgeS004G037082F04AtanDown) * q11EdgeS004G037082F04AtanP6) / (13 : Rat))) + (q11EdgeS004G037082F04AtanUp - q11EdgeS004G037082F04AtanDown)) = q11EdgeS004G037082F04AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_644e22361a9aad85 : q11EdgeS004G037082F04AtanShifted.lo = N3.frac (4418984112644030349635362151775929090673089737250923774472210363931338396153576153729881488371916886047213763613434402252277461675019655877521538160949967221319223) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G037082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bd92010a09326237 : q11EdgeS004G037082F04AtanShifted.hi = N3.frac (4418984112668448061608818964357591776647936997493980420054542043957914249677737745881794600251411990584528283879843422299009476705058287271031146802373589662276041) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G037082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082F04AtanShifted_exact : atanS q11EdgeS004G037082F04AtanReduced = q11EdgeS004G037082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G037082F04AtanReduced q11EdgeS004G037082F04AtanRatio q11EdgeS004G037082F04AtanIndex q11EdgeS004G037082F04AtanSeries q11EdgeS004G037082F04AtanShifted
    q11EdgeS004G037082F04AtanIndex_exact q11EdgeS004G037082F04AtanRatio_exact q11EdgeS004G037082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G037082F04AtanSeries.lo = N3.frac (-22560982494501869176661751284341148846664238590032288229007861880733293562302108059415062780897481114644673660385399053333680671636817377054377303833) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_09cec318b36db64e
  have hBridge9 : q11EdgeS004G037082F04AtanSeries.hi = N3.frac (-22560982494245830909721433431040789000826960371330187281996254056923200042414398303877517828776491896724759310006677990652037594164894542846871806183) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_edbfac3bf54c43d2
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (-22560982494501869176661751284341148846664238590032288229007861880733293562302108059415062780897481114644673660385399053333680671636817377054377303833 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (4418984112644030349635362151775929090673089737250923774472210363931338396153576153729881488371916886047213763613434402252277461675019655877521538160949967221319223 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G037082F04AtanSeries.lo) = N3.frac (4418984112644030349635362151775929090673089737250923774472210363931338396153576153729881488371916886047213763613434402252277461675019655877521538160949967221319223) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (-22560982494245830909721433431040789000826960371330187281996254056923200042414398303877517828776491896724759310006677990652037594164894542846871806183 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (4418984112668448061608818964357591776647936997493980420054542043957914249677737745881794600251411990584528283879843422299009476705058287271031146802373589662276041 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G037082F04AtanSeries.hi) = N3.frac (4418984112668448061608818964357591776647936997493980420054542043957914249677737745881794600251411990584528283879843422299009476705058287271031146802373589662276041) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G037082F04AtanShifted.lo = N3.frac (4418984112644030349635362151775929090673089737250923774472210363931338396153576153729881488371916886047213763613434402252277461675019655877521538160949967221319223) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_644e22361a9aad85
  have hBridge21 : q11EdgeS004G037082F04AtanShifted.hi = N3.frac (4418984112668448061608818964357591776647936997493980420054542043957914249677737745881794600251411990584528283879843422299009476705058287271031146802373589662276041) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_bd92010a09326237
  have hInt22 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (4418984112644030349635362151775929090673089737250923774472210363931338396153576153729881488371916886047213763613434402252277461675019655877521538160949967221319223 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (4418984112644030349635362151775929090673089737250923774472210363931338396153576153729881488371916886047213763613434402252277461675019655877521538160949967221319223 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G037082F04AtanSeries.lo) = q11EdgeS004G037082F04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (4418984112668448061608818964357591776647936997493980420054542043957914249677737745881794600251411990584528283879843422299009476705058287271031146802373589662276041 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (4418984112668448061608818964357591776647936997493980420054542043957914249677737745881794600251411990584528283879843422299009476705058287271031146802373589662276041 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G037082F04AtanSeries.hi) = q11EdgeS004G037082F04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G037082F04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_594b9c0bef62d1ff : q11EdgeS004G037082F04AtanPositive.lo = N3.frac (37711307906724528537534490881510539705571664485320936975185689239779856385274259257870183204425536574820721009806100234320609110905057241619831499380376122041460279) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G037082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_34cdb95e0a4ddc67 : q11EdgeS004G037082F04AtanPositive.hi = N3.frac (37711307906748946249642052578668030819874629161198180533535856158583920590134376207808584725323678246090746548074537715671905033665545321911966914891758184129731017) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G037082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082F04AtanPositive_exact : atanP q11EdgeS004G037082F04AtanMagnitude = q11EdgeS004G037082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G037082F04AtanMagnitude q11EdgeS004G037082F04AtanReduced q11EdgeS004G037082F04AtanShifted q11EdgeS004G037082F04AtanPositive
    q11EdgeS004G037082F04AtanReduced_exact q11EdgeS004G037082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G037082F04AtanMagnitude = N3.frac (43018999583979665424221) (7152583400850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7152583400850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7152583400849999999999 rfl
  have hInt7 : (1 : Int) * 7152583400850000000000 < (43018999583979665424221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35866416183129665424220 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G037082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G037082F04AtanShifted.lo = N3.frac (4418984112644030349635362151775929090673089737250923774472210363931338396153576153729881488371916886047213763613434402252277461675019655877521538160949967221319223) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_644e22361a9aad85
  have hBridge24 : q11EdgeS004G037082F04AtanShifted.hi = N3.frac (4418984112668448061608818964357591776647936997493980420054542043957914249677737745881794600251411990584528283879843422299009476705058287271031146802373589662276041) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_bd92010a09326237
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) - (4418984112668448061608818964357591776647936997493980420054542043957914249677737745881794600251411990584528283879843422299009476705058287271031146802373589662276041 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (37711307906724528537534490881510539705571664485320936975185689239779856385274259257870183204425536574820721009806100234320609110905057241619831499380376122041460279 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G037082F04AtanShifted.hi) = N3.frac (37711307906724528537534490881510539705571664485320936975185689239779856385274259257870183204425536574820721009806100234320609110905057241619831499380376122041460279) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) - (4418984112644030349635362151775929090673089737250923774472210363931338396153576153729881488371916886047213763613434402252277461675019655877521538160949967221319223 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (37711307906748946249642052578668030819874629161198180533535856158583920590134376207808584725323678246090746548074537715671905033665545321911966914891758184129731017 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G037082F04AtanShifted.lo) = N3.frac (37711307906748946249642052578668030819874629161198180533535856158583920590134376207808584725323678246090746548074537715671905033665545321911966914891758184129731017) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G037082F04AtanPositive.lo = N3.frac (37711307906724528537534490881510539705571664485320936975185689239779856385274259257870183204425536574820721009806100234320609110905057241619831499380376122041460279) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_594b9c0bef62d1ff
  have hBridge46 : q11EdgeS004G037082F04AtanPositive.hi = N3.frac (37711307906748946249642052578668030819874629161198180533535856158583920590134376207808584725323678246090746548074537715671905033665545321911966914891758184129731017) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_34cdb95e0a4ddc67
  have hInt47 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (37711307906724528537534490881510539705571664485320936975185689239779856385274259257870183204425536574820721009806100234320609110905057241619831499380376122041460279 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (37711307906724528537534490881510539705571664485320936975185689239779856385274259257870183204425536574820721009806100234320609110905057241619831499380376122041460279 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G037082F04AtanShifted.hi) = q11EdgeS004G037082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (37711307906748946249642052578668030819874629161198180533535856158583920590134376207808584725323678246090746548074537715671905033665545321911966914891758184129731017 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (37711307906748946249642052578668030819874629161198180533535856158583920590134376207808584725323678246090746548074537715671905033665545321911966914891758184129731017 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G037082F04AtanShifted.lo) = q11EdgeS004G037082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G037082F04AtanValue_exact : atanI q11EdgeS004G037082F04AtanArgument = q11EdgeS004G037082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G037082F04AtanArgument q11EdgeS004G037082F04AtanMagnitude q11EdgeS004G037082F04AtanPositive q11EdgeS004G037082F04AtanValue
    q11EdgeS004G037082F04AtanMagnitude_exact q11EdgeS004G037082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G037082F04AtanArgument = N3.frac (43018999583979665424221) (7152583400850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7152583400850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7152583400849999999999 rfl
  have hInt7 : (0 : Int) * 7152583400850000000000 ≤ (43018999583979665424221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43018999583979665424221 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G037082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G037082F04AtanPositive.lo = N3.frac (37711307906724528537534490881510539705571664485320936975185689239779856385274259257870183204425536574820721009806100234320609110905057241619831499380376122041460279) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_594b9c0bef62d1ff
  have hBridge10 : q11EdgeS004G037082F04AtanPositive.hi = N3.frac (37711307906748946249642052578668030819874629161198180533535856158583920590134376207808584725323678246090746548074537715671905033665545321911966914891758184129731017) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_34cdb95e0a4ddc67
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1545954931963 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) ≤ (37711307906724528537534490881510539705571664485320936975185689239779856385274259257870183204425536574820721009806100234320609110905057241619831499380376122041460279 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 18464342659516557548118408408632079067779974239541835407635737046434458491122665619981867946019733503390223675287036226520089603710884985991093336928423523337109504 rfl
  have hInt13 : (37711307906724528537534490881510539705571664485320936975185689239779856385274259257870183204425536574820721009806100234320609110905057241619831499380376122041460279 : Int) * 1099511627776 < ((1545954931963 : Int)+1) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 8356634255649128117505074718205303485787073515955834859555334510863223312606647726560335654385958757522557870802853553205071770280802943471690663071576476662890495 rfl
  have hBridge14 : (rdn q11EdgeS004G037082F04AtanPositive.lo) = N3.frac (1545954931963) 1099511627776 := root129_rdn_cert (1545954931963 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1545954931965 : Int)-1) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) < (37711307906748946249642052578668030819874629161198180533535856158583920590134376207808584725323678246090746548074537715671905033665545321911966914891758184129731017 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 18490924130301777122477132601303462910629232081646631036007722579299094695893511447629494817176914061097717693850170568251144767970393376466119879050480458705928191 rfl
  have hInt17 : (37711307906748946249642052578668030819874629161198180533535856158583920590134376207808584725323678246090746548074537715671905033665545321911966914891758184129731017 : Int) * 1099511627776 ≤ (1545954931965 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 8330052784863908543146350525533919642937815673851039231183348977998587107835801898912708783228778199815063852239719211474016606021294552996664120949519541294071808 rfl
  have hBridge18 : (rup q11EdgeS004G037082F04AtanPositive.hi) = N3.frac (1545954931965) 1099511627776 := root129_rup_cert (1545954931965 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G037082F04AtanValue.lo = N3.frac (1545954931963) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G037082F04AtanValue.hi = N3.frac (1545954931965) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1545954931963 : Int) * 1099511627776 = (1545954931963 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G037082F04AtanPositive.lo) = q11EdgeS004G037082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1545954931965 : Int) * 1099511627776 = (1545954931965 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G037082F04AtanPositive.hi) = q11EdgeS004G037082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G037082F04 : EV := ⟨⟨((7281976687817 : Rat) / 1099511627776), ((7281976687827 : Rat) / 1099511627776)⟩, ⟨((4038226975035 : Rat) / 2199023255552), ((4038226975037 : Rat) / 2199023255552)⟩, ⟨((1545954931963 : Rat) / 1099511627776), ((1545954931965 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G037082F04AtU_exact : edge q11EdgeS004G037082F04U q11EdgeS004G037082Y = q11EdgeS004G037082F04 := by
  refine q11Edge082_exact q11EdgeS004G037082F04U q11EdgeS004G037082Y q11EdgeS004G037082F04LogArgument q11EdgeS004G037082F04AtanArgument q11EdgeS004G037082F04LogValue q11EdgeS004G037082F04AtanValue q11EdgeS004G037082F04
    q11EdgeS004G037082F04LogArgument_exact q11EdgeS004G037082F04AtanArgument_exact q11EdgeS004G037082F04LogValue_exact q11EdgeS004G037082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G037082F04U = N3.frac (43018999583979665424221) (6951124093976657645000) := rfl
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
  have hInt18 : (0 : Int) * 6951124093976657645000 ≤ (43018999583979665424221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43018999583979665424221 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G037082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1390224818795331529 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1390224818795331528 rfl
  have hInt22 : (0 : Int) * 1390224818795331529 ≤ (1430516680170000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1430516680170000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G037082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G037082F04LogValue.lo = N3.frac (4038226975035) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G037082F04LogValue.hi = N3.frac (4038226975037) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (4038226975035 : Int) * (2199023255552 : Int) = (4038226975035 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082F04LogValue.lo) = N3.frac (4038226975035) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (4038226975037 : Int) * (2199023255552 : Int) = (4038226975037 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082F04LogValue.hi) = N3.frac (4038226975037) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G037082F04AtanValue.lo = N3.frac (1545954931963) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G037082F04AtanValue.hi = N3.frac (1545954931965) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((4038226975035 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1839203719483 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082F04LogValue.lo) - (1 : Rat)) = N3.frac (1839203719483) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (6951124093976657645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (15285683534882496088403649495040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (43018999583979665424221 : Int) * (1839203719483 : Int) * (15285683534882496088403649495040000 : Int) = (79120704043293030267665154277797743 : Int) * 6951124093976657645000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G037082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082F04LogValue.lo) - (1 : Rat))) = N3.frac (79120704043293030267665154277797743) (15285683534882496088403649495040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1390224818795331529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (11941940261626950069065351168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1430516680170000000 : Int) * (1545954931963 : Int) * (11941940261626950069065351168 : Int) = (17277455601282413916200859375 : Int) * 1390224818795331529 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G037082Y * q11EdgeS004G037082F04AtanValue.lo) = N3.frac (17277455601282413916200859375) (11941940261626950069065351168) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (15285683534882496088403649495040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (11941940261626950069065351168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (15285683534882496088403649495040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((79120704043293030267665154277797743 : Int) * 11941940261626950069065351168 + (17277455601282413916200859375 : Int) * 15285683534882496088403649495040000) * (15285683534882496088403649495040000 : Int) = (101235847212934520080402254277797743 : Int) * 15285683534882496088403649495040000 * 11941940261626950069065351168 := rfl
  have hBridge57 : ((q11EdgeS004G037082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G037082Y * q11EdgeS004G037082F04AtanValue.lo)) = N3.frac (101235847212934520080402254277797743) (15285683534882496088403649495040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((4038226975037 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1839203719485 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082F04LogValue.hi) - (1 : Rat)) = N3.frac (1839203719485) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (6951124093976657645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (3057136706976499217680729899008000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (43018999583979665424221 : Int) * (1839203719485 : Int) * (3057136706976499217680729899008000 : Int) = (15824140808675813653366622721729237 : Int) * 6951124093976657645000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G037082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082F04LogValue.hi) - (1 : Rat))) = N3.frac (15824140808675813653366622721729237) (3057136706976499217680729899008000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1390224818795331529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (11941940261626950069065351168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1430516680170000000 : Int) * (1545954931965 : Int) * (11941940261626950069065351168 : Int) = (17277455601304765739328515625 : Int) * 1390224818795331529 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G037082Y * q11EdgeS004G037082F04AtanValue.hi) = N3.frac (17277455601304765739328515625) (11941940261626950069065351168) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (3057136706976499217680729899008000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (11941940261626950069065351168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (3057136706976499217680729899008000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((15824140808675813653366622721729237 : Int) * 11941940261626950069065351168 + (17277455601304765739328515625 : Int) * 3057136706976499217680729899008000) * (3057136706976499217680729899008000 : Int) = (20247169442609833682634722721729237 : Int) * 3057136706976499217680729899008000 * 11941940261626950069065351168 := rfl
  have hBridge77 : ((q11EdgeS004G037082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G037082Y * q11EdgeS004G037082F04AtanValue.hi)) = N3.frac (20247169442609833682634722721729237) (3057136706976499217680729899008000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (15285683534882496088403649495040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7281976687817 : Int) * 15285683534882496088403649495040000 ≤ (101235847212934520080402254277797743 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13575807181375025014871932501229568 rfl
  have hInt80 : (101235847212934520080402254277797743 : Int) * 1099511627776 < ((7281976687817 : Int)+1) * 15285683534882496088403649495040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1709876353507471073531716993810431 rfl
  have hBridge81 : (rdn ((q11EdgeS004G037082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G037082Y * q11EdgeS004G037082F04AtanValue.lo))) = N3.frac (7281976687817) 1099511627776 := root129_rdn_cert (7281976687817 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (3057136706976499217680729899008000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7281976687827 : Int)-1) * 3057136706976499217680729899008000 < (20247169442609833682634722721729237 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 412366070934876662523136323878911 rfl
  have hInt84 : (20247169442609833682634722721729237 : Int) * 1099511627776 ≤ (7281976687827 : Int) * 3057136706976499217680729899008000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2644770636041622555157593575129088 rfl
  have hBridge85 : (rup ((q11EdgeS004G037082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G037082Y * q11EdgeS004G037082F04AtanValue.hi))) = N3.frac (7281976687827) 1099511627776 := root129_rup_cert (7281976687827 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G037082F04.g.lo = N3.frac (7281976687817) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7281976687817 : Int) * 1099511627776 = (7281976687817 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G037082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G037082Y * q11EdgeS004G037082F04AtanValue.lo))) = q11EdgeS004G037082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G037082F04.g.hi = N3.frac (7281976687827) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7281976687827 : Int) * 1099511627776 = (7281976687827 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G037082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G037082Y * q11EdgeS004G037082F04AtanValue.hi))) = q11EdgeS004G037082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G037082F04.l.lo = N3.frac (4038226975035) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (4038226975035 : Int) * 2199023255552 = (4038226975035 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082F04LogValue.lo) = q11EdgeS004G037082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G037082F04.l.hi = N3.frac (4038226975037) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (4038226975037 : Int) * 2199023255552 = (4038226975037 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082F04LogValue.hi) = q11EdgeS004G037082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G037082F04.a.lo = N3.frac (1545954931963) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1545954931963 : Int) * 1099511627776 = (1545954931963 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G037082F04AtanValue.lo = q11EdgeS004G037082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G037082F04.a.hi = N3.frac (1545954931965) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1545954931965 : Int) * 1099511627776 = (1545954931965 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G037082F04AtanValue.hi = q11EdgeS004G037082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G037082F04_exact : edge (q11EdgeS004G037082X + frequencyEdge 4) q11EdgeS004G037082Y = q11EdgeS004G037082F04 := by
  rw [q11EdgeS004G037082F04U_exact]
  exact q11EdgeS004G037082F04AtU_exact

end Li2Lean.P0.Q11Data
end
