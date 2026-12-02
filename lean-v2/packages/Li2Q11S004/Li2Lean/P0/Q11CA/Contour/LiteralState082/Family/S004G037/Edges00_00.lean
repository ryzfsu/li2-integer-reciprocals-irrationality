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
def q11EdgeS004G037082P00U : Rat := ((10001160137590541610471 : Rat) / 6951124093976657645000)
def q11EdgeS004G037082P00LogArgument : Rat := ((151182653403845012977835933382751682296841841 : Rat) / 48318126169862809623498142125536946025000000)
def q11EdgeS004G037082P00AtanArgument : Rat := ((3333720045863513870157 : Rat) / 2384194466950000000000)
theorem q11EdgeS004G037082P00U_exact : q11EdgeS004G037082X - pinnedEdge 0 = q11EdgeS004G037082P00U := by
  have hBridge1 : q11EdgeS004G037082X = N3.frac (11738941161084706021721) (6951124093976657645000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (6951124093976657645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6951124093976657645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11738941161084706021721 : Int) * 32 - (8 : Int) * 6951124093976657645000) * (6951124093976657645000 : Int) = (10001160137590541610471 : Int) * 6951124093976657645000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G037082X - pinnedEdge 0) = N3.frac (10001160137590541610471) (6951124093976657645000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G037082P00U = N3.frac (10001160137590541610471) (6951124093976657645000) := rfl
  have hInt9 : (6951124093976657645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6951124093976657645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10001160137590541610471 : Int) * 6951124093976657645000 = (10001160137590541610471 : Int) * 6951124093976657645000 := rfl
  have hBridge12 : (q11EdgeS004G037082X - pinnedEdge 0) = q11EdgeS004G037082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G037082P00LogArgument_exact : q11EdgeS004G037082P00U ^ 2 + q11EdgeS004G037082Y ^ 2 = q11EdgeS004G037082P00LogArgument := by
  have hBridge1 : q11EdgeS004G037082P00U = N3.frac (10001160137590541610471) (6951124093976657645000) := rfl
  have hInt2 : (6951124093976657645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (6951124093976657645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (48318126169862809623498142125536946025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10001160137590541610471 : Int) * (10001160137590541610471 : Int) * (48318126169862809623498142125536946025000000 : Int) = (100023204097730061197113433382751682296841841 : Int) * 6951124093976657645000 * 6951124093976657645000 := rfl
  have hBridge6 : (q11EdgeS004G037082P00U * q11EdgeS004G037082P00U) = N3.frac (100023204097730061197113433382751682296841841) (48318126169862809623498142125536946025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P00U ^ 2) = (q11EdgeS004G037082P00U * q11EdgeS004G037082P00U) := pow_two q11EdgeS004G037082P00U
  have hBridge8 : (q11EdgeS004G037082P00U ^ 2) = N3.frac (100023204097730061197113433382751682296841841) (48318126169862809623498142125536946025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((100023204097730061197113433382751682296841841 : Int) * 1932725046794512384939925685021477841 + (2046377972244598071228900000000000000 : Int) * 48318126169862809623498142125536946025000000) * (48318126169862809623498142125536946025000000 : Int) = (151182653403845012977835933382751682296841841 : Int) * 48318126169862809623498142125536946025000000 * 1932725046794512384939925685021477841 := rfl
  have hBridge21 : ((q11EdgeS004G037082P00U ^ 2) + (q11EdgeS004G037082Y ^ 2)) = N3.frac (151182653403845012977835933382751682296841841) (48318126169862809623498142125536946025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G037082P00LogArgument = N3.frac (151182653403845012977835933382751682296841841) (48318126169862809623498142125536946025000000) := rfl
  have hInt23 : (48318126169862809623498142125536946025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (48318126169862809623498142125536946025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (151182653403845012977835933382751682296841841 : Int) * 48318126169862809623498142125536946025000000 = (151182653403845012977835933382751682296841841 : Int) * 48318126169862809623498142125536946025000000 := rfl
  have hBridge26 : ((q11EdgeS004G037082P00U ^ 2) + (q11EdgeS004G037082Y ^ 2)) = q11EdgeS004G037082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G037082P00AtanArgument_exact : q11EdgeS004G037082P00U / q11EdgeS004G037082Y = q11EdgeS004G037082P00AtanArgument := by
  have hBridge1 : q11EdgeS004G037082P00U = N3.frac (10001160137590541610471) (6951124093976657645000) := rfl
  have hBridge2 : q11EdgeS004G037082Y = N3.frac (1430516680170000000) (1390224818795331529) := rfl
  have hInt3 : (6951124093976657645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1390224818795331529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2384194466950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1430516680170000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10001160137590541610471 : Int) * 1390224818795331529 * (2384194466950000000000 : Int) = (3333720045863513870157 : Int) * 6951124093976657645000 * (1430516680170000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G037082P00U / q11EdgeS004G037082Y) = N3.frac (3333720045863513870157) (2384194466950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G037082P00AtanArgument = N3.frac (3333720045863513870157) (2384194466950000000000) := rfl
  have hInt10 : (2384194466950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2384194466950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3333720045863513870157 : Int) * 2384194466950000000000 = (3333720045863513870157 : Int) * 2384194466950000000000 := rfl
  have hBridge13 : (q11EdgeS004G037082P00U / q11EdgeS004G037082Y) = q11EdgeS004G037082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G037082P00LogK : Int := 2
def q11EdgeS004G037082P00LogDown : Rat := ((860065872335 : Rat) / 1099511627776)
def q11EdgeS004G037082P00LogUp : Rat := ((53754117021 : Rat) / 68719476736)
def q11EdgeS004G037082P00LogY : Rat := ((-239445755441 : Rat) / 1959577500111)
theorem q11EdgeS004G037082P00LogK_exact : logRed q11EdgeS004G037082P00LogArgument = q11EdgeS004G037082P00LogK := by
  have hBridge1 : q11EdgeS004G037082P00LogArgument = N3.frac (151182653403845012977835933382751682296841841) (48318126169862809623498142125536946025000000) := rfl
  have hInt2 : (48318126169862809623498142125536946025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (9581068418009534697570790611271622722199761 : Int) * 151182653403845012977835933382751682296841841 + (-29978218542380486887486089597083615975406425 : Int) * 48318126169862809623498142125536946025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G037082P00LogArgument.num = (151182653403845012977835933382751682296841841 : Int) ∧ q11EdgeS004G037082P00LogArgument.den = (48318126169862809623498142125536946025000000 : Nat) := N3.canonical hInt2 (9581068418009534697570790611271622722199761) (-29978218542380486887486089597083615975406425) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 151182653403845012977835933382751682296841841 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (151182653403845012977835933382751682296841841 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 151182653403845012977835933382751682296841841 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 145 ≤ 48318126169862809623498142125536946025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (48318126169862809623498142125536946025000000 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 48318126169862809623498142125536946025000000 = 145 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (48318126169862809623498142125536946025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (96636252339725619246996284251073892050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (151182653403845012977835933382751682296841841 : Int) * 1 * (96636252339725619246996284251073892050000000 : Int) = (151182653403845012977835933382751682296841841 : Int) * 48318126169862809623498142125536946025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G037082P00LogArgument / pow2z (1 : Int)) = N3.frac (151182653403845012977835933382751682296841841) (96636252339725619246996284251073892050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (96636252339725619246996284251073892050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 96636252339725619246996284251073892049999999 rfl
  have hInt41 : (4 : Int) * 96636252339725619246996284251073892050000000 < (151182653403845012977835933382751682296841841 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67002950852632561945522663143959478690525522 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS004G037082P00LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (146 : Int) - 145 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G037082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G037082P00LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 151182653403845012977835933382751682296841841 : Int) - (Nat.log2 48318126169862809623498142125536946025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS004G037082P00LogArgument (1) he hBridge42
theorem q11EdgeS004G037082P00LogDown_exact : rdn (q11EdgeS004G037082P00LogArgument / pow2z q11EdgeS004G037082P00LogK) = q11EdgeS004G037082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G037082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G037082P00LogK]
  have hBridge8 : pow2z q11EdgeS004G037082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082P00LogArgument = N3.frac (151182653403845012977835933382751682296841841) (48318126169862809623498142125536946025000000) := rfl
  have hInt10 : (48318126169862809623498142125536946025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (193272504679451238493992568502147784100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (151182653403845012977835933382751682296841841 : Int) * 1 * (193272504679451238493992568502147784100000000 : Int) = (151182653403845012977835933382751682296841841 : Int) * 48318126169862809623498142125536946025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G037082P00LogArgument / pow2z q11EdgeS004G037082P00LogK) = N3.frac (151182653403845012977835933382751682296841841) (193272504679451238493992568502147784100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (193272504679451238493992568502147784100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (860065872335 : Int) * 193272504679451238493992568502147784100000000 ≤ (151182653403845012977835933382751682296841841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 53858332048382037726621991149232148434575616 rfl
  have hInt18 : (151182653403845012977835933382751682296841841 : Int) * 1099511627776 < ((860065872335 : Int)+1) * 193272504679451238493992568502147784100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 139414172631069200767370577352915635665424383 rfl
  have hBridge19 : (rdn (q11EdgeS004G037082P00LogArgument / pow2z q11EdgeS004G037082P00LogK)) = N3.frac (860065872335) 1099511627776 := root129_rdn_cert (860065872335 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G037082P00LogDown = N3.frac (860065872335) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (860065872335 : Int) * 1099511627776 = (860065872335 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G037082P00LogArgument / pow2z q11EdgeS004G037082P00LogK)) = q11EdgeS004G037082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G037082P00LogUp_exact : rup (q11EdgeS004G037082P00LogArgument / pow2z q11EdgeS004G037082P00LogK) = q11EdgeS004G037082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G037082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G037082P00LogK]
  have hBridge8 : pow2z q11EdgeS004G037082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082P00LogArgument = N3.frac (151182653403845012977835933382751682296841841) (48318126169862809623498142125536946025000000) := rfl
  have hInt10 : (48318126169862809623498142125536946025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (193272504679451238493992568502147784100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (151182653403845012977835933382751682296841841 : Int) * 1 * (193272504679451238493992568502147784100000000 : Int) = (151182653403845012977835933382751682296841841 : Int) * 48318126169862809623498142125536946025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G037082P00LogArgument / pow2z q11EdgeS004G037082P00LogK) = N3.frac (151182653403845012977835933382751682296841841) (193272504679451238493992568502147784100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (193272504679451238493992568502147784100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((860065872336 : Int)-1) * 193272504679451238493992568502147784100000000 < (151182653403845012977835933382751682296841841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53858332048382037726621991149232148434575615 rfl
  have hInt18 : (151182653403845012977835933382751682296841841 : Int) * 1099511627776 ≤ (860065872336 : Int) * 193272504679451238493992568502147784100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 139414172631069200767370577352915635665424384 rfl
  have hBridge19 : (rup (q11EdgeS004G037082P00LogArgument / pow2z q11EdgeS004G037082P00LogK)) = N3.frac (860065872336) 1099511627776 := root129_rup_cert (860065872336 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G037082P00LogUp = N3.frac (53754117021) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (860065872336 : Int) * 68719476736 = (53754117021 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G037082P00LogArgument / pow2z q11EdgeS004G037082P00LogK)) = q11EdgeS004G037082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G037082P00LogY_exact : logCoordinate q11EdgeS004G037082P00LogDown = q11EdgeS004G037082P00LogY := by
  have hBridge1 : q11EdgeS004G037082P00LogDown = N3.frac (860065872335) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((860065872335 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-239445755441 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G037082P00LogDown - (1 : Rat)) = N3.frac (-239445755441) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((860065872335 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1959577500111 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G037082P00LogDown + (1 : Rat)) = N3.frac (1959577500111) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1959577500111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1959577500111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-239445755441 : Int) * 1099511627776 * (1959577500111 : Int) = (-239445755441 : Int) * 1099511627776 * (1959577500111 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G037082P00LogDown - (1 : Rat)) / (q11EdgeS004G037082P00LogDown + (1 : Rat))) = N3.frac (-239445755441) (1959577500111) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G037082P00LogDown = ((q11EdgeS004G037082P00LogDown - (1 : Rat)) / (q11EdgeS004G037082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G037082P00LogDown = N3.frac (-239445755441) (1959577500111) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G037082P00LogY = N3.frac (-239445755441) (1959577500111) := rfl
  have hInt23 : (1959577500111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1959577500111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-239445755441 : Int) * 1959577500111 = (-239445755441 : Int) * 1959577500111 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G037082P00LogDown = q11EdgeS004G037082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G037082P00LogH0 : Rat := ((15383015502294906297428038932209810868604056938818704516084677355308066558153472571963405836581635808268185213656396451486812 : Rat) / 15306146901168047144833604982168777825096689035641560193235565410501982458449080349228251289449081288227582080805098653702685)
def q11EdgeS004G037082P00LogH1 : Rat := ((1340709516258408585372616448102555345652603939519778817113498398760656946682682050301597741523671967 : Rat) / 3986033907033236482225294958077548735856667231480473322588999227543573704447235756283161384814887485)
def q11EdgeS004G037082P00LogH2 : Rat := ((209849140654795877453890948712660130074894882444110749756863571425132799712 : Rat) / 1038044807136024734351359051851366720690650514924679491653190871058208456285)
def q11EdgeS004G037082P00LogH3 : Rat := ((7814451062011389371713188957470724339563641880411 : Rat) / 54065622458493654341774876503303667495227126625817)
def q11EdgeS004G037082P00LogH4 : Rat := ((1583533044316386625373180 : Rat) / 14079794589451346085045177)
def q11EdgeS004G037082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G037082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G037082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G037082P00LogP1 : Rat := ((57334269798711181104481 : Rat) / 3839943978941276205012321)
def q11EdgeS004G037082P00LogP2 : Rat := ((3287218493351405059443612340093046815038279361 : Rat) / 14745169761407360275029511773628272953243761807041)
def q11EdgeS004G037082P00LogP3 : Rat := ((188470271985122334579294318680045198200617086613496401914249806916641 : Rat) / 56620625843783167328255948282801821128580937177709790453810411148629552161)
def q11EdgeS004G037082P00LogP4 : Rat := ((10805805423031481468997099065956306384501007108098252268927388901602597250244035739478568321 : Rat) / 217420031292721989939561543167866294683090939898934908504854503320558565697121950342717893717175681)
def q11EdgeS004G037082P00LogP5 : Rat := ((619542963516463366226675358753227708401642446579437604374142714164235729999257622970985442838975074951557397746401 : Rat) / 834880740063711662445469362663751517732546674671357828721939931481926315915404382685177343060858979357868113498459926565601)
def q11EdgeS004G037082P00LogP6 : Rat := ((35521043422145988703090556547736060511871786771299050526606698784830914958465759144416757047274868120925058808713030465197349683522722881 : Rat) / 3205895270941686309180897369983408091930348165699867444853976703166808991390033267357025960861250661919844463520631985538909707949440117579419769921)
theorem q11EdgeS004G037082P00LogH6_exact : hsum (q11EdgeS004G037082P00LogY ^ 2) 6 0 = q11EdgeS004G037082P00LogH6 := by
  have hBridge1 : q11EdgeS004G037082P00LogY = N3.frac (-239445755441) (1959577500111) := rfl
  have hInt2 : (1959577500111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1959577500111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3839943978941276205012321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-239445755441 : Int) * (-239445755441 : Int) * (3839943978941276205012321 : Int) = (57334269798711181104481 : Int) * 1959577500111 * 1959577500111 := rfl
  have hBridge6 : (q11EdgeS004G037082P00LogY * q11EdgeS004G037082P00LogY) = N3.frac (57334269798711181104481) (3839943978941276205012321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P00LogY ^ 2) = (q11EdgeS004G037082P00LogY * q11EdgeS004G037082P00LogY) := pow_two q11EdgeS004G037082P00LogY
  have hBridge8 : (q11EdgeS004G037082P00LogY ^ 2) = N3.frac (57334269798711181104481) (3839943978941276205012321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G037082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G037082P00LogH5_exact : hsum (q11EdgeS004G037082P00LogY ^ 2) 5 1 = q11EdgeS004G037082P00LogH5 := by
  have hBridge1 : q11EdgeS004G037082P00LogY = N3.frac (-239445755441) (1959577500111) := rfl
  have hInt2 : (1959577500111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1959577500111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3839943978941276205012321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-239445755441 : Int) * (-239445755441 : Int) * (3839943978941276205012321 : Int) = (57334269798711181104481 : Int) * 1959577500111 * 1959577500111 := rfl
  have hBridge6 : (q11EdgeS004G037082P00LogY * q11EdgeS004G037082P00LogY) = N3.frac (57334269798711181104481) (3839943978941276205012321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P00LogY ^ 2) = (q11EdgeS004G037082P00LogY * q11EdgeS004G037082P00LogY) := pow_two q11EdgeS004G037082P00LogY
  have hBridge8 : (q11EdgeS004G037082P00LogY ^ 2) = N3.frac (57334269798711181104481) (3839943978941276205012321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G037082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3839943978941276205012321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (57334269798711181104481 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3839943978941276205012321 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G037082P00LogY ^ 2) * q11EdgeS004G037082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G037082P00LogY ^ 2) * q11EdgeS004G037082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G037082P00LogY ^ 2) * q11EdgeS004G037082P00LogH6)) = q11EdgeS004G037082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G037082P00LogY ^ 2) 5 0 q11EdgeS004G037082P00LogH6 q11EdgeS004G037082P00LogH5 q11EdgeS004G037082P00LogH6_exact hBridge32
theorem q11EdgeS004G037082P00LogH4_exact : hsum (q11EdgeS004G037082P00LogY ^ 2) 4 2 = q11EdgeS004G037082P00LogH4 := by
  have hBridge1 : q11EdgeS004G037082P00LogY = N3.frac (-239445755441) (1959577500111) := rfl
  have hInt2 : (1959577500111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1959577500111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3839943978941276205012321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-239445755441 : Int) * (-239445755441 : Int) * (3839943978941276205012321 : Int) = (57334269798711181104481 : Int) * 1959577500111 * 1959577500111 := rfl
  have hBridge6 : (q11EdgeS004G037082P00LogY * q11EdgeS004G037082P00LogY) = N3.frac (57334269798711181104481) (3839943978941276205012321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P00LogY ^ 2) = (q11EdgeS004G037082P00LogY * q11EdgeS004G037082P00LogY) := pow_two q11EdgeS004G037082P00LogY
  have hBridge8 : (q11EdgeS004G037082P00LogY ^ 2) = N3.frac (57334269798711181104481) (3839943978941276205012321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082P00LogH4 = N3.frac (1583533044316386625373180) (14079794589451346085045177) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G037082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3839943978941276205012321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (42239383768354038255135531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (57334269798711181104481 : Int) * (1 : Int) * (42239383768354038255135531 : Int) = (57334269798711181104481 : Int) * 3839943978941276205012321 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G037082P00LogY ^ 2) * q11EdgeS004G037082P00LogH5) = N3.frac (57334269798711181104481) (42239383768354038255135531) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42239383768354038255135531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14079794589451346085045177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 42239383768354038255135531 + (57334269798711181104481 : Int) * 9) * (14079794589451346085045177 : Int) = (1583533044316386625373180 : Int) * 9 * 42239383768354038255135531 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G037082P00LogY ^ 2) * q11EdgeS004G037082P00LogH5)) = N3.frac (1583533044316386625373180) (14079794589451346085045177) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14079794589451346085045177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14079794589451346085045177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1583533044316386625373180 : Int) * 14079794589451346085045177 = (1583533044316386625373180 : Int) * 14079794589451346085045177 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G037082P00LogY ^ 2) * q11EdgeS004G037082P00LogH5)) = q11EdgeS004G037082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G037082P00LogY ^ 2) 4 1 q11EdgeS004G037082P00LogH5 q11EdgeS004G037082P00LogH4 q11EdgeS004G037082P00LogH5_exact hBridge32
theorem q11EdgeS004G037082P00LogH3_exact : hsum (q11EdgeS004G037082P00LogY ^ 2) 3 3 = q11EdgeS004G037082P00LogH3 := by
  have hBridge1 : q11EdgeS004G037082P00LogY = N3.frac (-239445755441) (1959577500111) := rfl
  have hInt2 : (1959577500111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1959577500111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3839943978941276205012321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-239445755441 : Int) * (-239445755441 : Int) * (3839943978941276205012321 : Int) = (57334269798711181104481 : Int) * 1959577500111 * 1959577500111 := rfl
  have hBridge6 : (q11EdgeS004G037082P00LogY * q11EdgeS004G037082P00LogY) = N3.frac (57334269798711181104481) (3839943978941276205012321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P00LogY ^ 2) = (q11EdgeS004G037082P00LogY * q11EdgeS004G037082P00LogY) := pow_two q11EdgeS004G037082P00LogY
  have hBridge8 : (q11EdgeS004G037082P00LogY ^ 2) = N3.frac (57334269798711181104481) (3839943978941276205012321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082P00LogH3 = N3.frac (7814451062011389371713188957470724339563641880411) (54065622458493654341774876503303667495227126625817) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G037082P00LogH4 = N3.frac (1583533044316386625373180) (14079794589451346085045177) := rfl
  have hInt19 : (3839943978941276205012321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14079794589451346085045177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54065622458493654341774876503303667495227126625817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (57334269798711181104481 : Int) * (1583533044316386625373180 : Int) * (54065622458493654341774876503303667495227126625817 : Int) = (90790710798010180031063742713057554531195219580 : Int) * 3839943978941276205012321 * 14079794589451346085045177 := rfl
  have hBridge23 : ((q11EdgeS004G037082P00LogY ^ 2) * q11EdgeS004G037082P00LogH4) = N3.frac (90790710798010180031063742713057554531195219580) (54065622458493654341774876503303667495227126625817) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54065622458493654341774876503303667495227126625817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (54065622458493654341774876503303667495227126625817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 54065622458493654341774876503303667495227126625817 + (90790710798010180031063742713057554531195219580 : Int) * 7) * (54065622458493654341774876503303667495227126625817 : Int) = (7814451062011389371713188957470724339563641880411 : Int) * 7 * 54065622458493654341774876503303667495227126625817 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G037082P00LogY ^ 2) * q11EdgeS004G037082P00LogH4)) = N3.frac (7814451062011389371713188957470724339563641880411) (54065622458493654341774876503303667495227126625817) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (54065622458493654341774876503303667495227126625817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (54065622458493654341774876503303667495227126625817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7814451062011389371713188957470724339563641880411 : Int) * 54065622458493654341774876503303667495227126625817 = (7814451062011389371713188957470724339563641880411 : Int) * 54065622458493654341774876503303667495227126625817 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G037082P00LogY ^ 2) * q11EdgeS004G037082P00LogH4)) = q11EdgeS004G037082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G037082P00LogY ^ 2) 3 2 q11EdgeS004G037082P00LogH4 q11EdgeS004G037082P00LogH3 q11EdgeS004G037082P00LogH4_exact hBridge32
theorem q11EdgeS004G037082P00LogH2_exact : hsum (q11EdgeS004G037082P00LogY ^ 2) 2 4 = q11EdgeS004G037082P00LogH2 := by
  have hBridge1 : q11EdgeS004G037082P00LogY = N3.frac (-239445755441) (1959577500111) := rfl
  have hInt2 : (1959577500111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1959577500111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3839943978941276205012321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-239445755441 : Int) * (-239445755441 : Int) * (3839943978941276205012321 : Int) = (57334269798711181104481 : Int) * 1959577500111 * 1959577500111 := rfl
  have hBridge6 : (q11EdgeS004G037082P00LogY * q11EdgeS004G037082P00LogY) = N3.frac (57334269798711181104481) (3839943978941276205012321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P00LogY ^ 2) = (q11EdgeS004G037082P00LogY * q11EdgeS004G037082P00LogY) := pow_two q11EdgeS004G037082P00LogY
  have hBridge8 : (q11EdgeS004G037082P00LogY ^ 2) = N3.frac (57334269798711181104481) (3839943978941276205012321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082P00LogH2 = N3.frac (209849140654795877453890948712660130074894882444110749756863571425132799712) (1038044807136024734351359051851366720690650514924679491653190871058208456285) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G037082P00LogH3 = N3.frac (7814451062011389371713188957470724339563641880411) (54065622458493654341774876503303667495227126625817) := rfl
  have hInt19 : (3839943978941276205012321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (54065622458493654341774876503303667495227126625817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (207608961427204946870271810370273344138130102984935898330638174211641691257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (57334269798711181104481 : Int) * (7814451062011389371713188957470724339563641880411 : Int) * (207608961427204946870271810370273344138130102984935898330638174211641691257 : Int) = (448035845518186116723827668477357187352955891834970285245079442698221691 : Int) * 3839943978941276205012321 * 54065622458493654341774876503303667495227126625817 := rfl
  have hBridge23 : ((q11EdgeS004G037082P00LogY ^ 2) * q11EdgeS004G037082P00LogH3) = N3.frac (448035845518186116723827668477357187352955891834970285245079442698221691) (207608961427204946870271810370273344138130102984935898330638174211641691257) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (207608961427204946870271810370273344138130102984935898330638174211641691257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1038044807136024734351359051851366720690650514924679491653190871058208456285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 207608961427204946870271810370273344138130102984935898330638174211641691257 + (448035845518186116723827668477357187352955891834970285245079442698221691 : Int) * 5) * (1038044807136024734351359051851366720690650514924679491653190871058208456285 : Int) = (209849140654795877453890948712660130074894882444110749756863571425132799712 : Int) * 5 * 207608961427204946870271810370273344138130102984935898330638174211641691257 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G037082P00LogY ^ 2) * q11EdgeS004G037082P00LogH3)) = N3.frac (209849140654795877453890948712660130074894882444110749756863571425132799712) (1038044807136024734351359051851366720690650514924679491653190871058208456285) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1038044807136024734351359051851366720690650514924679491653190871058208456285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1038044807136024734351359051851366720690650514924679491653190871058208456285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (209849140654795877453890948712660130074894882444110749756863571425132799712 : Int) * 1038044807136024734351359051851366720690650514924679491653190871058208456285 = (209849140654795877453890948712660130074894882444110749756863571425132799712 : Int) * 1038044807136024734351359051851366720690650514924679491653190871058208456285 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G037082P00LogY ^ 2) * q11EdgeS004G037082P00LogH3)) = q11EdgeS004G037082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G037082P00LogY ^ 2) 2 3 q11EdgeS004G037082P00LogH3 q11EdgeS004G037082P00LogH2 q11EdgeS004G037082P00LogH3_exact hBridge32
theorem q11EdgeS004G037082P00LogH1_exact : hsum (q11EdgeS004G037082P00LogY ^ 2) 1 5 = q11EdgeS004G037082P00LogH1 := by
  have hBridge1 : q11EdgeS004G037082P00LogY = N3.frac (-239445755441) (1959577500111) := rfl
  have hInt2 : (1959577500111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1959577500111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3839943978941276205012321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-239445755441 : Int) * (-239445755441 : Int) * (3839943978941276205012321 : Int) = (57334269798711181104481 : Int) * 1959577500111 * 1959577500111 := rfl
  have hBridge6 : (q11EdgeS004G037082P00LogY * q11EdgeS004G037082P00LogY) = N3.frac (57334269798711181104481) (3839943978941276205012321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P00LogY ^ 2) = (q11EdgeS004G037082P00LogY * q11EdgeS004G037082P00LogY) := pow_two q11EdgeS004G037082P00LogY
  have hBridge8 : (q11EdgeS004G037082P00LogY ^ 2) = N3.frac (57334269798711181104481) (3839943978941276205012321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082P00LogH1 = N3.frac (1340709516258408585372616448102555345652603939519778817113498398760656946682682050301597741523671967) (3986033907033236482225294958077548735856667231480473322588999227543573704447235756283161384814887485) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G037082P00LogH2 = N3.frac (209849140654795877453890948712660130074894882444110749756863571425132799712) (1038044807136024734351359051851366720690650514924679491653190871058208456285) := rfl
  have hInt19 : (3839943978941276205012321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1038044807136024734351359051851366720690650514924679491653190871058208456285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3986033907033236482225294958077548735856667231480473322588999227543573704447235756283161384814887485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (57334269798711181104481 : Int) * (209849140654795877453890948712660130074894882444110749756863571425132799712 : Int) * (3986033907033236482225294958077548735856667231480473322588999227543573704447235756283161384814887485 : Int) = (12031547247329757964184795410039100367048195692954376250498656246132378533603464873877279918709472 : Int) * 3839943978941276205012321 * 1038044807136024734351359051851366720690650514924679491653190871058208456285 := rfl
  have hBridge23 : ((q11EdgeS004G037082P00LogY ^ 2) * q11EdgeS004G037082P00LogH2) = N3.frac (12031547247329757964184795410039100367048195692954376250498656246132378533603464873877279918709472) (3986033907033236482225294958077548735856667231480473322588999227543573704447235756283161384814887485) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3986033907033236482225294958077548735856667231480473322588999227543573704447235756283161384814887485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3986033907033236482225294958077548735856667231480473322588999227543573704447235756283161384814887485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3986033907033236482225294958077548735856667231480473322588999227543573704447235756283161384814887485 + (12031547247329757964184795410039100367048195692954376250498656246132378533603464873877279918709472 : Int) * 3) * (3986033907033236482225294958077548735856667231480473322588999227543573704447235756283161384814887485 : Int) = (1340709516258408585372616448102555345652603939519778817113498398760656946682682050301597741523671967 : Int) * 3 * 3986033907033236482225294958077548735856667231480473322588999227543573704447235756283161384814887485 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G037082P00LogY ^ 2) * q11EdgeS004G037082P00LogH2)) = N3.frac (1340709516258408585372616448102555345652603939519778817113498398760656946682682050301597741523671967) (3986033907033236482225294958077548735856667231480473322588999227543573704447235756283161384814887485) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3986033907033236482225294958077548735856667231480473322588999227543573704447235756283161384814887485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3986033907033236482225294958077548735856667231480473322588999227543573704447235756283161384814887485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1340709516258408585372616448102555345652603939519778817113498398760656946682682050301597741523671967 : Int) * 3986033907033236482225294958077548735856667231480473322588999227543573704447235756283161384814887485 = (1340709516258408585372616448102555345652603939519778817113498398760656946682682050301597741523671967 : Int) * 3986033907033236482225294958077548735856667231480473322588999227543573704447235756283161384814887485 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G037082P00LogY ^ 2) * q11EdgeS004G037082P00LogH2)) = q11EdgeS004G037082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G037082P00LogY ^ 2) 1 4 q11EdgeS004G037082P00LogH2 q11EdgeS004G037082P00LogH1 q11EdgeS004G037082P00LogH2_exact hBridge32
theorem q11EdgeS004G037082P00LogH0_exact : hsum (q11EdgeS004G037082P00LogY ^ 2) 0 6 = q11EdgeS004G037082P00LogH0 := by
  have hBridge1 : q11EdgeS004G037082P00LogY = N3.frac (-239445755441) (1959577500111) := rfl
  have hInt2 : (1959577500111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1959577500111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3839943978941276205012321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-239445755441 : Int) * (-239445755441 : Int) * (3839943978941276205012321 : Int) = (57334269798711181104481 : Int) * 1959577500111 * 1959577500111 := rfl
  have hBridge6 : (q11EdgeS004G037082P00LogY * q11EdgeS004G037082P00LogY) = N3.frac (57334269798711181104481) (3839943978941276205012321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P00LogY ^ 2) = (q11EdgeS004G037082P00LogY * q11EdgeS004G037082P00LogY) := pow_two q11EdgeS004G037082P00LogY
  have hBridge8 : (q11EdgeS004G037082P00LogY ^ 2) = N3.frac (57334269798711181104481) (3839943978941276205012321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082P00LogH0 = N3.frac (15383015502294906297428038932209810868604056938818704516084677355308066558153472571963405836581635808268185213656396451486812) (15306146901168047144833604982168777825096689035641560193235565410501982458449080349228251289449081288227582080805098653702685) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G037082P00LogH1 = N3.frac (1340709516258408585372616448102555345652603939519778817113498398760656946682682050301597741523671967) (3986033907033236482225294958077548735856667231480473322588999227543573704447235756283161384814887485) := rfl
  have hInt19 : (3839943978941276205012321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3986033907033236482225294958077548735856667231480473322588999227543573704447235756283161384814887485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15306146901168047144833604982168777825096689035641560193235565410501982458449080349228251289449081288227582080805098653702685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (57334269798711181104481 : Int) * (1340709516258408585372616448102555345652603939519778817113498398760656946682682050301597741523671967 : Int) * (15306146901168047144833604982168777825096689035641560193235565410501982458449080349228251289449081288227582080805098653702685 : Int) = (76868601126859152594433950041033043507367903177144322849111944806084099704392222735154547132554520040603132851297797784127 : Int) * 3839943978941276205012321 * 3986033907033236482225294958077548735856667231480473322588999227543573704447235756283161384814887485 := rfl
  have hBridge23 : ((q11EdgeS004G037082P00LogY ^ 2) * q11EdgeS004G037082P00LogH1) = N3.frac (76868601126859152594433950041033043507367903177144322849111944806084099704392222735154547132554520040603132851297797784127) (15306146901168047144833604982168777825096689035641560193235565410501982458449080349228251289449081288227582080805098653702685) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15306146901168047144833604982168777825096689035641560193235565410501982458449080349228251289449081288227582080805098653702685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (15306146901168047144833604982168777825096689035641560193235565410501982458449080349228251289449081288227582080805098653702685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15306146901168047144833604982168777825096689035641560193235565410501982458449080349228251289449081288227582080805098653702685 + (76868601126859152594433950041033043507367903177144322849111944806084099704392222735154547132554520040603132851297797784127 : Int) * 1) * (15306146901168047144833604982168777825096689035641560193235565410501982458449080349228251289449081288227582080805098653702685 : Int) = (15383015502294906297428038932209810868604056938818704516084677355308066558153472571963405836581635808268185213656396451486812 : Int) * 1 * 15306146901168047144833604982168777825096689035641560193235565410501982458449080349228251289449081288227582080805098653702685 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G037082P00LogY ^ 2) * q11EdgeS004G037082P00LogH1)) = N3.frac (15383015502294906297428038932209810868604056938818704516084677355308066558153472571963405836581635808268185213656396451486812) (15306146901168047144833604982168777825096689035641560193235565410501982458449080349228251289449081288227582080805098653702685) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15306146901168047144833604982168777825096689035641560193235565410501982458449080349228251289449081288227582080805098653702685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15306146901168047144833604982168777825096689035641560193235565410501982458449080349228251289449081288227582080805098653702685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15383015502294906297428038932209810868604056938818704516084677355308066558153472571963405836581635808268185213656396451486812 : Int) * 15306146901168047144833604982168777825096689035641560193235565410501982458449080349228251289449081288227582080805098653702685 = (15383015502294906297428038932209810868604056938818704516084677355308066558153472571963405836581635808268185213656396451486812 : Int) * 15306146901168047144833604982168777825096689035641560193235565410501982458449080349228251289449081288227582080805098653702685 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G037082P00LogY ^ 2) * q11EdgeS004G037082P00LogH1)) = q11EdgeS004G037082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G037082P00LogY ^ 2) 0 5 q11EdgeS004G037082P00LogH1 q11EdgeS004G037082P00LogH0 q11EdgeS004G037082P00LogH1_exact hBridge32
theorem q11EdgeS004G037082P00LogP0_exact : (q11EdgeS004G037082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G037082P00LogP0 := by
  have hBridge1 : q11EdgeS004G037082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G037082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G037082P00LogP1_exact : (q11EdgeS004G037082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G037082P00LogP1 := by
  have hBridge1 : q11EdgeS004G037082P00LogP1 = N3.frac (57334269798711181104481) (3839943978941276205012321) := rfl
  have hBridge2 : q11EdgeS004G037082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G037082P00LogY = N3.frac (-239445755441) (1959577500111) := rfl
  have hInt4 : (1959577500111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1959577500111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3839943978941276205012321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-239445755441 : Int) * (-239445755441 : Int) * (3839943978941276205012321 : Int) = (57334269798711181104481 : Int) * 1959577500111 * 1959577500111 := rfl
  have hBridge8 : (q11EdgeS004G037082P00LogY * q11EdgeS004G037082P00LogY) = N3.frac (57334269798711181104481) (3839943978941276205012321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082P00LogY ^ 2) = (q11EdgeS004G037082P00LogY * q11EdgeS004G037082P00LogY) := pow_two q11EdgeS004G037082P00LogY
  have hBridge10 : (q11EdgeS004G037082P00LogY ^ 2) = N3.frac (57334269798711181104481) (3839943978941276205012321) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3839943978941276205012321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3839943978941276205012321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (57334269798711181104481 : Int) * (3839943978941276205012321 : Int) = (57334269798711181104481 : Int) * 1 * 3839943978941276205012321 := rfl
  have hBridge15 : (q11EdgeS004G037082P00LogP0 * (q11EdgeS004G037082P00LogY ^ 2)) = N3.frac (57334269798711181104481) (3839943978941276205012321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3839943978941276205012321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3839943978941276205012321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (57334269798711181104481 : Int) * 3839943978941276205012321 = (57334269798711181104481 : Int) * 3839943978941276205012321 := rfl
  have hBridge19 : (q11EdgeS004G037082P00LogP0 * (q11EdgeS004G037082P00LogY ^ 2)) = q11EdgeS004G037082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082P00LogY ^ 2) 0 q11EdgeS004G037082P00LogP0 q11EdgeS004G037082P00LogP1 q11EdgeS004G037082P00LogP0_exact hBridge19
theorem q11EdgeS004G037082P00LogP2_exact : (q11EdgeS004G037082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G037082P00LogP2 := by
  have hBridge1 : q11EdgeS004G037082P00LogP2 = N3.frac (3287218493351405059443612340093046815038279361) (14745169761407360275029511773628272953243761807041) := rfl
  have hBridge2 : q11EdgeS004G037082P00LogP1 = N3.frac (57334269798711181104481) (3839943978941276205012321) := rfl
  have hBridge3 : q11EdgeS004G037082P00LogY = N3.frac (-239445755441) (1959577500111) := rfl
  have hInt4 : (1959577500111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1959577500111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3839943978941276205012321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-239445755441 : Int) * (-239445755441 : Int) * (3839943978941276205012321 : Int) = (57334269798711181104481 : Int) * 1959577500111 * 1959577500111 := rfl
  have hBridge8 : (q11EdgeS004G037082P00LogY * q11EdgeS004G037082P00LogY) = N3.frac (57334269798711181104481) (3839943978941276205012321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082P00LogY ^ 2) = (q11EdgeS004G037082P00LogY * q11EdgeS004G037082P00LogY) := pow_two q11EdgeS004G037082P00LogY
  have hBridge10 : (q11EdgeS004G037082P00LogY ^ 2) = N3.frac (57334269798711181104481) (3839943978941276205012321) := hBridge9.trans hBridge8
  have hInt11 : (3839943978941276205012321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3839943978941276205012321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14745169761407360275029511773628272953243761807041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (57334269798711181104481 : Int) * (57334269798711181104481 : Int) * (14745169761407360275029511773628272953243761807041 : Int) = (3287218493351405059443612340093046815038279361 : Int) * 3839943978941276205012321 * 3839943978941276205012321 := rfl
  have hBridge15 : (q11EdgeS004G037082P00LogP1 * (q11EdgeS004G037082P00LogY ^ 2)) = N3.frac (3287218493351405059443612340093046815038279361) (14745169761407360275029511773628272953243761807041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14745169761407360275029511773628272953243761807041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14745169761407360275029511773628272953243761807041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3287218493351405059443612340093046815038279361 : Int) * 14745169761407360275029511773628272953243761807041 = (3287218493351405059443612340093046815038279361 : Int) * 14745169761407360275029511773628272953243761807041 := rfl
  have hBridge19 : (q11EdgeS004G037082P00LogP1 * (q11EdgeS004G037082P00LogY ^ 2)) = q11EdgeS004G037082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082P00LogY ^ 2) 1 q11EdgeS004G037082P00LogP1 q11EdgeS004G037082P00LogP2 q11EdgeS004G037082P00LogP1_exact hBridge19
theorem q11EdgeS004G037082P00LogP3_exact : (q11EdgeS004G037082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G037082P00LogP3 := by
  have hBridge1 : q11EdgeS004G037082P00LogP3 = N3.frac (188470271985122334579294318680045198200617086613496401914249806916641) (56620625843783167328255948282801821128580937177709790453810411148629552161) := rfl
  have hBridge2 : q11EdgeS004G037082P00LogP2 = N3.frac (3287218493351405059443612340093046815038279361) (14745169761407360275029511773628272953243761807041) := rfl
  have hBridge3 : q11EdgeS004G037082P00LogY = N3.frac (-239445755441) (1959577500111) := rfl
  have hInt4 : (1959577500111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1959577500111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3839943978941276205012321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-239445755441 : Int) * (-239445755441 : Int) * (3839943978941276205012321 : Int) = (57334269798711181104481 : Int) * 1959577500111 * 1959577500111 := rfl
  have hBridge8 : (q11EdgeS004G037082P00LogY * q11EdgeS004G037082P00LogY) = N3.frac (57334269798711181104481) (3839943978941276205012321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082P00LogY ^ 2) = (q11EdgeS004G037082P00LogY * q11EdgeS004G037082P00LogY) := pow_two q11EdgeS004G037082P00LogY
  have hBridge10 : (q11EdgeS004G037082P00LogY ^ 2) = N3.frac (57334269798711181104481) (3839943978941276205012321) := hBridge9.trans hBridge8
  have hInt11 : (14745169761407360275029511773628272953243761807041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3839943978941276205012321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (56620625843783167328255948282801821128580937177709790453810411148629552161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3287218493351405059443612340093046815038279361 : Int) * (57334269798711181104481 : Int) * (56620625843783167328255948282801821128580937177709790453810411148629552161 : Int) = (188470271985122334579294318680045198200617086613496401914249806916641 : Int) * 14745169761407360275029511773628272953243761807041 * 3839943978941276205012321 := rfl
  have hBridge15 : (q11EdgeS004G037082P00LogP2 * (q11EdgeS004G037082P00LogY ^ 2)) = N3.frac (188470271985122334579294318680045198200617086613496401914249806916641) (56620625843783167328255948282801821128580937177709790453810411148629552161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (56620625843783167328255948282801821128580937177709790453810411148629552161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (56620625843783167328255948282801821128580937177709790453810411148629552161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (188470271985122334579294318680045198200617086613496401914249806916641 : Int) * 56620625843783167328255948282801821128580937177709790453810411148629552161 = (188470271985122334579294318680045198200617086613496401914249806916641 : Int) * 56620625843783167328255948282801821128580937177709790453810411148629552161 := rfl
  have hBridge19 : (q11EdgeS004G037082P00LogP2 * (q11EdgeS004G037082P00LogY ^ 2)) = q11EdgeS004G037082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082P00LogY ^ 2) 2 q11EdgeS004G037082P00LogP2 q11EdgeS004G037082P00LogP3 q11EdgeS004G037082P00LogP2_exact hBridge19
theorem q11EdgeS004G037082P00LogP4_exact : (q11EdgeS004G037082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G037082P00LogP4 := by
  have hBridge1 : q11EdgeS004G037082P00LogP4 = N3.frac (10805805423031481468997099065956306384501007108098252268927388901602597250244035739478568321) (217420031292721989939561543167866294683090939898934908504854503320558565697121950342717893717175681) := rfl
  have hBridge2 : q11EdgeS004G037082P00LogP3 = N3.frac (188470271985122334579294318680045198200617086613496401914249806916641) (56620625843783167328255948282801821128580937177709790453810411148629552161) := rfl
  have hBridge3 : q11EdgeS004G037082P00LogY = N3.frac (-239445755441) (1959577500111) := rfl
  have hInt4 : (1959577500111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1959577500111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3839943978941276205012321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-239445755441 : Int) * (-239445755441 : Int) * (3839943978941276205012321 : Int) = (57334269798711181104481 : Int) * 1959577500111 * 1959577500111 := rfl
  have hBridge8 : (q11EdgeS004G037082P00LogY * q11EdgeS004G037082P00LogY) = N3.frac (57334269798711181104481) (3839943978941276205012321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082P00LogY ^ 2) = (q11EdgeS004G037082P00LogY * q11EdgeS004G037082P00LogY) := pow_two q11EdgeS004G037082P00LogY
  have hBridge10 : (q11EdgeS004G037082P00LogY ^ 2) = N3.frac (57334269798711181104481) (3839943978941276205012321) := hBridge9.trans hBridge8
  have hInt11 : (56620625843783167328255948282801821128580937177709790453810411148629552161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3839943978941276205012321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (217420031292721989939561543167866294683090939898934908504854503320558565697121950342717893717175681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (188470271985122334579294318680045198200617086613496401914249806916641 : Int) * (57334269798711181104481 : Int) * (217420031292721989939561543167866294683090939898934908504854503320558565697121950342717893717175681 : Int) = (10805805423031481468997099065956306384501007108098252268927388901602597250244035739478568321 : Int) * 56620625843783167328255948282801821128580937177709790453810411148629552161 * 3839943978941276205012321 := rfl
  have hBridge15 : (q11EdgeS004G037082P00LogP3 * (q11EdgeS004G037082P00LogY ^ 2)) = N3.frac (10805805423031481468997099065956306384501007108098252268927388901602597250244035739478568321) (217420031292721989939561543167866294683090939898934908504854503320558565697121950342717893717175681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (217420031292721989939561543167866294683090939898934908504854503320558565697121950342717893717175681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (217420031292721989939561543167866294683090939898934908504854503320558565697121950342717893717175681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10805805423031481468997099065956306384501007108098252268927388901602597250244035739478568321 : Int) * 217420031292721989939561543167866294683090939898934908504854503320558565697121950342717893717175681 = (10805805423031481468997099065956306384501007108098252268927388901602597250244035739478568321 : Int) * 217420031292721989939561543167866294683090939898934908504854503320558565697121950342717893717175681 := rfl
  have hBridge19 : (q11EdgeS004G037082P00LogP3 * (q11EdgeS004G037082P00LogY ^ 2)) = q11EdgeS004G037082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082P00LogY ^ 2) 3 q11EdgeS004G037082P00LogP3 q11EdgeS004G037082P00LogP4 q11EdgeS004G037082P00LogP3_exact hBridge19
theorem q11EdgeS004G037082P00LogP5_exact : (q11EdgeS004G037082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G037082P00LogP5 := by
  have hBridge1 : q11EdgeS004G037082P00LogP5 = N3.frac (619542963516463366226675358753227708401642446579437604374142714164235729999257622970985442838975074951557397746401) (834880740063711662445469362663751517732546674671357828721939931481926315915404382685177343060858979357868113498459926565601) := rfl
  have hBridge2 : q11EdgeS004G037082P00LogP4 = N3.frac (10805805423031481468997099065956306384501007108098252268927388901602597250244035739478568321) (217420031292721989939561543167866294683090939898934908504854503320558565697121950342717893717175681) := rfl
  have hBridge3 : q11EdgeS004G037082P00LogY = N3.frac (-239445755441) (1959577500111) := rfl
  have hInt4 : (1959577500111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1959577500111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3839943978941276205012321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-239445755441 : Int) * (-239445755441 : Int) * (3839943978941276205012321 : Int) = (57334269798711181104481 : Int) * 1959577500111 * 1959577500111 := rfl
  have hBridge8 : (q11EdgeS004G037082P00LogY * q11EdgeS004G037082P00LogY) = N3.frac (57334269798711181104481) (3839943978941276205012321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082P00LogY ^ 2) = (q11EdgeS004G037082P00LogY * q11EdgeS004G037082P00LogY) := pow_two q11EdgeS004G037082P00LogY
  have hBridge10 : (q11EdgeS004G037082P00LogY ^ 2) = N3.frac (57334269798711181104481) (3839943978941276205012321) := hBridge9.trans hBridge8
  have hInt11 : (217420031292721989939561543167866294683090939898934908504854503320558565697121950342717893717175681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3839943978941276205012321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (834880740063711662445469362663751517732546674671357828721939931481926315915404382685177343060858979357868113498459926565601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10805805423031481468997099065956306384501007108098252268927388901602597250244035739478568321 : Int) * (57334269798711181104481 : Int) * (834880740063711662445469362663751517732546674671357828721939931481926315915404382685177343060858979357868113498459926565601 : Int) = (619542963516463366226675358753227708401642446579437604374142714164235729999257622970985442838975074951557397746401 : Int) * 217420031292721989939561543167866294683090939898934908504854503320558565697121950342717893717175681 * 3839943978941276205012321 := rfl
  have hBridge15 : (q11EdgeS004G037082P00LogP4 * (q11EdgeS004G037082P00LogY ^ 2)) = N3.frac (619542963516463366226675358753227708401642446579437604374142714164235729999257622970985442838975074951557397746401) (834880740063711662445469362663751517732546674671357828721939931481926315915404382685177343060858979357868113498459926565601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (834880740063711662445469362663751517732546674671357828721939931481926315915404382685177343060858979357868113498459926565601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (834880740063711662445469362663751517732546674671357828721939931481926315915404382685177343060858979357868113498459926565601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (619542963516463366226675358753227708401642446579437604374142714164235729999257622970985442838975074951557397746401 : Int) * 834880740063711662445469362663751517732546674671357828721939931481926315915404382685177343060858979357868113498459926565601 = (619542963516463366226675358753227708401642446579437604374142714164235729999257622970985442838975074951557397746401 : Int) * 834880740063711662445469362663751517732546674671357828721939931481926315915404382685177343060858979357868113498459926565601 := rfl
  have hBridge19 : (q11EdgeS004G037082P00LogP4 * (q11EdgeS004G037082P00LogY ^ 2)) = q11EdgeS004G037082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082P00LogY ^ 2) 4 q11EdgeS004G037082P00LogP4 q11EdgeS004G037082P00LogP5 q11EdgeS004G037082P00LogP4_exact hBridge19
theorem q11EdgeS004G037082P00LogP6_exact : (q11EdgeS004G037082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G037082P00LogP6 := by
  have hBridge1 : q11EdgeS004G037082P00LogP6 = N3.frac (35521043422145988703090556547736060511871786771299050526606698784830914958465759144416757047274868120925058808713030465197349683522722881) (3205895270941686309180897369983408091930348165699867444853976703166808991390033267357025960861250661919844463520631985538909707949440117579419769921) := rfl
  have hBridge2 : q11EdgeS004G037082P00LogP5 = N3.frac (619542963516463366226675358753227708401642446579437604374142714164235729999257622970985442838975074951557397746401) (834880740063711662445469362663751517732546674671357828721939931481926315915404382685177343060858979357868113498459926565601) := rfl
  have hBridge3 : q11EdgeS004G037082P00LogY = N3.frac (-239445755441) (1959577500111) := rfl
  have hInt4 : (1959577500111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1959577500111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3839943978941276205012321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-239445755441 : Int) * (-239445755441 : Int) * (3839943978941276205012321 : Int) = (57334269798711181104481 : Int) * 1959577500111 * 1959577500111 := rfl
  have hBridge8 : (q11EdgeS004G037082P00LogY * q11EdgeS004G037082P00LogY) = N3.frac (57334269798711181104481) (3839943978941276205012321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082P00LogY ^ 2) = (q11EdgeS004G037082P00LogY * q11EdgeS004G037082P00LogY) := pow_two q11EdgeS004G037082P00LogY
  have hBridge10 : (q11EdgeS004G037082P00LogY ^ 2) = N3.frac (57334269798711181104481) (3839943978941276205012321) := hBridge9.trans hBridge8
  have hInt11 : (834880740063711662445469362663751517732546674671357828721939931481926315915404382685177343060858979357868113498459926565601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3839943978941276205012321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3205895270941686309180897369983408091930348165699867444853976703166808991390033267357025960861250661919844463520631985538909707949440117579419769921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (619542963516463366226675358753227708401642446579437604374142714164235729999257622970985442838975074951557397746401 : Int) * (57334269798711181104481 : Int) * (3205895270941686309180897369983408091930348165699867444853976703166808991390033267357025960861250661919844463520631985538909707949440117579419769921 : Int) = (35521043422145988703090556547736060511871786771299050526606698784830914958465759144416757047274868120925058808713030465197349683522722881 : Int) * 834880740063711662445469362663751517732546674671357828721939931481926315915404382685177343060858979357868113498459926565601 * 3839943978941276205012321 := rfl
  have hBridge15 : (q11EdgeS004G037082P00LogP5 * (q11EdgeS004G037082P00LogY ^ 2)) = N3.frac (35521043422145988703090556547736060511871786771299050526606698784830914958465759144416757047274868120925058808713030465197349683522722881) (3205895270941686309180897369983408091930348165699867444853976703166808991390033267357025960861250661919844463520631985538909707949440117579419769921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3205895270941686309180897369983408091930348165699867444853976703166808991390033267357025960861250661919844463520631985538909707949440117579419769921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3205895270941686309180897369983408091930348165699867444853976703166808991390033267357025960861250661919844463520631985538909707949440117579419769921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (35521043422145988703090556547736060511871786771299050526606698784830914958465759144416757047274868120925058808713030465197349683522722881 : Int) * 3205895270941686309180897369983408091930348165699867444853976703166808991390033267357025960861250661919844463520631985538909707949440117579419769921 = (35521043422145988703090556547736060511871786771299050526606698784830914958465759144416757047274868120925058808713030465197349683522722881 : Int) * 3205895270941686309180897369983408091930348165699867444853976703166808991390033267357025960861250661919844463520631985538909707949440117579419769921 := rfl
  have hBridge19 : (q11EdgeS004G037082P00LogP5 * (q11EdgeS004G037082P00LogY ^ 2)) = q11EdgeS004G037082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082P00LogY ^ 2) 5 q11EdgeS004G037082P00LogP5 q11EdgeS004G037082P00LogP6 q11EdgeS004G037082P00LogP5_exact hBridge19
def q11EdgeS004G037082P00LogPositive : QI := ⟨((1254193076105 : Rat) / 1099511627776), ((627096538057 : Rat) / 549755813888)⟩
theorem q11EdgeS004G037082P00LogPositive_exact : logPos q11EdgeS004G037082P00LogArgument q11EdgeS004G037082P00LogK = q11EdgeS004G037082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G037082P00LogArgument q11EdgeS004G037082P00LogK q11EdgeS004G037082P00LogDown q11EdgeS004G037082P00LogUp q11EdgeS004G037082P00LogY q11EdgeS004G037082P00LogH0 q11EdgeS004G037082P00LogP6 q11EdgeS004G037082P00LogPositive
    q11EdgeS004G037082P00LogDown_exact q11EdgeS004G037082P00LogUp_exact q11EdgeS004G037082P00LogY_exact q11EdgeS004G037082P00LogH0_exact q11EdgeS004G037082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G037082P00LogDown = N3.frac (860065872335) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G037082P00LogUp = N3.frac (53754117021) (68719476736) := rfl
  have hBridge6 : q11EdgeS004G037082P00LogY = N3.frac (-239445755441) (1959577500111) := rfl
  have hBridge7 : q11EdgeS004G037082P00LogH0 = N3.frac (15383015502294906297428038932209810868604056938818704516084677355308066558153472571963405836581635808268185213656396451486812) (15306146901168047144833604982168777825096689035641560193235565410501982458449080349228251289449081288227582080805098653702685) := rfl
  have hBridge8 : q11EdgeS004G037082P00LogP6 = N3.frac (35521043422145988703090556547736060511871786771299050526606698784830914958465759144416757047274868120925058808713030465197349683522722881) (3205895270941686309180897369983408091930348165699867444853976703166808991390033267357025960861250661919844463520631985538909707949440117579419769921) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (860065872335 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 860065872334 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G037082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1959577500111 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1959577500110 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-239445755441 : Int) * 1 < (0 : Int) * 1959577500111 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 239445755440 rfl
  have hBridge16 : q11EdgeS004G037082P00LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G037082P00LogY) = N3.frac (239445755441) (1959577500111) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-239445755441) (1959577500111))
  have hInt18 : (1959577500111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (15306146901168047144833604982168777825096689035641560193235565410501982458449080349228251289449081288227582080805098653702685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (29993581080922611209984826800022368381579141497325631902516279359647096291537222800927671509914742981210632747942114818045439166148498035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-239445755441 : Int) * (15383015502294906297428038932209810868604056938818704516084677355308066558153472571963405836581635808268185213656396451486812 : Int) * (29993581080922611209984826800022368381579141497325631902516279359647096291537222800927671509914742981210632747942114818045439166148498035 : Int) = (-3683397767907617907553965017458137150944630802832822620994853904866485968298166998011250947147558379178312242410061838128051406988744092 : Int) * 1959577500111 * 15306146901168047144833604982168777825096689035641560193235565410501982458449080349228251289449081288227582080805098653702685 := rfl
  have hBridge22 : (q11EdgeS004G037082P00LogY * q11EdgeS004G037082P00LogH0) = N3.frac (-3683397767907617907553965017458137150944630802832822620994853904866485968298166998011250947147558379178312242410061838128051406988744092) (29993581080922611209984826800022368381579141497325631902516279359647096291537222800927671509914742981210632747942114818045439166148498035) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (29993581080922611209984826800022368381579141497325631902516279359647096291537222800927671509914742981210632747942114818045439166148498035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (29993581080922611209984826800022368381579141497325631902516279359647096291537222800927671509914742981210632747942114818045439166148498035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-3683397767907617907553965017458137150944630802832822620994853904866485968298166998011250947147558379178312242410061838128051406988744092 : Int) * (29993581080922611209984826800022368381579141497325631902516279359647096291537222800927671509914742981210632747942114818045439166148498035 : Int) = (-7366795535815235815107930034916274301889261605665645241989707809732971936596333996022501894295116758356624484820123676256102813977488184 : Int) * 1 * 29993581080922611209984826800022368381579141497325631902516279359647096291537222800927671509914742981210632747942114818045439166148498035 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G037082P00LogY * q11EdgeS004G037082P00LogH0)) = N3.frac (-7366795535815235815107930034916274301889261605665645241989707809732971936596333996022501894295116758356624484820123676256102813977488184) (29993581080922611209984826800022368381579141497325631902516279359647096291537222800927671509914742981210632747942114818045439166148498035) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1959577500111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3205895270941686309180897369983408091930348165699867444853976703166808991390033267357025960861250661919844463520631985538909707949440117579419769921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6282200240649586678603457096347741478332800130876000644311028819428649060377118713008606232496217300613832837687703960093162988624112969588373297243683971961231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (239445755441 : Int) * (35521043422145988703090556547736060511871786771299050526606698784830914958465759144416757047274868120925058808713030465197349683522722881 : Int) * (6282200240649586678603457096347741478332800130876000644311028819428649060377118713008606232496217300613832837687703960093162988624112969588373297243683971961231 : Int) = (8505363076268310134399370164005789987542429132388171450269369860824975143681060836666424208524091347588548846199643092719627054122140650330340945521 : Int) * 1959577500111 * 3205895270941686309180897369983408091930348165699867444853976703166808991390033267357025960861250661919844463520631985538909707949440117579419769921 := rfl
  have hBridge32 : ((-q11EdgeS004G037082P00LogY) * q11EdgeS004G037082P00LogP6) = N3.frac (8505363076268310134399370164005789987542429132388171450269369860824975143681060836666424208524091347588548846199643092719627054122140650330340945521) (6282200240649586678603457096347741478332800130876000644311028819428649060377118713008606232496217300613832837687703960093162988624112969588373297243683971961231) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1959577500111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1959577500111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3839943978941276205012321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-239445755441 : Int) * (-239445755441 : Int) * (3839943978941276205012321 : Int) = (57334269798711181104481 : Int) * 1959577500111 * 1959577500111 := rfl
  have hBridge37 : (q11EdgeS004G037082P00LogY * q11EdgeS004G037082P00LogY) = N3.frac (57334269798711181104481) (3839943978941276205012321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G037082P00LogY ^ 2) = (q11EdgeS004G037082P00LogY * q11EdgeS004G037082P00LogY) := pow_two q11EdgeS004G037082P00LogY
  have hBridge39 : (q11EdgeS004G037082P00LogY ^ 2) = N3.frac (57334269798711181104481) (3839943978941276205012321) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3839943978941276205012321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3839943978941276205012321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3839943978941276205012321 - (57334269798711181104481 : Int) * 1) * (3839943978941276205012321 : Int) = (3782609709142565023907840 : Int) * 1 * 3839943978941276205012321 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G037082P00LogY ^ 2)) = N3.frac (3782609709142565023907840) (3839943978941276205012321) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (6282200240649586678603457096347741478332800130876000644311028819428649060377118713008606232496217300613832837687703960093162988624112969588373297243683971961231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3839943978941276205012321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6188400600471961060603871627635873095305711339489200514423864225670615165664881060558186721715221462947739711151758689509925176107485336498537531892989941514240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3782609709142565023907840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (8505363076268310134399370164005789987542429132388171450269369860824975143681060836666424208524091347588548846199643092719627054122140650330340945521 : Int) * 3839943978941276205012321 * (6188400600471961060603871627635873095305711339489200514423864225670615165664881060558186721715221462947739711151758689509925176107485336498537531892989941514240 : Int) = (8505363076268310134399370164005789987542429132388171450269369860824975143681060836666424208524091347588548846199643092719627054122140650330340945521 : Int) * 6282200240649586678603457096347741478332800130876000644311028819428649060377118713008606232496217300613832837687703960093162988624112969588373297243683971961231 * (3782609709142565023907840 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G037082P00LogY) * q11EdgeS004G037082P00LogP6) / ((1 : Rat) - (q11EdgeS004G037082P00LogY ^ 2))) = N3.frac (8505363076268310134399370164005789987542429132388171450269369860824975143681060836666424208524091347588548846199643092719627054122140650330340945521) (6188400600471961060603871627635873095305711339489200514423864225670615165664881060558186721715221462947739711151758689509925176107485336498537531892989941514240) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (6188400600471961060603871627635873095305711339489200514423864225670615165664881060558186721715221462947739711151758689509925176107485336498537531892989941514240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (3094200300235980530301935813817936547652855669744600257211932112835307582832440530279093360857610731473869855575879344754962588053742668249268765946494970757120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (8505363076268310134399370164005789987542429132388171450269369860824975143681060836666424208524091347588548846199643092719627054122140650330340945521 : Int) * (3094200300235980530301935813817936547652855669744600257211932112835307582832440530279093360857610731473869855575879344754962588053742668249268765946494970757120 : Int) = (8505363076268310134399370164005789987542429132388171450269369860824975143681060836666424208524091347588548846199643092719627054122140650330340945521 : Int) * 1 * 6188400600471961060603871627635873095305711339489200514423864225670615165664881060558186721715221462947739711151758689509925176107485336498537531892989941514240 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G037082P00LogY) * q11EdgeS004G037082P00LogP6) / ((1 : Rat) - (q11EdgeS004G037082P00LogY ^ 2)))) = N3.frac (8505363076268310134399370164005789987542429132388171450269369860824975143681060836666424208524091347588548846199643092719627054122140650330340945521) (3094200300235980530301935813817936547652855669744600257211932112835307582832440530279093360857610731473869855575879344754962588053742668249268765946494970757120) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS004G037082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G037082P00LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G037082P00LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G037082P00LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((53754117021 : Int) * 1099511627776 - (860065872335 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G037082P00LogUp - q11EdgeS004G037082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (860065872335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (860065872335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (860065872335 : Int) = (1 : Int) * 1099511627776 * (860065872335 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G037082P00LogUp - q11EdgeS004G037082P00LogDown) / q11EdgeS004G037082P00LogDown) = N3.frac (1) (860065872335) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (29993581080922611209984826800022368381579141497325631902516279359647096291537222800927671509914742981210632747942114818045439166148498035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3094200300235980530301935813817936547652855669744600257211932112835307582832440530279093360857610731473869855575879344754962588053742668249268765946494970757120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (34036203302595785833321293951997302024181412367190602829331253241188383411156845833070026969433718046212568411334672792304588468591169350741956425411444678328320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-7366795535815235815107930034916274301889261605665645241989707809732971936596333996022501894295116758356624484820123676256102813977488184 : Int) * 3094200300235980530301935813817936547652855669744600257211932112835307582832440530279093360857610731473869855575879344754962588053742668249268765946494970757120 - (8505363076268310134399370164005789987542429132388171450269369860824975143681060836666424208524091347588548846199643092719627054122140650330340945521 : Int) * 29993581080922611209984826800022368381579141497325631902516279359647096291537222800927671509914742981210632747942114818045439166148498035) * (34036203302595785833321293951997302024181412367190602829331253241188383411156845833070026969433718046212568411334672792304588468591169350741956425411444678328320 : Int) = (-8359713695806403675650787344458232367323462883138969046433812927800163162750961474525094225786284498536315905795693841160494872936175290209918794876287081889499 : Int) * 29993581080922611209984826800022368381579141497325631902516279359647096291537222800927671509914742981210632747942114818045439166148498035 * 3094200300235980530301935813817936547652855669744600257211932112835307582832440530279093360857610731473869855575879344754962588053742668249268765946494970757120 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G037082P00LogY * q11EdgeS004G037082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G037082P00LogY) * q11EdgeS004G037082P00LogP6) / ((1 : Rat) - (q11EdgeS004G037082P00LogY ^ 2))))) = N3.frac (-8359713695806403675650787344458232367323462883138969046433812927800163162750961474525094225786284498536315905795693841160494872936175290209918794876287081889499) (34036203302595785833321293951997302024181412367190602829331253241188383411156845833070026969433718046212568411334672792304588468591169350741956425411444678328320) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G037082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (34036203302595785833321293951997302024181412367190602829331253241188383411156845833070026969433718046212568411334672792304588468591169350741956425411444678328320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (3245945291766718467075471301269273950975552784651813776906133007162893620601353247935297676986095242139107552655665663938959929331890997957416193524498432000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-8359713695806403675650787344458232367323462883138969046433812927800163162750961474525094225786284498536315905795693841160494872936175290209918794876287081889499 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 34036203302595785833321293951997302024181412367190602829331253241188383411156845833070026969433718046212568411334672792304588468591169350741956425411444678328320) * (3245945291766718467075471301269273950975552784651813776906133007162893620601353247935297676986095242139107552655665663938959929331890997957416193524498432000000000000000000000 : Int) = (3702591230059846149840760391667981379076737666367581885246407609249143689756828492654980238611211584817369761397379853375907373089569879497221205652948659270377215209413371413 : Int) * 34036203302595785833321293951997302024181412367190602829331253241188383411156845833070026969433718046212568411334672792304588468591169350741956425411444678328320 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G037082P00LogY * q11EdgeS004G037082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G037082P00LogY) * q11EdgeS004G037082P00LogP6) / ((1 : Rat) - (q11EdgeS004G037082P00LogY ^ 2))))) + ((q11EdgeS004G037082P00LogK : Rat) * L2.lo)) = N3.frac (3702591230059846149840760391667981379076737666367581885246407609249143689756828492654980238611211584817369761397379853375907373089569879497221205652948659270377215209413371413) (3245945291766718467075471301269273950975552784651813776906133007162893620601353247935297676986095242139107552655665663938959929331890997957416193524498432000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (29993581080922611209984826800022368381579141497325631902516279359647096291537222800927671509914742981210632747942114818045439166148498035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3094200300235980530301935813817936547652855669744600257211932112835307582832440530279093360857610731473869855575879344754962588053742668249268765946494970757120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (34036203302595785833321293951997302024181412367190602829331253241188383411156845833070026969433718046212568411334672792304588468591169350741956425411444678328320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-7366795535815235815107930034916274301889261605665645241989707809732971936596333996022501894295116758356624484820123676256102813977488184 : Int) * 3094200300235980530301935813817936547652855669744600257211932112835307582832440530279093360857610731473869855575879344754962588053742668249268765946494970757120 + (8505363076268310134399370164005789987542429132388171450269369860824975143681060836666424208524091347588548846199643092719627054122140650330340945521 : Int) * 29993581080922611209984826800022368381579141497325631902516279359647096291537222800927671509914742981210632747942114818045439166148498035) * (34036203302595785833321293951997302024181412367190602829331253241188383411156845833070026969433718046212568411334672792304588468591169350741956425411444678328320 : Int) = (-8359713695619285687972884521501446223715335503413035605521273155894237025812812021364110887379623165948785896148745766544102724896343495019231700569019581088037 : Int) * 29993581080922611209984826800022368381579141497325631902516279359647096291537222800927671509914742981210632747942114818045439166148498035 * 3094200300235980530301935813817936547652855669744600257211932112835307582832440530279093360857610731473869855575879344754962588053742668249268765946494970757120 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G037082P00LogY * q11EdgeS004G037082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G037082P00LogY) * q11EdgeS004G037082P00LogP6) / ((1 : Rat) - (q11EdgeS004G037082P00LogY ^ 2))))) = N3.frac (-8359713695619285687972884521501446223715335503413035605521273155894237025812812021364110887379623165948785896148745766544102724896343495019231700569019581088037) (34036203302595785833321293951997302024181412367190602829331253241188383411156845833070026969433718046212568411334672792304588468591169350741956425411444678328320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (34036203302595785833321293951997302024181412367190602829331253241188383411156845833070026969433718046212568411334672792304588468591169350741956425411444678328320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (860065872335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (6807240660519157166664258790399460404836282473438120565866250648237676682231369166614005393886743609242513682266934558460917693718233870148391285082288935665664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-8359713695619285687972884521501446223715335503413035605521273155894237025812812021364110887379623165948785896148745766544102724896343495019231700569019581088037 : Int) * 860065872335 + (1 : Int) * 34036203302595785833321293951997302024181412367190602829331253241188383411156845833070026969433718046212568411334672792304588468591169350741956425411444678328320) * (6807240660519157166664258790399460404836282473438120565866250648237676682231369166614005393886743609242513682266934558460917693718233870148391285082288935665664 : Int) = (-1671942739115942347716868906420759292296870135044421329929592278662720172345986869127441400301090465324627312322968775597826441000593571593533207507963823236769 : Int) * 34036203302595785833321293951997302024181412367190602829331253241188383411156845833070026969433718046212568411334672792304588468591169350741956425411444678328320 * 860065872335 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G037082P00LogY * q11EdgeS004G037082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G037082P00LogY) * q11EdgeS004G037082P00LogP6) / ((1 : Rat) - (q11EdgeS004G037082P00LogY ^ 2))))) + ((q11EdgeS004G037082P00LogUp - q11EdgeS004G037082P00LogDown) / q11EdgeS004G037082P00LogDown)) = N3.frac (-1671942739115942347716868906420759292296870135044421329929592278662720172345986869127441400301090465324627312322968775597826441000593571593533207507963823236769) (6807240660519157166664258790399460404836282473438120565866250648237676682231369166614005393886743609242513682266934558460917693718233870148391285082288935665664) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G037082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (6807240660519157166664258790399460404836282473438120565866250648237676682231369166614005393886743609242513682266934558460917693718233870148391285082288935665664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (3245945291766718467075471301269273950975552784651813776906133007162893620601353247935297676986095242139107552655665663938959929331890997957416193524498432000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1671942739115942347716868906420759292296870135044421329929592278662720172345986869127441400301090465324627312322968775597826441000593571593533207507963823236769 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 6807240660519157166664258790399460404836282473438120565866250648237676682231369166614005393886743609242513682266934558460917693718233870148391285082288935665664) * (3245945291766718467075471301269273950975552784651813776906133007162893620601353247935297676986095242139107552655665663938959929331890997957416193524498432000000000000000000000 : Int) = (3702591230081465177658917131757362356469483141738070719707068005750774807260918767024245221893600831145658735980025021610140066261631492372860351911650966438111162281520962027 : Int) * 6807240660519157166664258790399460404836282473438120565866250648237676682231369166614005393886743609242513682266934558460917693718233870148391285082288935665664 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G037082P00LogY * q11EdgeS004G037082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G037082P00LogY) * q11EdgeS004G037082P00LogP6) / ((1 : Rat) - (q11EdgeS004G037082P00LogY ^ 2))))) + ((q11EdgeS004G037082P00LogUp - q11EdgeS004G037082P00LogDown) / q11EdgeS004G037082P00LogDown)) + ((q11EdgeS004G037082P00LogK : Rat) * L2.hi)) = N3.frac (3702591230081465177658917131757362356469483141738070719707068005750774807260918767024245221893600831145658735980025021610140066261631492372860351911650966438111162281520962027) (3245945291766718467075471301269273950975552784651813776906133007162893620601353247935297676986095242139107552655665663938959929331890997957416193524498432000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (3245945291766718467075471301269273950975552784651813776906133007162893620601353247935297676986095242139107552655665663938959929331890997957416193524498432000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1254193076105 : Int) * 3245945291766718467075471301269273950975552784651813776906133007162893620601353247935297676986095242139107552655665663938959929331890997957416193524498432000000000000000000000 ≤ (3702591230059846149840760391667981379076737666367581885246407609249143689756828492654980238611211584817369761397379853375907373089569879497221205652948659270377215209413371413 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2801177824645346904891626354745626928294615578727303208014982623757203616630048600474678175142792248266270054700799883615328248919768741988163181200077032443960720367695167488 rfl
  have hInt115 : (3702591230059846149840760391667981379076737666367581885246407609249143689756828492654980238611211584817369761397379853375907373089569879497221205652948659270377215209413371413 : Int) * 1099511627776 < ((1254193076105 : Int)+1) * 3245945291766718467075471301269273950975552784651813776906133007162893620601353247935297676986095242139107552655665663938959929331890997957416193524498432000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 444767467121371562183844946523647022680937205924510568891150383405690003971304647460619501843302993872837497954865780323631680412122255969253012324421399556039279632304832511 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G037082P00LogY * q11EdgeS004G037082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G037082P00LogY) * q11EdgeS004G037082P00LogP6) / ((1 : Rat) - (q11EdgeS004G037082P00LogY ^ 2))))) + ((q11EdgeS004G037082P00LogK : Rat) * L2.lo))) = N3.frac (1254193076105) 1099511627776 := root129_rdn_cert (1254193076105 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (3245945291766718467075471301269273950975552784651813776906133007162893620601353247935297676986095242139107552655665663938959929331890997957416193524498432000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1254193076114 : Int)-1) * 3245945291766718467075471301269273950975552784651813776906133007162893620601353247935297676986095242139107552655665663938959929331890997957416193524498432000000000000000000000 < (3702591230081465177658917131757362356469483141738070719707068005750774807260918767024245221893600831145658735980025021610140066261631492372860351911650966438111162281520962027 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 603987957787742191868890129898869398755288352186508586211924412470278561620216090489524464108872031431488798498030688073473632922598717621547792405993986990406923372254461951 rfl
  have hInt119 : (3702591230081465177658917131757362356469483141738070719707068005750774807260918767024245221893600831145658735980025021610140066261631492372860351911650966438111162281520962027 : Int) * 1099511627776 ≤ (1254193076114 : Int) * 3245945291766718467075471301269273950975552784651813776906133007162893620601353247935297676986095242139107552655665663938959929331890997957416193524498432000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2641957333978976275206581171370404552220264432465305190694208594692615058981137157445773212877223210707618754157634975865486296409292280335868401118504445009593076627745538048 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G037082P00LogY * q11EdgeS004G037082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G037082P00LogY) * q11EdgeS004G037082P00LogP6) / ((1 : Rat) - (q11EdgeS004G037082P00LogY ^ 2))))) + ((q11EdgeS004G037082P00LogUp - q11EdgeS004G037082P00LogDown) / q11EdgeS004G037082P00LogDown)) + ((q11EdgeS004G037082P00LogK : Rat) * L2.hi))) = N3.frac (1254193076114) 1099511627776 := root129_rup_cert (1254193076114 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G037082P00LogPositive.lo = N3.frac (1254193076105) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G037082P00LogPositive.hi = N3.frac (627096538057) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1254193076105 : Int) * 1099511627776 = (1254193076105 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G037082P00LogY * q11EdgeS004G037082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G037082P00LogY) * q11EdgeS004G037082P00LogP6) / ((1 : Rat) - (q11EdgeS004G037082P00LogY ^ 2))))) + ((q11EdgeS004G037082P00LogK : Rat) * L2.lo))) = q11EdgeS004G037082P00LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1254193076114 : Int) * 549755813888 = (627096538057 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G037082P00LogY * q11EdgeS004G037082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G037082P00LogY) * q11EdgeS004G037082P00LogP6) / ((1 : Rat) - (q11EdgeS004G037082P00LogY ^ 2))))) + ((q11EdgeS004G037082P00LogUp - q11EdgeS004G037082P00LogDown) / q11EdgeS004G037082P00LogDown)) + ((q11EdgeS004G037082P00LogK : Rat) * L2.hi))) = q11EdgeS004G037082P00LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G037082P00LogValue : QI := ⟨((1254193076105 : Rat) / 1099511627776), ((627096538057 : Rat) / 549755813888)⟩
theorem q11EdgeS004G037082P00LogValue_exact : logI q11EdgeS004G037082P00LogArgument = q11EdgeS004G037082P00LogValue := by
  refine q11LogI082_exact q11EdgeS004G037082P00LogArgument q11EdgeS004G037082P00LogK q11EdgeS004G037082P00LogPositive q11EdgeS004G037082P00LogValue q11EdgeS004G037082P00LogK_exact q11EdgeS004G037082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G037082P00LogArgument = N3.frac (151182653403845012977835933382751682296841841) (48318126169862809623498142125536946025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (48318126169862809623498142125536946025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48318126169862809623498142125536946024999999 rfl
  have hInt7 : (0 : Int) * 48318126169862809623498142125536946025000000 < (151182653403845012977835933382751682296841841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 151182653403845012977835933382751682296841840 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G037082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G037082P00LogPositive.lo = N3.frac (1254193076105) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G037082P00LogPositive.hi = N3.frac (627096538057) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G037082P00LogValue.lo = N3.frac (1254193076105) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G037082P00LogValue.hi = N3.frac (627096538057) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1254193076105 : Int) * 1099511627776 = (1254193076105 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G037082P00LogPositive.lo = q11EdgeS004G037082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (627096538057 : Int) * 549755813888 = (627096538057 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G037082P00LogPositive.hi = q11EdgeS004G037082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G037082P00AtanMagnitude : Rat := ((3333720045863513870157 : Rat) / 2384194466950000000000)
def q11EdgeS004G037082P00AtanReduced : Rat := ((2384194466950000000000 : Rat) / 3333720045863513870157)
def q11EdgeS004G037082P00AtanRatio : Rat := ((-464382269790541610471 : Rat) / 20487463584304055480628)
def q11EdgeS004G037082P00AtanDown : Rat := ((-778820337 : Rat) / 34359738368)
def q11EdgeS004G037082P00AtanUp : Rat := ((-24922250783 : Rat) / 1099511627776)
def q11EdgeS004G037082P00AtanIndex : Nat := 3
theorem q11EdgeS004G037082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G037082P00AtanArgument = q11EdgeS004G037082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS004G037082P00AtanArgument = N3.frac (3333720045863513870157) (2384194466950000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2384194466950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2384194466949999999999 rfl
  have hInt5 : (0 : Int) * 2384194466950000000000 ≤ (3333720045863513870157 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3333720045863513870157 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G037082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G037082P00AtanMagnitude = N3.frac (3333720045863513870157) (2384194466950000000000) := rfl
  have hInt8 : (2384194466950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2384194466950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3333720045863513870157 : Int) * 2384194466950000000000 = (3333720045863513870157 : Int) * 2384194466950000000000 := rfl
  have hBridge11 : q11EdgeS004G037082P00AtanArgument = q11EdgeS004G037082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G037082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS004G037082P00AtanMagnitude = q11EdgeS004G037082P00AtanReduced := by
  have hBridge1 : q11EdgeS004G037082P00AtanMagnitude = N3.frac (3333720045863513870157) (2384194466950000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2384194466950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2384194466949999999999 rfl
  have hInt5 : (1 : Int) * 2384194466950000000000 < (3333720045863513870157 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 949525578913513870156 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G037082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2384194466950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3333720045863513870157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3333720045863513870157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 2384194466950000000000 * (3333720045863513870157 : Int) = (2384194466950000000000 : Int) * 1 * (3333720045863513870157 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G037082P00AtanMagnitude) = N3.frac (2384194466950000000000) (3333720045863513870157) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G037082P00AtanReduced = N3.frac (2384194466950000000000) (3333720045863513870157) := rfl
  have hInt14 : (3333720045863513870157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3333720045863513870157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2384194466950000000000 : Int) * 3333720045863513870157 = (2384194466950000000000 : Int) * 3333720045863513870157 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G037082P00AtanMagnitude) = q11EdgeS004G037082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G037082P00AtanIndex_exact : atIdx q11EdgeS004G037082P00AtanReduced = q11EdgeS004G037082P00AtanIndex := by
  have hBridge1 : q11EdgeS004G037082P00AtanReduced = N3.frac (2384194466950000000000) (3333720045863513870157) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (3333720045863513870157 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3333720045863513870156 rfl
  have hInt12 : (1 : Int) * 3333720045863513870157 ≤ (2384194466950000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15739835689736486129843 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G037082P00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (3333720045863513870157 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3333720045863513870156 rfl
  have hInt24 : (3 : Int) * 3333720045863513870157 ≤ (2384194466950000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9072395598009458389529 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G037082P00AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (3333720045863513870157 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3333720045863513870156 rfl
  have hInt36 : (5 : Int) * 3333720045863513870157 ≤ (2384194466950000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2404955506282430649215 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G037082P00AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G037082P00AtanIndex]
theorem q11EdgeS004G037082P00AtanRatio_exact : (q11EdgeS004G037082P00AtanReduced - (q11EdgeS004G037082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS004G037082P00AtanReduced * ((q11EdgeS004G037082P00AtanIndex : Rat) / 4)) = q11EdgeS004G037082P00AtanRatio := by
  have hBridge1 : q11EdgeS004G037082P00AtanReduced = N3.frac (2384194466950000000000) (3333720045863513870157) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G037082P00AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G037082P00AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G037082P00AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G037082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3333720045863513870157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13334880183454055480628 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((2384194466950000000000 : Int) * 4 - (3 : Int) * 3333720045863513870157) * (13334880183454055480628 : Int) = (-464382269790541610471 : Int) * 3333720045863513870157 * 4 := rfl
  have hBridge16 : (q11EdgeS004G037082P00AtanReduced - ((q11EdgeS004G037082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (-464382269790541610471) (13334880183454055480628) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3333720045863513870157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1111240015287837956719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2384194466950000000000 : Int) * (3 : Int) * (1111240015287837956719 : Int) = (596048616737500000000 : Int) * 3333720045863513870157 * 4 := rfl
  have hBridge22 : (q11EdgeS004G037082P00AtanReduced * ((q11EdgeS004G037082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (596048616737500000000) (1111240015287837956719) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1111240015287837956719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1111240015287837956719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1111240015287837956719 + (596048616737500000000 : Int) * 1) * (1111240015287837956719 : Int) = (1707288632025337956719 : Int) * 1 * 1111240015287837956719 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G037082P00AtanReduced * ((q11EdgeS004G037082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1707288632025337956719) (1111240015287837956719) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (13334880183454055480628 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1111240015287837956719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20487463584304055480628 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1707288632025337956719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-464382269790541610471 : Int) * 1111240015287837956719 * (20487463584304055480628 : Int) = (-464382269790541610471 : Int) * 13334880183454055480628 * (1707288632025337956719 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G037082P00AtanReduced - ((q11EdgeS004G037082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G037082P00AtanReduced * ((q11EdgeS004G037082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-464382269790541610471) (20487463584304055480628) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G037082P00AtanRatio = N3.frac (-464382269790541610471) (20487463584304055480628) := rfl
  have hInt35 : (20487463584304055480628 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (20487463584304055480628 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-464382269790541610471 : Int) * 20487463584304055480628 = (-464382269790541610471 : Int) * 20487463584304055480628 := rfl
  have hBridge38 : ((q11EdgeS004G037082P00AtanReduced - ((q11EdgeS004G037082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G037082P00AtanReduced * ((q11EdgeS004G037082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G037082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G037082P00AtanDown_exact : rdn q11EdgeS004G037082P00AtanRatio = q11EdgeS004G037082P00AtanDown := by
  have hBridge1 : q11EdgeS004G037082P00AtanRatio = N3.frac (-464382269790541610471) (20487463584304055480628) := rfl
  have hInt2 : 0 < (20487463584304055480628 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-24922250784 : Int) * 20487463584304055480628 ≤ (-464382269790541610471 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8381200098830933769856 rfl
  have hInt4 : (-464382269790541610471 : Int) * 1099511627776 < ((-24922250784 : Int)+1) * 20487463584304055480628 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12106263485473121710771 rfl
  have hBridge5 : (rdn q11EdgeS004G037082P00AtanRatio) = N3.frac (-24922250784) 1099511627776 := root129_rdn_cert (-24922250784 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G037082P00AtanDown = N3.frac (-778820337) (34359738368) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-24922250784 : Int) * 34359738368 = (-778820337 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G037082P00AtanRatio) = q11EdgeS004G037082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G037082P00AtanUp_exact : rup q11EdgeS004G037082P00AtanRatio = q11EdgeS004G037082P00AtanUp := by
  have hBridge1 : q11EdgeS004G037082P00AtanRatio = N3.frac (-464382269790541610471) (20487463584304055480628) := rfl
  have hInt2 : 0 < (20487463584304055480628 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-24922250783 : Int)-1) * 20487463584304055480628 < (-464382269790541610471 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8381200098830933769855 rfl
  have hInt4 : (-464382269790541610471 : Int) * 1099511627776 ≤ (-24922250783 : Int) * 20487463584304055480628 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12106263485473121710772 rfl
  have hBridge5 : (rup q11EdgeS004G037082P00AtanRatio) = N3.frac (-24922250783) 1099511627776 := root129_rup_cert (-24922250783 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G037082P00AtanUp = N3.frac (-24922250783) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-24922250783 : Int) * 1099511627776 = (-24922250783 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G037082P00AtanRatio) = q11EdgeS004G037082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G037082P00AtanH0 : Rat := ((882845792504054764226095775654536593475124414882332350094963158184451387609047030981445036409304712600986813 : Rat) / (385 * 2 ^ 350))
def q11EdgeS004G037082P00AtanH1 : Rat := ((747697047197069243924037327019127977383283431479139348421106129886880764572851455516649 : Rat) / (1155 * 2 ^ 280))
def q11EdgeS004G037082P00AtanH2 : Rat := ((126657371232406181984853314742027135210939034037657626907714648573 : Rat) / (385 * 2 ^ 210))
def q11EdgeS004G037082P00AtanH3 : Rat := ((15325638257750345492266010770938676919245895 : Rat) / (77 * 2 ^ 140))
def q11EdgeS004G037082P00AtanH4 : Rat := ((12981048777835601195543 : Rat) / (99 * 2 ^ 70))
def q11EdgeS004G037082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G037082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G037082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G037082P00AtanP1 : Rat := ((606561117324793569 : Rat) / (1 * 2 ^ 70))
def q11EdgeS004G037082P00AtanP2 : Rat := ((367916389050301989119604008463757761 : Rat) / (1 * 2 ^ 140))
def q11EdgeS004G037082P00AtanP3 : Rat := ((223163776024454620800948957545409715305229127346639009 : Rat) / (1 * 2 ^ 210))
def q11EdgeS004G037082P00AtanP4 : Rat := ((135362469331813173395334281917211145646194876425571896128483436887733121 : Rat) / (1 * 2 ^ 280))
def q11EdgeS004G037082P00AtanP5 : Rat := ((82105610641747701612921290456382963399948821565378301863276348004289823495809249689098849 : Rat) / (1 * 2 ^ 350))
def q11EdgeS004G037082P00AtanP6 : Rat := ((49802070929492947037773855976712852503057336464995303479315468422495631232950222393935643322588888560502081 : Rat) / (1 * 2 ^ 420))
theorem q11EdgeS004G037082P00AtanH6_exact : hsum (-q11EdgeS004G037082P00AtanDown ^ 2) 6 0 = q11EdgeS004G037082P00AtanH6 := by
  have hBridge1 : q11EdgeS004G037082P00AtanDown = N3.frac (-778820337) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-778820337 : Int) * (-778820337 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (606561117324793569 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS004G037082P00AtanDown * q11EdgeS004G037082P00AtanDown) = N3.frac (606561117324793569) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P00AtanDown ^ 2) = (q11EdgeS004G037082P00AtanDown * q11EdgeS004G037082P00AtanDown) := pow_two q11EdgeS004G037082P00AtanDown
  have hBridge8 : (q11EdgeS004G037082P00AtanDown ^ 2) = N3.frac (606561117324793569) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G037082P00AtanDown ^ 2)) = N3.frac (-606561117324793569) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (606561117324793569) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G037082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G037082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G037082P00AtanH5_exact : hsum (-q11EdgeS004G037082P00AtanDown ^ 2) 5 1 = q11EdgeS004G037082P00AtanH5 := by
  have hBridge1 : q11EdgeS004G037082P00AtanDown = N3.frac (-778820337) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-778820337 : Int) * (-778820337 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (606561117324793569 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS004G037082P00AtanDown * q11EdgeS004G037082P00AtanDown) = N3.frac (606561117324793569) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P00AtanDown ^ 2) = (q11EdgeS004G037082P00AtanDown * q11EdgeS004G037082P00AtanDown) := pow_two q11EdgeS004G037082P00AtanDown
  have hBridge8 : (q11EdgeS004G037082P00AtanDown ^ 2) = N3.frac (606561117324793569) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G037082P00AtanDown ^ 2)) = N3.frac (-606561117324793569) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (606561117324793569) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G037082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G037082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-606561117324793569 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G037082P00AtanDown ^ 2)) * q11EdgeS004G037082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G037082P00AtanDown ^ 2)) * q11EdgeS004G037082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G037082P00AtanDown ^ 2)) * q11EdgeS004G037082P00AtanH6)) = q11EdgeS004G037082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G037082P00AtanDown ^ 2) 5 0 q11EdgeS004G037082P00AtanH6 q11EdgeS004G037082P00AtanH5 q11EdgeS004G037082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_daf3d186a1daeff2 : q11EdgeS004G037082P00AtanH4 = N3.frac (12981048777835601195543) (((99 * 2 ^ 70 : Nat) : Int)) := by simp only [q11EdgeS004G037082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082P00AtanH4_exact : hsum (-q11EdgeS004G037082P00AtanDown ^ 2) 4 2 = q11EdgeS004G037082P00AtanH4 := by
  have hBridge1 : q11EdgeS004G037082P00AtanDown = N3.frac (-778820337) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-778820337 : Int) * (-778820337 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (606561117324793569 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS004G037082P00AtanDown * q11EdgeS004G037082P00AtanDown) = N3.frac (606561117324793569) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P00AtanDown ^ 2) = (q11EdgeS004G037082P00AtanDown * q11EdgeS004G037082P00AtanDown) := pow_two q11EdgeS004G037082P00AtanDown
  have hBridge8 : (q11EdgeS004G037082P00AtanDown ^ 2) = N3.frac (606561117324793569) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G037082P00AtanDown ^ 2)) = N3.frac (-606561117324793569) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (606561117324793569) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G037082P00AtanH4 = N3.frac (12981048777835601195543) (((99 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_daf3d186a1daeff2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G037082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-606561117324793569 : Int) * (1 : Int) * (((11 * 2 ^ 70 : Nat) : Int) : Int) = (-606561117324793569 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G037082P00AtanDown ^ 2)) * q11EdgeS004G037082P00AtanH5) = N3.frac (-606561117324793569) (((11 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 70 : Nat) : Int) + (-606561117324793569 : Int) * 9) * (((99 * 2 ^ 70 : Nat) : Int) : Int) = (12981048777835601195543 : Int) * 9 * ((11 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G037082P00AtanDown ^ 2)) * q11EdgeS004G037082P00AtanH5)) = N3.frac (12981048777835601195543) (((99 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (12981048777835601195543 : Int) * ((99 * 2 ^ 70 : Nat) : Int) = (12981048777835601195543 : Int) * ((99 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G037082P00AtanDown ^ 2)) * q11EdgeS004G037082P00AtanH5)) = q11EdgeS004G037082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G037082P00AtanDown ^ 2) 4 1 q11EdgeS004G037082P00AtanH5 q11EdgeS004G037082P00AtanH4 q11EdgeS004G037082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d1f03f435a0022f8 : q11EdgeS004G037082P00AtanH3 = N3.frac (15325638257750345492266010770938676919245895) (((77 * 2 ^ 140 : Nat) : Int)) := by simp only [q11EdgeS004G037082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082P00AtanH3_exact : hsum (-q11EdgeS004G037082P00AtanDown ^ 2) 3 3 = q11EdgeS004G037082P00AtanH3 := by
  have hBridge1 : q11EdgeS004G037082P00AtanDown = N3.frac (-778820337) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-778820337 : Int) * (-778820337 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (606561117324793569 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS004G037082P00AtanDown * q11EdgeS004G037082P00AtanDown) = N3.frac (606561117324793569) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P00AtanDown ^ 2) = (q11EdgeS004G037082P00AtanDown * q11EdgeS004G037082P00AtanDown) := pow_two q11EdgeS004G037082P00AtanDown
  have hBridge8 : (q11EdgeS004G037082P00AtanDown ^ 2) = N3.frac (606561117324793569) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G037082P00AtanDown ^ 2)) = N3.frac (-606561117324793569) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (606561117324793569) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G037082P00AtanH3 = N3.frac (15325638257750345492266010770938676919245895) (((77 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_d1f03f435a0022f8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G037082P00AtanH4 = N3.frac (12981048777835601195543) (((99 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_daf3d186a1daeff2
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-606561117324793569 : Int) * (12981048777835601195543 : Int) * (((11 * 2 ^ 140 : Nat) : Int) : Int) = (-874866605636845362827934501010230873663 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((99 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G037082P00AtanDown ^ 2)) * q11EdgeS004G037082P00AtanH4) = N3.frac (-874866605636845362827934501010230873663) (((11 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 140 : Nat) : Int) + (-874866605636845362827934501010230873663 : Int) * 7) * (((77 * 2 ^ 140 : Nat) : Int) : Int) = (15325638257750345492266010770938676919245895 : Int) * 7 * ((11 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G037082P00AtanDown ^ 2)) * q11EdgeS004G037082P00AtanH4)) = N3.frac (15325638257750345492266010770938676919245895) (((77 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15325638257750345492266010770938676919245895 : Int) * ((77 * 2 ^ 140 : Nat) : Int) = (15325638257750345492266010770938676919245895 : Int) * ((77 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G037082P00AtanDown ^ 2)) * q11EdgeS004G037082P00AtanH4)) = q11EdgeS004G037082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G037082P00AtanDown ^ 2) 3 2 q11EdgeS004G037082P00AtanH4 q11EdgeS004G037082P00AtanH3 q11EdgeS004G037082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_926d8d5a816317e6 : q11EdgeS004G037082P00AtanH2 = N3.frac (126657371232406181984853314742027135210939034037657626907714648573) (((385 * 2 ^ 210 : Nat) : Int)) := by simp only [q11EdgeS004G037082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082P00AtanH2_exact : hsum (-q11EdgeS004G037082P00AtanDown ^ 2) 2 4 = q11EdgeS004G037082P00AtanH2 := by
  have hBridge1 : q11EdgeS004G037082P00AtanDown = N3.frac (-778820337) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-778820337 : Int) * (-778820337 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (606561117324793569 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS004G037082P00AtanDown * q11EdgeS004G037082P00AtanDown) = N3.frac (606561117324793569) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P00AtanDown ^ 2) = (q11EdgeS004G037082P00AtanDown * q11EdgeS004G037082P00AtanDown) := pow_two q11EdgeS004G037082P00AtanDown
  have hBridge8 : (q11EdgeS004G037082P00AtanDown ^ 2) = N3.frac (606561117324793569) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G037082P00AtanDown ^ 2)) = N3.frac (-606561117324793569) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (606561117324793569) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G037082P00AtanH2 = N3.frac (126657371232406181984853314742027135210939034037657626907714648573) (((385 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_926d8d5a816317e6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G037082P00AtanH3 = N3.frac (15325638257750345492266010770938676919245895) (((77 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_d1f03f435a0022f8
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-606561117324793569 : Int) * (15325638257750345492266010770938676919245895 : Int) * (((77 * 2 ^ 210 : Nat) : Int) : Int) = (-9295936265336652215862462977770734546325523225604514025649255 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((77 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G037082P00AtanDown ^ 2)) * q11EdgeS004G037082P00AtanH3) = N3.frac (-9295936265336652215862462977770734546325523225604514025649255) (((77 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 210 : Nat) : Int) + (-9295936265336652215862462977770734546325523225604514025649255 : Int) * 5) * (((385 * 2 ^ 210 : Nat) : Int) : Int) = (126657371232406181984853314742027135210939034037657626907714648573 : Int) * 5 * ((77 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G037082P00AtanDown ^ 2)) * q11EdgeS004G037082P00AtanH3)) = N3.frac (126657371232406181984853314742027135210939034037657626907714648573) (((385 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (126657371232406181984853314742027135210939034037657626907714648573 : Int) * ((385 * 2 ^ 210 : Nat) : Int) = (126657371232406181984853314742027135210939034037657626907714648573 : Int) * ((385 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G037082P00AtanDown ^ 2)) * q11EdgeS004G037082P00AtanH3)) = q11EdgeS004G037082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G037082P00AtanDown ^ 2) 2 3 q11EdgeS004G037082P00AtanH3 q11EdgeS004G037082P00AtanH2 q11EdgeS004G037082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_0abb57dd568dced3 : q11EdgeS004G037082P00AtanH1 = N3.frac (747697047197069243924037327019127977383283431479139348421106129886880764572851455516649) (((1155 * 2 ^ 280 : Nat) : Int)) := by simp only [q11EdgeS004G037082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082P00AtanH1_exact : hsum (-q11EdgeS004G037082P00AtanDown ^ 2) 1 5 = q11EdgeS004G037082P00AtanH1 := by
  have hBridge1 : q11EdgeS004G037082P00AtanDown = N3.frac (-778820337) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-778820337 : Int) * (-778820337 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (606561117324793569 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS004G037082P00AtanDown * q11EdgeS004G037082P00AtanDown) = N3.frac (606561117324793569) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P00AtanDown ^ 2) = (q11EdgeS004G037082P00AtanDown * q11EdgeS004G037082P00AtanDown) := pow_two q11EdgeS004G037082P00AtanDown
  have hBridge8 : (q11EdgeS004G037082P00AtanDown ^ 2) = N3.frac (606561117324793569) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G037082P00AtanDown ^ 2)) = N3.frac (-606561117324793569) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (606561117324793569) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G037082P00AtanH1 = N3.frac (747697047197069243924037327019127977383283431479139348421106129886880764572851455516649) (((1155 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_0abb57dd568dced3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G037082P00AtanH2 = N3.frac (126657371232406181984853314742027135210939034037657626907714648573) (((385 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_926d8d5a816317e6
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-606561117324793569 : Int) * (126657371232406181984853314742027135210939034037657626907714648573 : Int) * (((385 * 2 ^ 280 : Nat) : Int) : Int) = (-76825436612149459985169035975600558014400518644789086947215954199128410384605427037 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((385 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G037082P00AtanDown ^ 2)) * q11EdgeS004G037082P00AtanH2) = N3.frac (-76825436612149459985169035975600558014400518644789086947215954199128410384605427037) (((385 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 280 : Nat) : Int) + (-76825436612149459985169035975600558014400518644789086947215954199128410384605427037 : Int) * 3) * (((1155 * 2 ^ 280 : Nat) : Int) : Int) = (747697047197069243924037327019127977383283431479139348421106129886880764572851455516649 : Int) * 3 * ((385 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G037082P00AtanDown ^ 2)) * q11EdgeS004G037082P00AtanH2)) = N3.frac (747697047197069243924037327019127977383283431479139348421106129886880764572851455516649) (((1155 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (747697047197069243924037327019127977383283431479139348421106129886880764572851455516649 : Int) * ((1155 * 2 ^ 280 : Nat) : Int) = (747697047197069243924037327019127977383283431479139348421106129886880764572851455516649 : Int) * ((1155 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G037082P00AtanDown ^ 2)) * q11EdgeS004G037082P00AtanH2)) = q11EdgeS004G037082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G037082P00AtanDown ^ 2) 1 4 q11EdgeS004G037082P00AtanH2 q11EdgeS004G037082P00AtanH1 q11EdgeS004G037082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_026f8959a92fea3a : q11EdgeS004G037082P00AtanH0 = N3.frac (882845792504054764226095775654536593475124414882332350094963158184451387609047030981445036409304712600986813) (((385 * 2 ^ 350 : Nat) : Int)) := by simp only [q11EdgeS004G037082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082P00AtanH0_exact : hsum (-q11EdgeS004G037082P00AtanDown ^ 2) 0 6 = q11EdgeS004G037082P00AtanH0 := by
  have hBridge1 : q11EdgeS004G037082P00AtanDown = N3.frac (-778820337) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-778820337 : Int) * (-778820337 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (606561117324793569 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS004G037082P00AtanDown * q11EdgeS004G037082P00AtanDown) = N3.frac (606561117324793569) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P00AtanDown ^ 2) = (q11EdgeS004G037082P00AtanDown * q11EdgeS004G037082P00AtanDown) := pow_two q11EdgeS004G037082P00AtanDown
  have hBridge8 : (q11EdgeS004G037082P00AtanDown ^ 2) = N3.frac (606561117324793569) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G037082P00AtanDown ^ 2)) = N3.frac (-606561117324793569) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (606561117324793569) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G037082P00AtanH0 = N3.frac (882845792504054764226095775654536593475124414882332350094963158184451387609047030981445036409304712600986813) (((385 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_026f8959a92fea3a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G037082P00AtanH1 = N3.frac (747697047197069243924037327019127977383283431479139348421106129886880764572851455516649) (((1155 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_0abb57dd568dced3
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-606561117324793569 : Int) * (747697047197069243924037327019127977383283431479139348421106129886880764572851455516649 : Int) * (((385 * 2 ^ 350 : Nat) : Int) : Int) = (-151174652122767744070269036766878731553105947455882544008544979513919685019620125512106538093676722543427 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((1155 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G037082P00AtanDown ^ 2)) * q11EdgeS004G037082P00AtanH1) = N3.frac (-151174652122767744070269036766878731553105947455882544008544979513919685019620125512106538093676722543427) (((385 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 350 : Nat) : Int) + (-151174652122767744070269036766878731553105947455882544008544979513919685019620125512106538093676722543427 : Int) * 1) * (((385 * 2 ^ 350 : Nat) : Int) : Int) = (882845792504054764226095775654536593475124414882332350094963158184451387609047030981445036409304712600986813 : Int) * 1 * ((385 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G037082P00AtanDown ^ 2)) * q11EdgeS004G037082P00AtanH1)) = N3.frac (882845792504054764226095775654536593475124414882332350094963158184451387609047030981445036409304712600986813) (((385 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (882845792504054764226095775654536593475124414882332350094963158184451387609047030981445036409304712600986813 : Int) * ((385 * 2 ^ 350 : Nat) : Int) = (882845792504054764226095775654536593475124414882332350094963158184451387609047030981445036409304712600986813 : Int) * ((385 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G037082P00AtanDown ^ 2)) * q11EdgeS004G037082P00AtanH1)) = q11EdgeS004G037082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G037082P00AtanDown ^ 2) 0 5 q11EdgeS004G037082P00AtanH1 q11EdgeS004G037082P00AtanH0 q11EdgeS004G037082P00AtanH1_exact hBridge33
theorem q11EdgeS004G037082P00AtanP0_exact : (q11EdgeS004G037082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G037082P00AtanP0 := by
  have hBridge1 : q11EdgeS004G037082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G037082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e8fa3bc098fb5f1a : q11EdgeS004G037082P00AtanP1 = N3.frac (606561117324793569) (((1 * 2 ^ 70 : Nat) : Int)) := by simp only [q11EdgeS004G037082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082P00AtanP1_exact : (q11EdgeS004G037082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G037082P00AtanP1 := by
  have hBridge1 : q11EdgeS004G037082P00AtanP1 = N3.frac (606561117324793569) (((1 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_e8fa3bc098fb5f1a
  have hBridge2 : q11EdgeS004G037082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G037082P00AtanDown = N3.frac (-778820337) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-778820337 : Int) * (-778820337 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (606561117324793569 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS004G037082P00AtanDown * q11EdgeS004G037082P00AtanDown) = N3.frac (606561117324793569) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082P00AtanDown ^ 2) = (q11EdgeS004G037082P00AtanDown * q11EdgeS004G037082P00AtanDown) := pow_two q11EdgeS004G037082P00AtanDown
  have hBridge10 : (q11EdgeS004G037082P00AtanDown ^ 2) = N3.frac (606561117324793569) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (606561117324793569 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (606561117324793569 : Int) * 1 * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G037082P00AtanP0 * (q11EdgeS004G037082P00AtanDown ^ 2)) = N3.frac (606561117324793569) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (606561117324793569 : Int) * ((1 * 2 ^ 70 : Nat) : Int) = (606561117324793569 : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G037082P00AtanP0 * (q11EdgeS004G037082P00AtanDown ^ 2)) = q11EdgeS004G037082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082P00AtanDown ^ 2) 0 q11EdgeS004G037082P00AtanP0 q11EdgeS004G037082P00AtanP1 q11EdgeS004G037082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_2baff3e24304a65d : q11EdgeS004G037082P00AtanP2 = N3.frac (367916389050301989119604008463757761) (((1 * 2 ^ 140 : Nat) : Int)) := by simp only [q11EdgeS004G037082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082P00AtanP2_exact : (q11EdgeS004G037082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G037082P00AtanP2 := by
  have hBridge1 : q11EdgeS004G037082P00AtanP2 = N3.frac (367916389050301989119604008463757761) (((1 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_2baff3e24304a65d
  have hBridge2 : q11EdgeS004G037082P00AtanP1 = N3.frac (606561117324793569) (((1 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_e8fa3bc098fb5f1a
  have hBridge3 : q11EdgeS004G037082P00AtanDown = N3.frac (-778820337) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-778820337 : Int) * (-778820337 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (606561117324793569 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS004G037082P00AtanDown * q11EdgeS004G037082P00AtanDown) = N3.frac (606561117324793569) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082P00AtanDown ^ 2) = (q11EdgeS004G037082P00AtanDown * q11EdgeS004G037082P00AtanDown) := pow_two q11EdgeS004G037082P00AtanDown
  have hBridge10 : (q11EdgeS004G037082P00AtanDown ^ 2) = N3.frac (606561117324793569) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (606561117324793569 : Int) * (606561117324793569 : Int) * (((1 * 2 ^ 140 : Nat) : Int) : Int) = (367916389050301989119604008463757761 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G037082P00AtanP1 * (q11EdgeS004G037082P00AtanDown ^ 2)) = N3.frac (367916389050301989119604008463757761) (((1 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (367916389050301989119604008463757761 : Int) * ((1 * 2 ^ 140 : Nat) : Int) = (367916389050301989119604008463757761 : Int) * ((1 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G037082P00AtanP1 * (q11EdgeS004G037082P00AtanDown ^ 2)) = q11EdgeS004G037082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082P00AtanDown ^ 2) 1 q11EdgeS004G037082P00AtanP1 q11EdgeS004G037082P00AtanP2 q11EdgeS004G037082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_2146550c82b26052 : q11EdgeS004G037082P00AtanP3 = N3.frac (223163776024454620800948957545409715305229127346639009) (((1 * 2 ^ 210 : Nat) : Int)) := by simp only [q11EdgeS004G037082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082P00AtanP3_exact : (q11EdgeS004G037082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G037082P00AtanP3 := by
  have hBridge1 : q11EdgeS004G037082P00AtanP3 = N3.frac (223163776024454620800948957545409715305229127346639009) (((1 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_2146550c82b26052
  have hBridge2 : q11EdgeS004G037082P00AtanP2 = N3.frac (367916389050301989119604008463757761) (((1 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_2baff3e24304a65d
  have hBridge3 : q11EdgeS004G037082P00AtanDown = N3.frac (-778820337) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-778820337 : Int) * (-778820337 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (606561117324793569 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS004G037082P00AtanDown * q11EdgeS004G037082P00AtanDown) = N3.frac (606561117324793569) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082P00AtanDown ^ 2) = (q11EdgeS004G037082P00AtanDown * q11EdgeS004G037082P00AtanDown) := pow_two q11EdgeS004G037082P00AtanDown
  have hBridge10 : (q11EdgeS004G037082P00AtanDown ^ 2) = N3.frac (606561117324793569) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (367916389050301989119604008463757761 : Int) * (606561117324793569 : Int) * (((1 * 2 ^ 210 : Nat) : Int) : Int) = (223163776024454620800948957545409715305229127346639009 : Int) * ((1 * 2 ^ 140 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G037082P00AtanP2 * (q11EdgeS004G037082P00AtanDown ^ 2)) = N3.frac (223163776024454620800948957545409715305229127346639009) (((1 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (223163776024454620800948957545409715305229127346639009 : Int) * ((1 * 2 ^ 210 : Nat) : Int) = (223163776024454620800948957545409715305229127346639009 : Int) * ((1 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G037082P00AtanP2 * (q11EdgeS004G037082P00AtanDown ^ 2)) = q11EdgeS004G037082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082P00AtanDown ^ 2) 2 q11EdgeS004G037082P00AtanP2 q11EdgeS004G037082P00AtanP3 q11EdgeS004G037082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c04f617027eb06c5 : q11EdgeS004G037082P00AtanP4 = N3.frac (135362469331813173395334281917211145646194876425571896128483436887733121) (((1 * 2 ^ 280 : Nat) : Int)) := by simp only [q11EdgeS004G037082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082P00AtanP4_exact : (q11EdgeS004G037082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G037082P00AtanP4 := by
  have hBridge1 : q11EdgeS004G037082P00AtanP4 = N3.frac (135362469331813173395334281917211145646194876425571896128483436887733121) (((1 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_c04f617027eb06c5
  have hBridge2 : q11EdgeS004G037082P00AtanP3 = N3.frac (223163776024454620800948957545409715305229127346639009) (((1 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_2146550c82b26052
  have hBridge3 : q11EdgeS004G037082P00AtanDown = N3.frac (-778820337) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-778820337 : Int) * (-778820337 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (606561117324793569 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS004G037082P00AtanDown * q11EdgeS004G037082P00AtanDown) = N3.frac (606561117324793569) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082P00AtanDown ^ 2) = (q11EdgeS004G037082P00AtanDown * q11EdgeS004G037082P00AtanDown) := pow_two q11EdgeS004G037082P00AtanDown
  have hBridge10 : (q11EdgeS004G037082P00AtanDown ^ 2) = N3.frac (606561117324793569) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (223163776024454620800948957545409715305229127346639009 : Int) * (606561117324793569 : Int) * (((1 * 2 ^ 280 : Nat) : Int) : Int) = (135362469331813173395334281917211145646194876425571896128483436887733121 : Int) * ((1 * 2 ^ 210 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G037082P00AtanP3 * (q11EdgeS004G037082P00AtanDown ^ 2)) = N3.frac (135362469331813173395334281917211145646194876425571896128483436887733121) (((1 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (135362469331813173395334281917211145646194876425571896128483436887733121 : Int) * ((1 * 2 ^ 280 : Nat) : Int) = (135362469331813173395334281917211145646194876425571896128483436887733121 : Int) * ((1 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G037082P00AtanP3 * (q11EdgeS004G037082P00AtanDown ^ 2)) = q11EdgeS004G037082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082P00AtanDown ^ 2) 3 q11EdgeS004G037082P00AtanP3 q11EdgeS004G037082P00AtanP4 q11EdgeS004G037082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_0cf2b94d63e40b2f : q11EdgeS004G037082P00AtanP5 = N3.frac (82105610641747701612921290456382963399948821565378301863276348004289823495809249689098849) (((1 * 2 ^ 350 : Nat) : Int)) := by simp only [q11EdgeS004G037082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082P00AtanP5_exact : (q11EdgeS004G037082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G037082P00AtanP5 := by
  have hBridge1 : q11EdgeS004G037082P00AtanP5 = N3.frac (82105610641747701612921290456382963399948821565378301863276348004289823495809249689098849) (((1 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_0cf2b94d63e40b2f
  have hBridge2 : q11EdgeS004G037082P00AtanP4 = N3.frac (135362469331813173395334281917211145646194876425571896128483436887733121) (((1 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_c04f617027eb06c5
  have hBridge3 : q11EdgeS004G037082P00AtanDown = N3.frac (-778820337) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-778820337 : Int) * (-778820337 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (606561117324793569 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS004G037082P00AtanDown * q11EdgeS004G037082P00AtanDown) = N3.frac (606561117324793569) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082P00AtanDown ^ 2) = (q11EdgeS004G037082P00AtanDown * q11EdgeS004G037082P00AtanDown) := pow_two q11EdgeS004G037082P00AtanDown
  have hBridge10 : (q11EdgeS004G037082P00AtanDown ^ 2) = N3.frac (606561117324793569) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (135362469331813173395334281917211145646194876425571896128483436887733121 : Int) * (606561117324793569 : Int) * (((1 * 2 ^ 350 : Nat) : Int) : Int) = (82105610641747701612921290456382963399948821565378301863276348004289823495809249689098849 : Int) * ((1 * 2 ^ 280 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G037082P00AtanP4 * (q11EdgeS004G037082P00AtanDown ^ 2)) = N3.frac (82105610641747701612921290456382963399948821565378301863276348004289823495809249689098849) (((1 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (82105610641747701612921290456382963399948821565378301863276348004289823495809249689098849 : Int) * ((1 * 2 ^ 350 : Nat) : Int) = (82105610641747701612921290456382963399948821565378301863276348004289823495809249689098849 : Int) * ((1 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G037082P00AtanP4 * (q11EdgeS004G037082P00AtanDown ^ 2)) = q11EdgeS004G037082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082P00AtanDown ^ 2) 4 q11EdgeS004G037082P00AtanP4 q11EdgeS004G037082P00AtanP5 q11EdgeS004G037082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0578efb5490d342c : q11EdgeS004G037082P00AtanP6 = N3.frac (49802070929492947037773855976712852503057336464995303479315468422495631232950222393935643322588888560502081) (((1 * 2 ^ 420 : Nat) : Int)) := by simp only [q11EdgeS004G037082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082P00AtanP6_exact : (q11EdgeS004G037082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G037082P00AtanP6 := by
  have hBridge1 : q11EdgeS004G037082P00AtanP6 = N3.frac (49802070929492947037773855976712852503057336464995303479315468422495631232950222393935643322588888560502081) (((1 * 2 ^ 420 : Nat) : Int)) := root158SharedFracBridge_0578efb5490d342c
  have hBridge2 : q11EdgeS004G037082P00AtanP5 = N3.frac (82105610641747701612921290456382963399948821565378301863276348004289823495809249689098849) (((1 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_0cf2b94d63e40b2f
  have hBridge3 : q11EdgeS004G037082P00AtanDown = N3.frac (-778820337) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-778820337 : Int) * (-778820337 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (606561117324793569 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS004G037082P00AtanDown * q11EdgeS004G037082P00AtanDown) = N3.frac (606561117324793569) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082P00AtanDown ^ 2) = (q11EdgeS004G037082P00AtanDown * q11EdgeS004G037082P00AtanDown) := pow_two q11EdgeS004G037082P00AtanDown
  have hBridge10 : (q11EdgeS004G037082P00AtanDown ^ 2) = N3.frac (606561117324793569) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (82105610641747701612921290456382963399948821565378301863276348004289823495809249689098849 : Int) * (606561117324793569 : Int) * (((1 * 2 ^ 420 : Nat) : Int) : Int) = (49802070929492947037773855976712852503057336464995303479315468422495631232950222393935643322588888560502081 : Int) * ((1 * 2 ^ 350 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G037082P00AtanP5 * (q11EdgeS004G037082P00AtanDown ^ 2)) = N3.frac (49802070929492947037773855976712852503057336464995303479315468422495631232950222393935643322588888560502081) (((1 * 2 ^ 420 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (49802070929492947037773855976712852503057336464995303479315468422495631232950222393935643322588888560502081 : Int) * ((1 * 2 ^ 420 : Nat) : Int) = (49802070929492947037773855976712852503057336464995303479315468422495631232950222393935643322588888560502081 : Int) * ((1 * 2 ^ 420 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G037082P00AtanP5 * (q11EdgeS004G037082P00AtanDown ^ 2)) = q11EdgeS004G037082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082P00AtanDown ^ 2) 5 q11EdgeS004G037082P00AtanP5 q11EdgeS004G037082P00AtanP6 q11EdgeS004G037082P00AtanP5_exact hBridge19
def q11EdgeS004G037082P00AtanSeries : QI := ⟨((-10552738684198968997075803676019579829335126275608860620029873050797288376226291950684927064879463862227044847897162586278606533273962845617 : Rat) / (5005 * 2 ^ 455)), ((-10552738683775470101200152927025278494203678553247180258622865876071458648183129760439783466748651652814961821356017684223013398787435883087 : Rat) / (5005 * 2 ^ 455))⟩
def q11EdgeS004G037082P00AtanShifted : QI := ⟨((27569616231021520728460072045005756010868728025180965551329668510871921339566197613986276655710143531530745255716034898286841409085384339341653881691398943 : Rat) / (477313995361328125 * 2 ^ 455)), ((27569616231061908730506780410381946094705566416165219585972395788249674899649767719677063813881585511416969436058748291755358716016724111257217427603889377 : Rat) / (477313995361328125 * 2 ^ 455))⟩
def q11EdgeS004G037082P00AtanPositive : QI := ⟨((42184858493921228120657106649750563180273206188987237365235571949626651997348844703650133493925205299746299205714355807378613921520920077827124770938118943 : Rat) / (477313995361328125 * 2 ^ 455)), ((42184858493961616122925850404231948118065083987837669542849489108000500948772066814156539526425721779525564536497888698261170316626049047774752567409155297 : Rat) / (477313995361328125 * 2 ^ 455))⟩
def q11EdgeS004G037082P00AtanValue : QI := ⟨((522244929255 : Rat) / 549755813888), ((65280616157 : Rat) / 68719476736)⟩
private theorem root158SharedFracBridge_f1fa2ec658283c5b : q11EdgeS004G037082P00AtanSeries.lo = N3.frac (-10552738684198968997075803676019579829335126275608860620029873050797288376226291950684927064879463862227044847897162586278606533273962845617) (((5005 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS004G037082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_24af2920d01e78a8 : q11EdgeS004G037082P00AtanSeries.hi = N3.frac (-10552738683775470101200152927025278494203678553247180258622865876071458648183129760439783466748651652814961821356017684223013398787435883087) (((5005 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS004G037082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082P00AtanSeries_exact : atser q11EdgeS004G037082P00AtanRatio = q11EdgeS004G037082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G037082P00AtanRatio q11EdgeS004G037082P00AtanDown q11EdgeS004G037082P00AtanUp q11EdgeS004G037082P00AtanH0 q11EdgeS004G037082P00AtanP6 q11EdgeS004G037082P00AtanSeries
    q11EdgeS004G037082P00AtanDown_exact q11EdgeS004G037082P00AtanUp_exact q11EdgeS004G037082P00AtanH0_exact q11EdgeS004G037082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G037082P00AtanDown = N3.frac (-778820337) (34359738368) := rfl
  have hBridge5 : q11EdgeS004G037082P00AtanUp = N3.frac (-24922250783) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G037082P00AtanH0 = N3.frac (882845792504054764226095775654536593475124414882332350094963158184451387609047030981445036409304712600986813) (((385 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_026f8959a92fea3a
  have hBridge7 : q11EdgeS004G037082P00AtanP6 = N3.frac (49802070929492947037773855976712852503057336464995303479315468422495631232950222393935643322588888560502081) (((1 * 2 ^ 420 : Nat) : Int)) := root158SharedFracBridge_0578efb5490d342c
  have hInt8 : 0 < (34359738368 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34359738367 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-778820337 : Int) * 1 < (0 : Int) * 34359738368 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 778820336 rfl
  have hBridge11 : q11EdgeS004G037082P00AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-778820337 : Int) * (882845792504054764226095775654536593475124414882332350094963158184451387609047030981445036409304712600986813 : Int) * (((385 * 2 ^ 385 : Nat) : Int) : Int) = (-687578257637040005341023456189542585309128397915585896246961188859798737857795632917818464003271966203588696233215981 : Int) * 34359738368 * ((385 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G037082P00AtanDown * q11EdgeS004G037082P00AtanH0) = N3.frac (-687578257637040005341023456189542585309128397915585896246961188859798737857795632917818464003271966203588696233215981) (((385 * 2 ^ 385 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G037082P00AtanDown) = N3.frac (778820337) (34359738368) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-778820337) (34359738368))
  have hInt18 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (778820337 : Int) * (49802070929492947037773855976712852503057336464995303479315468422495631232950222393935643322588888560502081 : Int) * (((1 * 2 ^ 455 : Nat) : Int) : Int) = (38786865664605600251082186241572967938662408315990030959177745646120905897874017709069904488810477901145675613621297 : Int) * 34359738368 * ((1 * 2 ^ 420 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G037082P00AtanDown) * q11EdgeS004G037082P00AtanP6) = N3.frac (38786865664605600251082186241572967938662408315990030959177745646120905897874017709069904488810477901145675613621297) (((1 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (38786865664605600251082186241572967938662408315990030959177745646120905897874017709069904488810477901145675613621297 : Int) * 1 * (((13 * 2 ^ 455 : Nat) : Int) : Int) = (38786865664605600251082186241572967938662408315990030959177745646120905897874017709069904488810477901145675613621297 : Int) * ((1 * 2 ^ 455 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G037082P00AtanDown) * q11EdgeS004G037082P00AtanP6) / (13 : Rat)) = N3.frac (38786865664605600251082186241572967938662408315990030959177745646120905897874017709069904488810477901145675613621297) (((13 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-687578257637040005341023456189542585309128397915585896246961188859798737857795632917818464003271966203588696233215981 : Int) * ((13 * 2 ^ 455 : Nat) : Int) - (38786865664605600251082186241572967938662408315990030959177745646120905897874017709069904488810477901145675613621297 : Int) * ((385 * 2 ^ 385 : Nat) : Int)) * (((5005 * 2 ^ 455 : Nat) : Int) : Int) = (-10552738684198968997075803676019579829335126275608860620029873050797288376226291950684927064879463862227044847897162586278606533273962845617 : Int) * ((385 * 2 ^ 385 : Nat) : Int) * ((13 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G037082P00AtanDown * q11EdgeS004G037082P00AtanH0) - (((-q11EdgeS004G037082P00AtanDown) * q11EdgeS004G037082P00AtanP6) / (13 : Rat))) = N3.frac (-10552738684198968997075803676019579829335126275608860620029873050797288376226291950684927064879463862227044847897162586278606533273962845617) (((5005 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-687578257637040005341023456189542585309128397915585896246961188859798737857795632917818464003271966203588696233215981 : Int) * ((13 * 2 ^ 455 : Nat) : Int) + (38786865664605600251082186241572967938662408315990030959177745646120905897874017709069904488810477901145675613621297 : Int) * ((385 * 2 ^ 385 : Nat) : Int)) * (((5005 * 2 ^ 455 : Nat) : Int) : Int) = (-10552738684198968997045937789457833517141792992202849434717102996393976052387725086537413967338100868591061021440778518294724363051474446927 : Int) * ((385 * 2 ^ 385 : Nat) : Int) * ((13 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G037082P00AtanDown * q11EdgeS004G037082P00AtanH0) + (((-q11EdgeS004G037082P00AtanDown) * q11EdgeS004G037082P00AtanP6) / (13 : Rat))) = N3.frac (-10552738684198968997045937789457833517141792992202849434717102996393976052387725086537413967338100868591061021440778518294724363051474446927) (((5005 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-24922250783 : Int) * 34359738368 - (-778820337 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 34359738368 := rfl
  have hBridge44 : (q11EdgeS004G037082P00AtanUp - q11EdgeS004G037082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-10552738684198968997045937789457833517141792992202849434717102996393976052387725086537413967338100868591061021440778518294724363051474446927 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 455 : Nat) : Int)) * (((5005 * 2 ^ 455 : Nat) : Int) : Int) = (-10552738683775470101200152927025278494203678553247180258622865876071458648183129760439783466748651652814961821356017684223013398787435883087 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G037082P00AtanDown * q11EdgeS004G037082P00AtanH0) + (((-q11EdgeS004G037082P00AtanDown) * q11EdgeS004G037082P00AtanP6) / (13 : Rat))) + (q11EdgeS004G037082P00AtanUp - q11EdgeS004G037082P00AtanDown)) = N3.frac (-10552738683775470101200152927025278494203678553247180258622865876071458648183129760439783466748651652814961821356017684223013398787435883087) (((5005 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G037082P00AtanSeries.lo = N3.frac (-10552738684198968997075803676019579829335126275608860620029873050797288376226291950684927064879463862227044847897162586278606533273962845617) (((5005 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_f1fa2ec658283c5b
  have hBridge53 : q11EdgeS004G037082P00AtanSeries.hi = N3.frac (-10552738683775470101200152927025278494203678553247180258622865876071458648183129760439783466748651652814961821356017684223013398787435883087) (((5005 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_24af2920d01e78a8
  have hInt54 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-10552738684198968997075803676019579829335126275608860620029873050797288376226291950684927064879463862227044847897162586278606533273962845617 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) = (-10552738684198968997075803676019579829335126275608860620029873050797288376226291950684927064879463862227044847897162586278606533273962845617 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G037082P00AtanDown * q11EdgeS004G037082P00AtanH0) - (((-q11EdgeS004G037082P00AtanDown) * q11EdgeS004G037082P00AtanP6) / (13 : Rat))) = q11EdgeS004G037082P00AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-10552738683775470101200152927025278494203678553247180258622865876071458648183129760439783466748651652814961821356017684223013398787435883087 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) = (-10552738683775470101200152927025278494203678553247180258622865876071458648183129760439783466748651652814961821356017684223013398787435883087 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G037082P00AtanDown * q11EdgeS004G037082P00AtanH0) + (((-q11EdgeS004G037082P00AtanDown) * q11EdgeS004G037082P00AtanP6) / (13 : Rat))) + (q11EdgeS004G037082P00AtanUp - q11EdgeS004G037082P00AtanDown)) = q11EdgeS004G037082P00AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_64eef41fc7127c0e : q11EdgeS004G037082P00AtanShifted.lo = N3.frac (27569616231021520728460072045005756010868728025180965551329668510871921339566197613986276655710143531530745255716034898286841409085384339341653881691398943) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS004G037082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_62911126b97351f3 : q11EdgeS004G037082P00AtanShifted.hi = N3.frac (27569616231061908730506780410381946094705566416165219585972395788249674899649767719677063813881585511416969436058748291755358716016724111257217427603889377) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS004G037082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082P00AtanShifted_exact : atanS q11EdgeS004G037082P00AtanReduced = q11EdgeS004G037082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G037082P00AtanReduced q11EdgeS004G037082P00AtanRatio q11EdgeS004G037082P00AtanIndex q11EdgeS004G037082P00AtanSeries q11EdgeS004G037082P00AtanShifted
    q11EdgeS004G037082P00AtanIndex_exact q11EdgeS004G037082P00AtanRatio_exact q11EdgeS004G037082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G037082P00AtanSeries.lo = N3.frac (-10552738684198968997075803676019579829335126275608860620029873050797288376226291950684927064879463862227044847897162586278606533273962845617) (((5005 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_f1fa2ec658283c5b
  have hBridge9 : q11EdgeS004G037082P00AtanSeries.hi = N3.frac (-10552738683775470101200152927025278494203678553247180258622865876071458648183129760439783466748651652814961821356017684223013398787435883087) (((5005 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_24af2920d01e78a8
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((643501108793284386802 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) + (-10552738684198968997075803676019579829335126275608860620029873050797288376226291950684927064879463862227044847897162586278606533273962845617 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) = (27569616231021520728460072045005756010868728025180965551329668510871921339566197613986276655710143531530745255716034898286841409085384339341653881691398943 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G037082P00AtanSeries.lo) = N3.frac (27569616231021520728460072045005756010868728025180965551329668510871921339566197613986276655710143531530745255716034898286841409085384339341653881691398943) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((643501108793284386803 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) + (-10552738683775470101200152927025278494203678553247180258622865876071458648183129760439783466748651652814961821356017684223013398787435883087 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) = (27569616231061908730506780410381946094705566416165219585972395788249674899649767719677063813881585511416969436058748291755358716016724111257217427603889377 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G037082P00AtanSeries.hi) = N3.frac (27569616231061908730506780410381946094705566416165219585972395788249674899649767719677063813881585511416969436058748291755358716016724111257217427603889377) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G037082P00AtanShifted.lo = N3.frac (27569616231021520728460072045005756010868728025180965551329668510871921339566197613986276655710143531530745255716034898286841409085384339341653881691398943) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_64eef41fc7127c0e
  have hBridge21 : q11EdgeS004G037082P00AtanShifted.hi = N3.frac (27569616231061908730506780410381946094705566416165219585972395788249674899649767719677063813881585511416969436058748291755358716016724111257217427603889377) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_62911126b97351f3
  have hInt22 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (27569616231021520728460072045005756010868728025180965551329668510871921339566197613986276655710143531530745255716034898286841409085384339341653881691398943 : Int) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) = (27569616231021520728460072045005756010868728025180965551329668510871921339566197613986276655710143531530745255716034898286841409085384339341653881691398943 : Int) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G037082P00AtanSeries.lo) = q11EdgeS004G037082P00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (27569616231061908730506780410381946094705566416165219585972395788249674899649767719677063813881585511416969436058748291755358716016724111257217427603889377 : Int) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) = (27569616231061908730506780410381946094705566416165219585972395788249674899649767719677063813881585511416969436058748291755358716016724111257217427603889377 : Int) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G037082P00AtanSeries.hi) = q11EdgeS004G037082P00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G037082P00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_46604c898669c5a3 : q11EdgeS004G037082P00AtanPositive.lo = N3.frac (42184858493921228120657106649750563180273206188987237365235571949626651997348844703650133493925205299746299205714355807378613921520920077827124770938118943) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS004G037082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_46b80fa88a7305d1 : q11EdgeS004G037082P00AtanPositive.hi = N3.frac (42184858493961616122925850404231948118065083987837669542849489108000500948772066814156539526425721779525564536497888698261170316626049047774752567409155297) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS004G037082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082P00AtanPositive_exact : atanP q11EdgeS004G037082P00AtanMagnitude = q11EdgeS004G037082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G037082P00AtanMagnitude q11EdgeS004G037082P00AtanReduced q11EdgeS004G037082P00AtanShifted q11EdgeS004G037082P00AtanPositive
    q11EdgeS004G037082P00AtanReduced_exact q11EdgeS004G037082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G037082P00AtanMagnitude = N3.frac (3333720045863513870157) (2384194466950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2384194466950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2384194466949999999999 rfl
  have hInt7 : (1 : Int) * 2384194466950000000000 < (3333720045863513870157 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 949525578913513870156 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G037082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G037082P00AtanShifted.lo = N3.frac (27569616231021520728460072045005756010868728025180965551329668510871921339566197613986276655710143531530745255716034898286841409085384339341653881691398943) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_64eef41fc7127c0e
  have hBridge24 : q11EdgeS004G037082P00AtanShifted.hi = N3.frac (27569616231061908730506780410381946094705566416165219585972395788249674899649767719677063813881585511416969436058748291755358716016724111257217427603889377) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_62911126b97351f3
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) - (27569616231061908730506780410381946094705566416165219585972395788249674899649767719677063813881585511416969436058748291755358716016724111257217427603889377 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) = (42184858493921228120657106649750563180273206188987237365235571949626651997348844703650133493925205299746299205714355807378613921520920077827124770938118943 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G037082P00AtanShifted.hi) = N3.frac (42184858493921228120657106649750563180273206188987237365235571949626651997348844703650133493925205299746299205714355807378613921520920077827124770938118943) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) - (27569616231021520728460072045005756010868728025180965551329668510871921339566197613986276655710143531530745255716034898286841409085384339341653881691398943 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) = (42184858493961616122925850404231948118065083987837669542849489108000500948772066814156539526425721779525564536497888698261170316626049047774752567409155297 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G037082P00AtanShifted.lo) = N3.frac (42184858493961616122925850404231948118065083987837669542849489108000500948772066814156539526425721779525564536497888698261170316626049047774752567409155297) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G037082P00AtanPositive.lo = N3.frac (42184858493921228120657106649750563180273206188987237365235571949626651997348844703650133493925205299746299205714355807378613921520920077827124770938118943) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_46604c898669c5a3
  have hBridge46 : q11EdgeS004G037082P00AtanPositive.hi = N3.frac (42184858493961616122925850404231948118065083987837669542849489108000500948772066814156539526425721779525564536497888698261170316626049047774752567409155297) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_46b80fa88a7305d1
  have hInt47 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (42184858493921228120657106649750563180273206188987237365235571949626651997348844703650133493925205299746299205714355807378613921520920077827124770938118943 : Int) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) = (42184858493921228120657106649750563180273206188987237365235571949626651997348844703650133493925205299746299205714355807378613921520920077827124770938118943 : Int) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G037082P00AtanShifted.hi) = q11EdgeS004G037082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (42184858493961616122925850404231948118065083987837669542849489108000500948772066814156539526425721779525564536497888698261170316626049047774752567409155297 : Int) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) = (42184858493961616122925850404231948118065083987837669542849489108000500948772066814156539526425721779525564536497888698261170316626049047774752567409155297 : Int) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G037082P00AtanShifted.lo) = q11EdgeS004G037082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G037082P00AtanValue_exact : atanI q11EdgeS004G037082P00AtanArgument = q11EdgeS004G037082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G037082P00AtanArgument q11EdgeS004G037082P00AtanMagnitude q11EdgeS004G037082P00AtanPositive q11EdgeS004G037082P00AtanValue
    q11EdgeS004G037082P00AtanMagnitude_exact q11EdgeS004G037082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G037082P00AtanArgument = N3.frac (3333720045863513870157) (2384194466950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2384194466950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2384194466949999999999 rfl
  have hInt7 : (0 : Int) * 2384194466950000000000 ≤ (3333720045863513870157 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3333720045863513870157 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G037082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G037082P00AtanPositive.lo = N3.frac (42184858493921228120657106649750563180273206188987237365235571949626651997348844703650133493925205299746299205714355807378613921520920077827124770938118943) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_46604c898669c5a3
  have hBridge10 : q11EdgeS004G037082P00AtanPositive.hi = N3.frac (42184858493961616122925850404231948118065083987837669542849489108000500948772066814156539526425721779525564536497888698261170316626049047774752567409155297) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_46b80fa88a7305d1
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 455) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1044489858510 : Int) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) ≤ (42184858493921228120657106649750563180273206188987237365235571949626651997348844703650133493925205299746299205714355807378613921520920077827124770938118943 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 11995629368875658485957713428390307660752207776212775531646675866010762117082335197564490231235820656828486046666602557158261981346722020022297585430560768 rfl
  have hInt13 : (42184858493921228120657106649750563180273206188987237365235571949626651997348844703650133493925205299746299205714355807378613921520920077827124770938118943 : Int) * 1099511627776 < ((1044489858510 : Int)+1) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 32411448452163312305050168144845320933485768423006302736283725097113012748732564781043739856928078825979331588091237049254588130362461979977702414569439231 rfl
  have hBridge14 : (rdn q11EdgeS004G037082P00AtanPositive.lo) = N3.frac (1044489858510) 1099511627776 := root129_rdn_cert (1044489858510 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 455) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1044489858512 : Int)-1) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) < (42184858493961616122925850404231948118065083987837669542849489108000500948772066814156539526425721779525564536497888698261170316626049047774752567409155297 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 11995629664963914191411079497550736792228816746360099738963324632584681860960083689185094385885334197225998762223334176904364263167961987675507609642729471 rfl
  have hInt17 : (42184858493961616122925850404231948118065083987837669542849489108000500948772066814156539526425721779525564536497888698261170316626049047774752567409155297 : Int) * 1099511627776 ≤ (1044489858512 : Int) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 32411448156075056599596802075684891802009159452858978528967076330539093004854816289423135702278565285581818872534505429508485848541222012324492390357270528 rfl
  have hBridge18 : (rup q11EdgeS004G037082P00AtanPositive.hi) = N3.frac (1044489858512) 1099511627776 := root129_rup_cert (1044489858512 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G037082P00AtanValue.lo = N3.frac (522244929255) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G037082P00AtanValue.hi = N3.frac (65280616157) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1044489858510 : Int) * 549755813888 = (522244929255 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G037082P00AtanPositive.lo) = q11EdgeS004G037082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1044489858512 : Int) * 68719476736 = (65280616157 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G037082P00AtanPositive.hi) = q11EdgeS004G037082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G037082P00 : EV := ⟨⟨((3086395883 : Rat) / 8589934592), ((197529336517 : Rat) / 549755813888)⟩, ⟨((1254193076105 : Rat) / 2199023255552), ((627096538057 : Rat) / 1099511627776)⟩, ⟨((522244929255 : Rat) / 549755813888), ((65280616157 : Rat) / 68719476736)⟩⟩
theorem q11EdgeS004G037082P00AtU_exact : edge q11EdgeS004G037082P00U q11EdgeS004G037082Y = q11EdgeS004G037082P00 := by
  refine q11Edge082_exact q11EdgeS004G037082P00U q11EdgeS004G037082Y q11EdgeS004G037082P00LogArgument q11EdgeS004G037082P00AtanArgument q11EdgeS004G037082P00LogValue q11EdgeS004G037082P00AtanValue q11EdgeS004G037082P00
    q11EdgeS004G037082P00LogArgument_exact q11EdgeS004G037082P00AtanArgument_exact q11EdgeS004G037082P00LogValue_exact q11EdgeS004G037082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G037082P00U = N3.frac (10001160137590541610471) (6951124093976657645000) := rfl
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
  have hInt18 : (0 : Int) * 6951124093976657645000 ≤ (10001160137590541610471 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10001160137590541610471 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G037082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1390224818795331529 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1390224818795331528 rfl
  have hInt22 : (0 : Int) * 1390224818795331529 ≤ (1430516680170000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1430516680170000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G037082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G037082P00LogValue.lo = N3.frac (1254193076105) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G037082P00LogValue.hi = N3.frac (627096538057) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1254193076105 : Int) * (2199023255552 : Int) = (1254193076105 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082P00LogValue.lo) = N3.frac (1254193076105) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (627096538057 : Int) * (1099511627776 : Int) = (627096538057 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082P00LogValue.hi) = N3.frac (627096538057) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G037082P00AtanValue.lo = N3.frac (522244929255) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G037082P00AtanValue.hi = N3.frac (65280616157) (68719476736) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1254193076105 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-944830179447 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082P00LogValue.lo) - (1 : Rat)) = N3.frac (-944830179447) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (6951124093976657645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (15285683534882496088403649495040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (10001160137590541610471 : Int) * (-944830179447 : Int) * (15285683534882496088403649495040000 : Int) = (-9449397927477854640031235304189537 : Int) * 6951124093976657645000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G037082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082P00LogValue.lo) - (1 : Rat))) = N3.frac (-9449397927477854640031235304189537) (15285683534882496088403649495040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1390224818795331529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (5970970130813475034532675584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1430516680170000000 : Int) * (522244929255 : Int) * (5970970130813475034532675584 : Int) = (5836563144011555557604296875 : Int) * 1390224818795331529 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G037082Y * q11EdgeS004G037082P00AtanValue.lo) = N3.frac (5836563144011555557604296875) (5970970130813475034532675584) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (15285683534882496088403649495040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (5970970130813475034532675584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (15285683534882496088403649495040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-9449397927477854640031235304189537 : Int) * 5970970130813475034532675584 + (5836563144011555557604296875 : Int) * 15285683534882496088403649495040000) * (15285683534882496088403649495040000 : Int) = (5492203721191727587435764695810463 : Int) * 15285683534882496088403649495040000 * 5970970130813475034532675584 := rfl
  have hBridge57 : ((q11EdgeS004G037082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G037082Y * q11EdgeS004G037082P00AtanValue.lo)) = N3.frac (5492203721191727587435764695810463) (15285683534882496088403649495040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((627096538057 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-472415089719 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082P00LogValue.hi) - (1 : Rat)) = N3.frac (-472415089719) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (6951124093976657645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (7642841767441248044201824747520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (10001160137590541610471 : Int) * (-472415089719 : Int) * (7642841767441248044201824747520000 : Int) = (-4724698963693922099396460214847649 : Int) * 6951124093976657645000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G037082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082P00LogValue.hi) - (1 : Rat))) = N3.frac (-4724698963693922099396460214847649) (7642841767441248044201824747520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1390224818795331529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (746371266351684379316584448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1430516680170000000 : Int) * (65280616157 : Int) * (746371266351684379316584448 : Int) = (729570393002841433646015625 : Int) * 1390224818795331529 * 68719476736 := rfl
  have hBridge72 : (q11EdgeS004G037082Y * q11EdgeS004G037082P00AtanValue.hi) = N3.frac (729570393002841433646015625) (746371266351684379316584448) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (7642841767441248044201824747520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (746371266351684379316584448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (7642841767441248044201824747520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-4724698963693922099396460214847649 : Int) * 746371266351684379316584448 + (729570393002841433646015625 : Int) * 7642841767441248044201824747520000) * (7642841767441248044201824747520000 : Int) = (2746101860655174181138739785152351 : Int) * 7642841767441248044201824747520000 * 746371266351684379316584448 := rfl
  have hBridge77 : ((q11EdgeS004G037082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G037082Y * q11EdgeS004G037082P00AtanValue.hi)) = N3.frac (2746101860655174181138739785152351) (7642841767441248044201824747520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (15285683534882496088403649495040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (395058673024 : Int) * 15285683534882496088403649495040000 ≤ (5492203721191727587435764695810463 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9436345797446642540565590901260288 rfl
  have hInt80 : (5492203721191727587435764695810463 : Int) * 1099511627776 < ((395058673024 : Int)+1) * 15285683534882496088403649495040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5849337737435853547838058593779711 rfl
  have hBridge81 : (rdn ((q11EdgeS004G037082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G037082Y * q11EdgeS004G037082P00AtanValue.lo))) = N3.frac (395058673024) 1099511627776 := root129_rdn_cert (395058673024 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (7642841767441248044201824747520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((395058673034 : Int)-1) * 7642841767441248044201824747520000 < (2746101860655174181138739785152351 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1145057608884244073682506535141375 rfl
  have hInt84 : (2746101860655174181138739785152351 : Int) * 1099511627776 ≤ (395058673034 : Int) * 7642841767441248044201824747520000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6497784158557003970519318212378624 rfl
  have hBridge85 : (rup ((q11EdgeS004G037082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G037082Y * q11EdgeS004G037082P00AtanValue.hi))) = N3.frac (395058673034) 1099511627776 := root129_rup_cert (395058673034 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G037082P00.g.lo = N3.frac (3086395883) (8589934592) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (395058673024 : Int) * 8589934592 = (3086395883 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G037082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G037082Y * q11EdgeS004G037082P00AtanValue.lo))) = q11EdgeS004G037082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G037082P00.g.hi = N3.frac (197529336517) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (395058673034 : Int) * 549755813888 = (197529336517 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G037082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G037082Y * q11EdgeS004G037082P00AtanValue.hi))) = q11EdgeS004G037082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G037082P00.l.lo = N3.frac (1254193076105) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1254193076105 : Int) * 2199023255552 = (1254193076105 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082P00LogValue.lo) = q11EdgeS004G037082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G037082P00.l.hi = N3.frac (627096538057) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (627096538057 : Int) * 1099511627776 = (627096538057 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082P00LogValue.hi) = q11EdgeS004G037082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G037082P00.a.lo = N3.frac (522244929255) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (522244929255 : Int) * 549755813888 = (522244929255 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G037082P00AtanValue.lo = q11EdgeS004G037082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G037082P00.a.hi = N3.frac (65280616157) (68719476736) := rfl
  have hInt112 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (65280616157 : Int) * 68719476736 = (65280616157 : Int) * 68719476736 := rfl
  have hBridge115 : q11EdgeS004G037082P00AtanValue.hi = q11EdgeS004G037082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G037082P00_exact : edge (q11EdgeS004G037082X - pinnedEdge 0) q11EdgeS004G037082Y = q11EdgeS004G037082P00 := by
  rw [q11EdgeS004G037082P00U_exact]
  exact q11EdgeS004G037082P00AtU_exact

end Li2Lean.P0.Q11Data
end
