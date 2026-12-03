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
def q11EdgeS004G037082P06U : Rat := ((4787817067108048376721 : Rat) / 6951124093976657645000)
def q11EdgeS004G037082P06LogArgument : Rat := ((74082641574206065993987073046326043134711841 : Rat) / 48318126169862809623498142125536946025000000)
def q11EdgeS004G037082P06AtanArgument : Rat := ((1595939022369349458907 : Rat) / 2384194466950000000000)
theorem q11EdgeS004G037082P06U_exact : q11EdgeS004G037082X - pinnedEdge 6 = q11EdgeS004G037082P06U := by
  have hBridge1 : q11EdgeS004G037082X = N3.frac (11738941161084706021721) (6951124093976657645000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (6951124093976657645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6951124093976657645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11738941161084706021721 : Int) * 32 - (32 : Int) * 6951124093976657645000) * (6951124093976657645000 : Int) = (4787817067108048376721 : Int) * 6951124093976657645000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G037082X - pinnedEdge 6) = N3.frac (4787817067108048376721) (6951124093976657645000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G037082P06U = N3.frac (4787817067108048376721) (6951124093976657645000) := rfl
  have hInt9 : (6951124093976657645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6951124093976657645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4787817067108048376721 : Int) * 6951124093976657645000 = (4787817067108048376721 : Int) * 6951124093976657645000 := rfl
  have hBridge12 : (q11EdgeS004G037082X - pinnedEdge 6) = q11EdgeS004G037082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G037082P06LogArgument_exact : q11EdgeS004G037082P06U ^ 2 + q11EdgeS004G037082Y ^ 2 = q11EdgeS004G037082P06LogArgument := by
  have hBridge1 : q11EdgeS004G037082P06U = N3.frac (4787817067108048376721) (6951124093976657645000) := rfl
  have hInt2 : (6951124093976657645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (6951124093976657645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (48318126169862809623498142125536946025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4787817067108048376721 : Int) * (4787817067108048376721 : Int) * (48318126169862809623498142125536946025000000 : Int) = (22923192268091114213264573046326043134711841 : Int) * 6951124093976657645000 * 6951124093976657645000 := rfl
  have hBridge6 : (q11EdgeS004G037082P06U * q11EdgeS004G037082P06U) = N3.frac (22923192268091114213264573046326043134711841) (48318126169862809623498142125536946025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P06U ^ 2) = (q11EdgeS004G037082P06U * q11EdgeS004G037082P06U) := pow_two q11EdgeS004G037082P06U
  have hBridge8 : (q11EdgeS004G037082P06U ^ 2) = N3.frac (22923192268091114213264573046326043134711841) (48318126169862809623498142125536946025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((22923192268091114213264573046326043134711841 : Int) * 1932725046794512384939925685021477841 + (2046377972244598071228900000000000000 : Int) * 48318126169862809623498142125536946025000000) * (48318126169862809623498142125536946025000000 : Int) = (74082641574206065993987073046326043134711841 : Int) * 48318126169862809623498142125536946025000000 * 1932725046794512384939925685021477841 := rfl
  have hBridge21 : ((q11EdgeS004G037082P06U ^ 2) + (q11EdgeS004G037082Y ^ 2)) = N3.frac (74082641574206065993987073046326043134711841) (48318126169862809623498142125536946025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G037082P06LogArgument = N3.frac (74082641574206065993987073046326043134711841) (48318126169862809623498142125536946025000000) := rfl
  have hInt23 : (48318126169862809623498142125536946025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (48318126169862809623498142125536946025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (74082641574206065993987073046326043134711841 : Int) * 48318126169862809623498142125536946025000000 = (74082641574206065993987073046326043134711841 : Int) * 48318126169862809623498142125536946025000000 := rfl
  have hBridge26 : ((q11EdgeS004G037082P06U ^ 2) + (q11EdgeS004G037082Y ^ 2)) = q11EdgeS004G037082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G037082P06AtanArgument_exact : q11EdgeS004G037082P06U / q11EdgeS004G037082Y = q11EdgeS004G037082P06AtanArgument := by
  have hBridge1 : q11EdgeS004G037082P06U = N3.frac (4787817067108048376721) (6951124093976657645000) := rfl
  have hBridge2 : q11EdgeS004G037082Y = N3.frac (1430516680170000000) (1390224818795331529) := rfl
  have hInt3 : (6951124093976657645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1390224818795331529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2384194466950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1430516680170000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (4787817067108048376721 : Int) * 1390224818795331529 * (2384194466950000000000 : Int) = (1595939022369349458907 : Int) * 6951124093976657645000 * (1430516680170000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G037082P06U / q11EdgeS004G037082Y) = N3.frac (1595939022369349458907) (2384194466950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G037082P06AtanArgument = N3.frac (1595939022369349458907) (2384194466950000000000) := rfl
  have hInt10 : (2384194466950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2384194466950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1595939022369349458907 : Int) * 2384194466950000000000 = (1595939022369349458907 : Int) * 2384194466950000000000 := rfl
  have hBridge13 : (q11EdgeS004G037082P06U / q11EdgeS004G037082Y) = q11EdgeS004G037082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G037082P06LogK : Int := 1
def q11EdgeS004G037082P06LogDown : Rat := ((210725074325 : Rat) / 274877906944)
def q11EdgeS004G037082P06LogUp : Rat := ((842900297301 : Rat) / 1099511627776)
def q11EdgeS004G037082P06LogY : Rat := ((-64152832619 : Rat) / 485602981269)
theorem q11EdgeS004G037082P06LogK_exact : logRed q11EdgeS004G037082P06LogArgument = q11EdgeS004G037082P06LogK := by
  have hBridge1 : q11EdgeS004G037082P06LogArgument = N3.frac (74082641574206065993987073046326043134711841) (48318126169862809623498142125536946025000000) := rfl
  have hInt2 : (48318126169862809623498142125536946025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-17746488382846395398469141597445507200070239 : Int) * 74082641574206065993987073046326043134711841 + (27209389980177582172715909647471443673871209 : Int) * 48318126169862809623498142125536946025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G037082P06LogArgument.num = (74082641574206065993987073046326043134711841 : Int) ∧ q11EdgeS004G037082P06LogArgument.den = (48318126169862809623498142125536946025000000 : Nat) := N3.canonical hInt2 (-17746488382846395398469141597445507200070239) (27209389980177582172715909647471443673871209) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 74082641574206065993987073046326043134711841 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (74082641574206065993987073046326043134711841 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 74082641574206065993987073046326043134711841 = 145 := N3.log2 hInt5 hInt6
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
  have hInt21 : (74082641574206065993987073046326043134711841 : Int) * 1 * (48318126169862809623498142125536946025000000 : Int) = (74082641574206065993987073046326043134711841 : Int) * 48318126169862809623498142125536946025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS004G037082P06LogArgument / pow2z (0 : Int)) = N3.frac (74082641574206065993987073046326043134711841) (48318126169862809623498142125536946025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (48318126169862809623498142125536946025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48318126169862809623498142125536946024999999 rfl
  have hInt41 : (4 : Int) * 48318126169862809623498142125536946025000000 < (74082641574206065993987073046326043134711841 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28975420043166959487968650636830345304135522 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS004G037082P06LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (145 : Int) - 145 = 0 := rfl
  have he : (Nat.log2 q11EdgeS004G037082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G037082P06LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 74082641574206065993987073046326043134711841 : Int) - (Nat.log2 48318126169862809623498142125536946025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS004G037082P06LogArgument (0) he hBridge42
theorem q11EdgeS004G037082P06LogDown_exact : rdn (q11EdgeS004G037082P06LogArgument / pow2z q11EdgeS004G037082P06LogK) = q11EdgeS004G037082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G037082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G037082P06LogK]
  have hBridge8 : pow2z q11EdgeS004G037082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082P06LogArgument = N3.frac (74082641574206065993987073046326043134711841) (48318126169862809623498142125536946025000000) := rfl
  have hInt10 : (48318126169862809623498142125536946025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (96636252339725619246996284251073892050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (74082641574206065993987073046326043134711841 : Int) * 1 * (96636252339725619246996284251073892050000000 : Int) = (74082641574206065993987073046326043134711841 : Int) * 48318126169862809623498142125536946025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G037082P06LogArgument / pow2z q11EdgeS004G037082P06LogK) = N3.frac (74082641574206065993987073046326043134711841) (96636252339725619246996284251073892050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (96636252339725619246996284251073892050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (842900297300 : Int) * 96636252339725619246996284251073892050000000 ≤ (74082641574206065993987073046326043134711841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 88737652182235986242271290255099481611695616 rfl
  have hInt18 : (74082641574206065993987073046326043134711841 : Int) * 1099511627776 < ((842900297300 : Int)+1) * 96636252339725619246996284251073892050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7898600157489633004724993995974410438304383 rfl
  have hBridge19 : (rdn (q11EdgeS004G037082P06LogArgument / pow2z q11EdgeS004G037082P06LogK)) = N3.frac (842900297300) 1099511627776 := root129_rdn_cert (842900297300 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G037082P06LogDown = N3.frac (210725074325) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (842900297300 : Int) * 274877906944 = (210725074325 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G037082P06LogArgument / pow2z q11EdgeS004G037082P06LogK)) = q11EdgeS004G037082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G037082P06LogUp_exact : rup (q11EdgeS004G037082P06LogArgument / pow2z q11EdgeS004G037082P06LogK) = q11EdgeS004G037082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G037082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G037082P06LogK]
  have hBridge8 : pow2z q11EdgeS004G037082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082P06LogArgument = N3.frac (74082641574206065993987073046326043134711841) (48318126169862809623498142125536946025000000) := rfl
  have hInt10 : (48318126169862809623498142125536946025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (96636252339725619246996284251073892050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (74082641574206065993987073046326043134711841 : Int) * 1 * (96636252339725619246996284251073892050000000 : Int) = (74082641574206065993987073046326043134711841 : Int) * 48318126169862809623498142125536946025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G037082P06LogArgument / pow2z q11EdgeS004G037082P06LogK) = N3.frac (74082641574206065993987073046326043134711841) (96636252339725619246996284251073892050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (96636252339725619246996284251073892050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((842900297301 : Int)-1) * 96636252339725619246996284251073892050000000 < (74082641574206065993987073046326043134711841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 88737652182235986242271290255099481611695615 rfl
  have hInt18 : (74082641574206065993987073046326043134711841 : Int) * 1099511627776 ≤ (842900297301 : Int) * 96636252339725619246996284251073892050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7898600157489633004724993995974410438304384 rfl
  have hBridge19 : (rup (q11EdgeS004G037082P06LogArgument / pow2z q11EdgeS004G037082P06LogK)) = N3.frac (842900297301) 1099511627776 := root129_rup_cert (842900297301 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G037082P06LogUp = N3.frac (842900297301) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (842900297301 : Int) * 1099511627776 = (842900297301 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G037082P06LogArgument / pow2z q11EdgeS004G037082P06LogK)) = q11EdgeS004G037082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G037082P06LogY_exact : logCoordinate q11EdgeS004G037082P06LogDown = q11EdgeS004G037082P06LogY := by
  have hBridge1 : q11EdgeS004G037082P06LogDown = N3.frac (210725074325) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((210725074325 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-64152832619 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS004G037082P06LogDown - (1 : Rat)) = N3.frac (-64152832619) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((210725074325 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (485602981269 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS004G037082P06LogDown + (1 : Rat)) = N3.frac (485602981269) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (485602981269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (485602981269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-64152832619 : Int) * 274877906944 * (485602981269 : Int) = (-64152832619 : Int) * 274877906944 * (485602981269 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G037082P06LogDown - (1 : Rat)) / (q11EdgeS004G037082P06LogDown + (1 : Rat))) = N3.frac (-64152832619) (485602981269) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G037082P06LogDown = ((q11EdgeS004G037082P06LogDown - (1 : Rat)) / (q11EdgeS004G037082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G037082P06LogDown = N3.frac (-64152832619) (485602981269) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G037082P06LogY = N3.frac (-64152832619) (485602981269) := rfl
  have hInt23 : (485602981269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (485602981269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-64152832619 : Int) * 485602981269 = (-64152832619 : Int) * 485602981269 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G037082P06LogDown = q11EdgeS004G037082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G037082P06LogH0 : Rat := ((1494026353658954787863847741585821942721554988455114927177549827295218801487376621076799345694618075254256922109918108 : Rat) / 1485293802024116603227064746817480767900365511933704061371865764707192579102392897861548477951158638408107439206589965)
def q11EdgeS004G037082P06LogH1 : Rat := ((2121824638559983287574768301769162237734543745565124051547068856951053677017388389438957821063 : Rat) / 6298681961034391214494892073366905473872568479905970109984565114455049876144657761385826776565)
def q11EdgeS004G037082P06LogH2 : Rat := ((5409675619480925493505176181687272947564358070334299227462266283093728 : Rat) / 26710805897253633229672423134969817687426351495267558422001198439547165)
def q11EdgeS004G037082P06LogH3 : Rat := ((3280915093433875796125673037737321551036684819 : Rat) / 22654490450366903144577669170738424855627412353)
def q11EdgeS004G037082P06LogH4 : Rat := ((32480902259112608480820 : Rat) / 288212534398972045928219)
def q11EdgeS004G037082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G037082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G037082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G037082P06LogP1 : Rat := ((4115585933041430399161 : Rat) / 235810255417340764850361)
def q11EdgeS004G037082P06LogP2 : Rat := ((16938047572248501224972889682400639789503921 : Rat) / 55606476559991489536690642509994315554721830321)
def q11EdgeS004G037082P06LogP3 : Rat := ((69709990321532482893757955475283535068827895339144219465204610281 : Rat) / 13112577440469965403657371357167001410191118006767710498073315597595881)
def q11EdgeS004G037082P06LogP4 : Rat := ((286897455559753346324643912560433042566440535183330895201573153519819990127479274374241 : Rat) / 3092080235416882959842947017834662687173806344681112599446968328914297211925559264680314963041)
def q11EdgeS004G037082P06LogP5 : Rat := ((1180751132327099789185497577592735711963400406970049543611507533398365223366320252679522182763932443126411801 : Rat) / 729144230084566332493286330255854195151088524040181993764370466310803629741174695313851070994205149763980015610507801)
def q11EdgeS004G037082P06LogP6 : Rat := ((4859482750628152437781213833029673214855376135813034255884229420541610233104483347929774624736966406536046664313560504697090898961 : Rat) / 171939687132321869099377149776015246006455910741147755493421317943218319972842871294182781073251500720878844652954949987368317151866988166161)
theorem q11EdgeS004G037082P06LogH6_exact : hsum (q11EdgeS004G037082P06LogY ^ 2) 6 0 = q11EdgeS004G037082P06LogH6 := by
  have hBridge1 : q11EdgeS004G037082P06LogY = N3.frac (-64152832619) (485602981269) := rfl
  have hInt2 : (485602981269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (485602981269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (235810255417340764850361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-64152832619 : Int) * (-64152832619 : Int) * (235810255417340764850361 : Int) = (4115585933041430399161 : Int) * 485602981269 * 485602981269 := rfl
  have hBridge6 : (q11EdgeS004G037082P06LogY * q11EdgeS004G037082P06LogY) = N3.frac (4115585933041430399161) (235810255417340764850361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P06LogY ^ 2) = (q11EdgeS004G037082P06LogY * q11EdgeS004G037082P06LogY) := pow_two q11EdgeS004G037082P06LogY
  have hBridge8 : (q11EdgeS004G037082P06LogY ^ 2) = N3.frac (4115585933041430399161) (235810255417340764850361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G037082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G037082P06LogH5_exact : hsum (q11EdgeS004G037082P06LogY ^ 2) 5 1 = q11EdgeS004G037082P06LogH5 := by
  have hBridge1 : q11EdgeS004G037082P06LogY = N3.frac (-64152832619) (485602981269) := rfl
  have hInt2 : (485602981269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (485602981269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (235810255417340764850361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-64152832619 : Int) * (-64152832619 : Int) * (235810255417340764850361 : Int) = (4115585933041430399161 : Int) * 485602981269 * 485602981269 := rfl
  have hBridge6 : (q11EdgeS004G037082P06LogY * q11EdgeS004G037082P06LogY) = N3.frac (4115585933041430399161) (235810255417340764850361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P06LogY ^ 2) = (q11EdgeS004G037082P06LogY * q11EdgeS004G037082P06LogY) := pow_two q11EdgeS004G037082P06LogY
  have hBridge8 : (q11EdgeS004G037082P06LogY ^ 2) = N3.frac (4115585933041430399161) (235810255417340764850361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G037082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (235810255417340764850361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4115585933041430399161 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 235810255417340764850361 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G037082P06LogY ^ 2) * q11EdgeS004G037082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G037082P06LogY ^ 2) * q11EdgeS004G037082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G037082P06LogY ^ 2) * q11EdgeS004G037082P06LogH6)) = q11EdgeS004G037082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G037082P06LogY ^ 2) 5 0 q11EdgeS004G037082P06LogH6 q11EdgeS004G037082P06LogH5 q11EdgeS004G037082P06LogH6_exact hBridge32
theorem q11EdgeS004G037082P06LogH4_exact : hsum (q11EdgeS004G037082P06LogY ^ 2) 4 2 = q11EdgeS004G037082P06LogH4 := by
  have hBridge1 : q11EdgeS004G037082P06LogY = N3.frac (-64152832619) (485602981269) := rfl
  have hInt2 : (485602981269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (485602981269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (235810255417340764850361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-64152832619 : Int) * (-64152832619 : Int) * (235810255417340764850361 : Int) = (4115585933041430399161 : Int) * 485602981269 * 485602981269 := rfl
  have hBridge6 : (q11EdgeS004G037082P06LogY * q11EdgeS004G037082P06LogY) = N3.frac (4115585933041430399161) (235810255417340764850361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P06LogY ^ 2) = (q11EdgeS004G037082P06LogY * q11EdgeS004G037082P06LogY) := pow_two q11EdgeS004G037082P06LogY
  have hBridge8 : (q11EdgeS004G037082P06LogY ^ 2) = N3.frac (4115585933041430399161) (235810255417340764850361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082P06LogH4 = N3.frac (32480902259112608480820) (288212534398972045928219) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G037082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (235810255417340764850361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2593912809590748413353971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4115585933041430399161 : Int) * (1 : Int) * (2593912809590748413353971 : Int) = (4115585933041430399161 : Int) * 235810255417340764850361 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G037082P06LogY ^ 2) * q11EdgeS004G037082P06LogH5) = N3.frac (4115585933041430399161) (2593912809590748413353971) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2593912809590748413353971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (288212534398972045928219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2593912809590748413353971 + (4115585933041430399161 : Int) * 9) * (288212534398972045928219 : Int) = (32480902259112608480820 : Int) * 9 * 2593912809590748413353971 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G037082P06LogY ^ 2) * q11EdgeS004G037082P06LogH5)) = N3.frac (32480902259112608480820) (288212534398972045928219) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (288212534398972045928219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (288212534398972045928219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (32480902259112608480820 : Int) * 288212534398972045928219 = (32480902259112608480820 : Int) * 288212534398972045928219 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G037082P06LogY ^ 2) * q11EdgeS004G037082P06LogH5)) = q11EdgeS004G037082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G037082P06LogY ^ 2) 4 1 q11EdgeS004G037082P06LogH5 q11EdgeS004G037082P06LogH4 q11EdgeS004G037082P06LogH5_exact hBridge32
theorem q11EdgeS004G037082P06LogH3_exact : hsum (q11EdgeS004G037082P06LogY ^ 2) 3 3 = q11EdgeS004G037082P06LogH3 := by
  have hBridge1 : q11EdgeS004G037082P06LogY = N3.frac (-64152832619) (485602981269) := rfl
  have hInt2 : (485602981269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (485602981269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (235810255417340764850361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-64152832619 : Int) * (-64152832619 : Int) * (235810255417340764850361 : Int) = (4115585933041430399161 : Int) * 485602981269 * 485602981269 := rfl
  have hBridge6 : (q11EdgeS004G037082P06LogY * q11EdgeS004G037082P06LogY) = N3.frac (4115585933041430399161) (235810255417340764850361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P06LogY ^ 2) = (q11EdgeS004G037082P06LogY * q11EdgeS004G037082P06LogY) := pow_two q11EdgeS004G037082P06LogY
  have hBridge8 : (q11EdgeS004G037082P06LogY ^ 2) = N3.frac (4115585933041430399161) (235810255417340764850361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082P06LogH3 = N3.frac (3280915093433875796125673037737321551036684819) (22654490450366903144577669170738424855627412353) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G037082P06LogH4 = N3.frac (32480902259112608480820) (288212534398972045928219) := rfl
  have hInt19 : (235810255417340764850361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (288212534398972045928219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (22654490450366903144577669170738424855627412353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4115585933041430399161 : Int) * (32480902259112608480820 : Int) * (22654490450366903144577669170738424855627412353 : Int) = (44559314810032489757434584774689428804197340 : Int) * 235810255417340764850361 * 288212534398972045928219 := rfl
  have hBridge23 : ((q11EdgeS004G037082P06LogY ^ 2) * q11EdgeS004G037082P06LogH4) = N3.frac (44559314810032489757434584774689428804197340) (22654490450366903144577669170738424855627412353) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (22654490450366903144577669170738424855627412353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22654490450366903144577669170738424855627412353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 22654490450366903144577669170738424855627412353 + (44559314810032489757434584774689428804197340 : Int) * 7) * (22654490450366903144577669170738424855627412353 : Int) = (3280915093433875796125673037737321551036684819 : Int) * 7 * 22654490450366903144577669170738424855627412353 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G037082P06LogY ^ 2) * q11EdgeS004G037082P06LogH4)) = N3.frac (3280915093433875796125673037737321551036684819) (22654490450366903144577669170738424855627412353) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22654490450366903144577669170738424855627412353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22654490450366903144577669170738424855627412353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3280915093433875796125673037737321551036684819 : Int) * 22654490450366903144577669170738424855627412353 = (3280915093433875796125673037737321551036684819 : Int) * 22654490450366903144577669170738424855627412353 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G037082P06LogY ^ 2) * q11EdgeS004G037082P06LogH4)) = q11EdgeS004G037082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G037082P06LogY ^ 2) 3 2 q11EdgeS004G037082P06LogH4 q11EdgeS004G037082P06LogH3 q11EdgeS004G037082P06LogH4_exact hBridge32
theorem q11EdgeS004G037082P06LogH2_exact : hsum (q11EdgeS004G037082P06LogY ^ 2) 2 4 = q11EdgeS004G037082P06LogH2 := by
  have hBridge1 : q11EdgeS004G037082P06LogY = N3.frac (-64152832619) (485602981269) := rfl
  have hInt2 : (485602981269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (485602981269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (235810255417340764850361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-64152832619 : Int) * (-64152832619 : Int) * (235810255417340764850361 : Int) = (4115585933041430399161 : Int) * 485602981269 * 485602981269 := rfl
  have hBridge6 : (q11EdgeS004G037082P06LogY * q11EdgeS004G037082P06LogY) = N3.frac (4115585933041430399161) (235810255417340764850361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P06LogY ^ 2) = (q11EdgeS004G037082P06LogY * q11EdgeS004G037082P06LogY) := pow_two q11EdgeS004G037082P06LogY
  have hBridge8 : (q11EdgeS004G037082P06LogY ^ 2) = N3.frac (4115585933041430399161) (235810255417340764850361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082P06LogH2 = N3.frac (5409675619480925493505176181687272947564358070334299227462266283093728) (26710805897253633229672423134969817687426351495267558422001198439547165) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G037082P06LogH3 = N3.frac (3280915093433875796125673037737321551036684819) (22654490450366903144577669170738424855627412353) := rfl
  have hInt19 : (235810255417340764850361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22654490450366903144577669170738424855627412353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5342161179450726645934484626993963537485270299053511684400239687909433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4115585933041430399161 : Int) * (3280915093433875796125673037737321551036684819 : Int) * (5342161179450726645934484626993963537485270299053511684400239687909433 : Int) = (13502888006039769514138310938661882015817554256157508612405319036859 : Int) * 235810255417340764850361 * 22654490450366903144577669170738424855627412353 := rfl
  have hBridge23 : ((q11EdgeS004G037082P06LogY ^ 2) * q11EdgeS004G037082P06LogH3) = N3.frac (13502888006039769514138310938661882015817554256157508612405319036859) (5342161179450726645934484626993963537485270299053511684400239687909433) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5342161179450726645934484626993963537485270299053511684400239687909433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (26710805897253633229672423134969817687426351495267558422001198439547165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5342161179450726645934484626993963537485270299053511684400239687909433 + (13502888006039769514138310938661882015817554256157508612405319036859 : Int) * 5) * (26710805897253633229672423134969817687426351495267558422001198439547165 : Int) = (5409675619480925493505176181687272947564358070334299227462266283093728 : Int) * 5 * 5342161179450726645934484626993963537485270299053511684400239687909433 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G037082P06LogY ^ 2) * q11EdgeS004G037082P06LogH3)) = N3.frac (5409675619480925493505176181687272947564358070334299227462266283093728) (26710805897253633229672423134969817687426351495267558422001198439547165) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (26710805897253633229672423134969817687426351495267558422001198439547165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (26710805897253633229672423134969817687426351495267558422001198439547165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5409675619480925493505176181687272947564358070334299227462266283093728 : Int) * 26710805897253633229672423134969817687426351495267558422001198439547165 = (5409675619480925493505176181687272947564358070334299227462266283093728 : Int) * 26710805897253633229672423134969817687426351495267558422001198439547165 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G037082P06LogY ^ 2) * q11EdgeS004G037082P06LogH3)) = q11EdgeS004G037082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G037082P06LogY ^ 2) 2 3 q11EdgeS004G037082P06LogH3 q11EdgeS004G037082P06LogH2 q11EdgeS004G037082P06LogH3_exact hBridge32
theorem q11EdgeS004G037082P06LogH1_exact : hsum (q11EdgeS004G037082P06LogY ^ 2) 1 5 = q11EdgeS004G037082P06LogH1 := by
  have hBridge1 : q11EdgeS004G037082P06LogY = N3.frac (-64152832619) (485602981269) := rfl
  have hInt2 : (485602981269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (485602981269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (235810255417340764850361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-64152832619 : Int) * (-64152832619 : Int) * (235810255417340764850361 : Int) = (4115585933041430399161 : Int) * 485602981269 * 485602981269 := rfl
  have hBridge6 : (q11EdgeS004G037082P06LogY * q11EdgeS004G037082P06LogY) = N3.frac (4115585933041430399161) (235810255417340764850361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P06LogY ^ 2) = (q11EdgeS004G037082P06LogY * q11EdgeS004G037082P06LogY) := pow_two q11EdgeS004G037082P06LogY
  have hBridge8 : (q11EdgeS004G037082P06LogY ^ 2) = N3.frac (4115585933041430399161) (235810255417340764850361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082P06LogH1 = N3.frac (2121824638559983287574768301769162237734543745565124051547068856951053677017388389438957821063) (6298681961034391214494892073366905473872568479905970109984565114455049876144657761385826776565) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G037082P06LogH2 = N3.frac (5409675619480925493505176181687272947564358070334299227462266283093728) (26710805897253633229672423134969817687426351495267558422001198439547165) := rfl
  have hInt19 : (235810255417340764850361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (26710805897253633229672423134969817687426351495267558422001198439547165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6298681961034391214494892073366905473872568479905970109984565114455049876144657761385826776565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4115585933041430399161 : Int) * (5409675619480925493505176181687272947564358070334299227462266283093728 : Int) * (6298681961034391214494892073366905473872568479905970109984565114455049876144657761385826776565 : Int) = (22263984881852882743137610646860413110354252263134014885547152132703718302502468977015562208 : Int) * 235810255417340764850361 * 26710805897253633229672423134969817687426351495267558422001198439547165 := rfl
  have hBridge23 : ((q11EdgeS004G037082P06LogY ^ 2) * q11EdgeS004G037082P06LogH2) = N3.frac (22263984881852882743137610646860413110354252263134014885547152132703718302502468977015562208) (6298681961034391214494892073366905473872568479905970109984565114455049876144657761385826776565) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6298681961034391214494892073366905473872568479905970109984565114455049876144657761385826776565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6298681961034391214494892073366905473872568479905970109984565114455049876144657761385826776565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6298681961034391214494892073366905473872568479905970109984565114455049876144657761385826776565 + (22263984881852882743137610646860413110354252263134014885547152132703718302502468977015562208 : Int) * 3) * (6298681961034391214494892073366905473872568479905970109984565114455049876144657761385826776565 : Int) = (2121824638559983287574768301769162237734543745565124051547068856951053677017388389438957821063 : Int) * 3 * 6298681961034391214494892073366905473872568479905970109984565114455049876144657761385826776565 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G037082P06LogY ^ 2) * q11EdgeS004G037082P06LogH2)) = N3.frac (2121824638559983287574768301769162237734543745565124051547068856951053677017388389438957821063) (6298681961034391214494892073366905473872568479905970109984565114455049876144657761385826776565) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6298681961034391214494892073366905473872568479905970109984565114455049876144657761385826776565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6298681961034391214494892073366905473872568479905970109984565114455049876144657761385826776565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2121824638559983287574768301769162237734543745565124051547068856951053677017388389438957821063 : Int) * 6298681961034391214494892073366905473872568479905970109984565114455049876144657761385826776565 = (2121824638559983287574768301769162237734543745565124051547068856951053677017388389438957821063 : Int) * 6298681961034391214494892073366905473872568479905970109984565114455049876144657761385826776565 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G037082P06LogY ^ 2) * q11EdgeS004G037082P06LogH2)) = q11EdgeS004G037082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G037082P06LogY ^ 2) 1 4 q11EdgeS004G037082P06LogH2 q11EdgeS004G037082P06LogH1 q11EdgeS004G037082P06LogH2_exact hBridge32
theorem q11EdgeS004G037082P06LogH0_exact : hsum (q11EdgeS004G037082P06LogY ^ 2) 0 6 = q11EdgeS004G037082P06LogH0 := by
  have hBridge1 : q11EdgeS004G037082P06LogY = N3.frac (-64152832619) (485602981269) := rfl
  have hInt2 : (485602981269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (485602981269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (235810255417340764850361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-64152832619 : Int) * (-64152832619 : Int) * (235810255417340764850361 : Int) = (4115585933041430399161 : Int) * 485602981269 * 485602981269 := rfl
  have hBridge6 : (q11EdgeS004G037082P06LogY * q11EdgeS004G037082P06LogY) = N3.frac (4115585933041430399161) (235810255417340764850361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P06LogY ^ 2) = (q11EdgeS004G037082P06LogY * q11EdgeS004G037082P06LogY) := pow_two q11EdgeS004G037082P06LogY
  have hBridge8 : (q11EdgeS004G037082P06LogY ^ 2) = N3.frac (4115585933041430399161) (235810255417340764850361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082P06LogH0 = N3.frac (1494026353658954787863847741585821942721554988455114927177549827295218801487376621076799345694618075254256922109918108) (1485293802024116603227064746817480767900365511933704061371865764707192579102392897861548477951158638408107439206589965) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G037082P06LogH1 = N3.frac (2121824638559983287574768301769162237734543745565124051547068856951053677017388389438957821063) (6298681961034391214494892073366905473872568479905970109984565114455049876144657761385826776565) := rfl
  have hInt19 : (235810255417340764850361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6298681961034391214494892073366905473872568479905970109984565114455049876144657761385826776565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1485293802024116603227064746817480767900365511933704061371865764707192579102392897861548477951158638408107439206589965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4115585933041430399161 : Int) * (2121824638559983287574768301769162237734543745565124051547068856951053677017388389438957821063 : Int) * (1485293802024116603227064746817480767900365511933704061371865764707192579102392897861548477951158638408107439206589965 : Int) = (8732551634838184636782994768341174821189476521410865805684062588026222384983723215250867743459436846149482903328143 : Int) * 235810255417340764850361 * 6298681961034391214494892073366905473872568479905970109984565114455049876144657761385826776565 := rfl
  have hBridge23 : ((q11EdgeS004G037082P06LogY ^ 2) * q11EdgeS004G037082P06LogH1) = N3.frac (8732551634838184636782994768341174821189476521410865805684062588026222384983723215250867743459436846149482903328143) (1485293802024116603227064746817480767900365511933704061371865764707192579102392897861548477951158638408107439206589965) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1485293802024116603227064746817480767900365511933704061371865764707192579102392897861548477951158638408107439206589965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1485293802024116603227064746817480767900365511933704061371865764707192579102392897861548477951158638408107439206589965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1485293802024116603227064746817480767900365511933704061371865764707192579102392897861548477951158638408107439206589965 + (8732551634838184636782994768341174821189476521410865805684062588026222384983723215250867743459436846149482903328143 : Int) * 1) * (1485293802024116603227064746817480767900365511933704061371865764707192579102392897861548477951158638408107439206589965 : Int) = (1494026353658954787863847741585821942721554988455114927177549827295218801487376621076799345694618075254256922109918108 : Int) * 1 * 1485293802024116603227064746817480767900365511933704061371865764707192579102392897861548477951158638408107439206589965 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G037082P06LogY ^ 2) * q11EdgeS004G037082P06LogH1)) = N3.frac (1494026353658954787863847741585821942721554988455114927177549827295218801487376621076799345694618075254256922109918108) (1485293802024116603227064746817480767900365511933704061371865764707192579102392897861548477951158638408107439206589965) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1485293802024116603227064746817480767900365511933704061371865764707192579102392897861548477951158638408107439206589965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1485293802024116603227064746817480767900365511933704061371865764707192579102392897861548477951158638408107439206589965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1494026353658954787863847741585821942721554988455114927177549827295218801487376621076799345694618075254256922109918108 : Int) * 1485293802024116603227064746817480767900365511933704061371865764707192579102392897861548477951158638408107439206589965 = (1494026353658954787863847741585821942721554988455114927177549827295218801487376621076799345694618075254256922109918108 : Int) * 1485293802024116603227064746817480767900365511933704061371865764707192579102392897861548477951158638408107439206589965 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G037082P06LogY ^ 2) * q11EdgeS004G037082P06LogH1)) = q11EdgeS004G037082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G037082P06LogY ^ 2) 0 5 q11EdgeS004G037082P06LogH1 q11EdgeS004G037082P06LogH0 q11EdgeS004G037082P06LogH1_exact hBridge32
theorem q11EdgeS004G037082P06LogP0_exact : (q11EdgeS004G037082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G037082P06LogP0 := by
  have hBridge1 : q11EdgeS004G037082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G037082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G037082P06LogP1_exact : (q11EdgeS004G037082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G037082P06LogP1 := by
  have hBridge1 : q11EdgeS004G037082P06LogP1 = N3.frac (4115585933041430399161) (235810255417340764850361) := rfl
  have hBridge2 : q11EdgeS004G037082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G037082P06LogY = N3.frac (-64152832619) (485602981269) := rfl
  have hInt4 : (485602981269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (485602981269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (235810255417340764850361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-64152832619 : Int) * (-64152832619 : Int) * (235810255417340764850361 : Int) = (4115585933041430399161 : Int) * 485602981269 * 485602981269 := rfl
  have hBridge8 : (q11EdgeS004G037082P06LogY * q11EdgeS004G037082P06LogY) = N3.frac (4115585933041430399161) (235810255417340764850361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082P06LogY ^ 2) = (q11EdgeS004G037082P06LogY * q11EdgeS004G037082P06LogY) := pow_two q11EdgeS004G037082P06LogY
  have hBridge10 : (q11EdgeS004G037082P06LogY ^ 2) = N3.frac (4115585933041430399161) (235810255417340764850361) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (235810255417340764850361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (235810255417340764850361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (4115585933041430399161 : Int) * (235810255417340764850361 : Int) = (4115585933041430399161 : Int) * 1 * 235810255417340764850361 := rfl
  have hBridge15 : (q11EdgeS004G037082P06LogP0 * (q11EdgeS004G037082P06LogY ^ 2)) = N3.frac (4115585933041430399161) (235810255417340764850361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (235810255417340764850361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (235810255417340764850361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4115585933041430399161 : Int) * 235810255417340764850361 = (4115585933041430399161 : Int) * 235810255417340764850361 := rfl
  have hBridge19 : (q11EdgeS004G037082P06LogP0 * (q11EdgeS004G037082P06LogY ^ 2)) = q11EdgeS004G037082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082P06LogY ^ 2) 0 q11EdgeS004G037082P06LogP0 q11EdgeS004G037082P06LogP1 q11EdgeS004G037082P06LogP0_exact hBridge19
theorem q11EdgeS004G037082P06LogP2_exact : (q11EdgeS004G037082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G037082P06LogP2 := by
  have hBridge1 : q11EdgeS004G037082P06LogP2 = N3.frac (16938047572248501224972889682400639789503921) (55606476559991489536690642509994315554721830321) := rfl
  have hBridge2 : q11EdgeS004G037082P06LogP1 = N3.frac (4115585933041430399161) (235810255417340764850361) := rfl
  have hBridge3 : q11EdgeS004G037082P06LogY = N3.frac (-64152832619) (485602981269) := rfl
  have hInt4 : (485602981269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (485602981269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (235810255417340764850361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-64152832619 : Int) * (-64152832619 : Int) * (235810255417340764850361 : Int) = (4115585933041430399161 : Int) * 485602981269 * 485602981269 := rfl
  have hBridge8 : (q11EdgeS004G037082P06LogY * q11EdgeS004G037082P06LogY) = N3.frac (4115585933041430399161) (235810255417340764850361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082P06LogY ^ 2) = (q11EdgeS004G037082P06LogY * q11EdgeS004G037082P06LogY) := pow_two q11EdgeS004G037082P06LogY
  have hBridge10 : (q11EdgeS004G037082P06LogY ^ 2) = N3.frac (4115585933041430399161) (235810255417340764850361) := hBridge9.trans hBridge8
  have hInt11 : (235810255417340764850361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (235810255417340764850361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (55606476559991489536690642509994315554721830321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4115585933041430399161 : Int) * (4115585933041430399161 : Int) * (55606476559991489536690642509994315554721830321 : Int) = (16938047572248501224972889682400639789503921 : Int) * 235810255417340764850361 * 235810255417340764850361 := rfl
  have hBridge15 : (q11EdgeS004G037082P06LogP1 * (q11EdgeS004G037082P06LogY ^ 2)) = N3.frac (16938047572248501224972889682400639789503921) (55606476559991489536690642509994315554721830321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (55606476559991489536690642509994315554721830321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (55606476559991489536690642509994315554721830321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16938047572248501224972889682400639789503921 : Int) * 55606476559991489536690642509994315554721830321 = (16938047572248501224972889682400639789503921 : Int) * 55606476559991489536690642509994315554721830321 := rfl
  have hBridge19 : (q11EdgeS004G037082P06LogP1 * (q11EdgeS004G037082P06LogY ^ 2)) = q11EdgeS004G037082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082P06LogY ^ 2) 1 q11EdgeS004G037082P06LogP1 q11EdgeS004G037082P06LogP2 q11EdgeS004G037082P06LogP1_exact hBridge19
theorem q11EdgeS004G037082P06LogP3_exact : (q11EdgeS004G037082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G037082P06LogP3 := by
  have hBridge1 : q11EdgeS004G037082P06LogP3 = N3.frac (69709990321532482893757955475283535068827895339144219465204610281) (13112577440469965403657371357167001410191118006767710498073315597595881) := rfl
  have hBridge2 : q11EdgeS004G037082P06LogP2 = N3.frac (16938047572248501224972889682400639789503921) (55606476559991489536690642509994315554721830321) := rfl
  have hBridge3 : q11EdgeS004G037082P06LogY = N3.frac (-64152832619) (485602981269) := rfl
  have hInt4 : (485602981269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (485602981269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (235810255417340764850361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-64152832619 : Int) * (-64152832619 : Int) * (235810255417340764850361 : Int) = (4115585933041430399161 : Int) * 485602981269 * 485602981269 := rfl
  have hBridge8 : (q11EdgeS004G037082P06LogY * q11EdgeS004G037082P06LogY) = N3.frac (4115585933041430399161) (235810255417340764850361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082P06LogY ^ 2) = (q11EdgeS004G037082P06LogY * q11EdgeS004G037082P06LogY) := pow_two q11EdgeS004G037082P06LogY
  have hBridge10 : (q11EdgeS004G037082P06LogY ^ 2) = N3.frac (4115585933041430399161) (235810255417340764850361) := hBridge9.trans hBridge8
  have hInt11 : (55606476559991489536690642509994315554721830321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (235810255417340764850361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13112577440469965403657371357167001410191118006767710498073315597595881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16938047572248501224972889682400639789503921 : Int) * (4115585933041430399161 : Int) * (13112577440469965403657371357167001410191118006767710498073315597595881 : Int) = (69709990321532482893757955475283535068827895339144219465204610281 : Int) * 55606476559991489536690642509994315554721830321 * 235810255417340764850361 := rfl
  have hBridge15 : (q11EdgeS004G037082P06LogP2 * (q11EdgeS004G037082P06LogY ^ 2)) = N3.frac (69709990321532482893757955475283535068827895339144219465204610281) (13112577440469965403657371357167001410191118006767710498073315597595881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13112577440469965403657371357167001410191118006767710498073315597595881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13112577440469965403657371357167001410191118006767710498073315597595881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (69709990321532482893757955475283535068827895339144219465204610281 : Int) * 13112577440469965403657371357167001410191118006767710498073315597595881 = (69709990321532482893757955475283535068827895339144219465204610281 : Int) * 13112577440469965403657371357167001410191118006767710498073315597595881 := rfl
  have hBridge19 : (q11EdgeS004G037082P06LogP2 * (q11EdgeS004G037082P06LogY ^ 2)) = q11EdgeS004G037082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082P06LogY ^ 2) 2 q11EdgeS004G037082P06LogP2 q11EdgeS004G037082P06LogP3 q11EdgeS004G037082P06LogP2_exact hBridge19
theorem q11EdgeS004G037082P06LogP4_exact : (q11EdgeS004G037082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G037082P06LogP4 := by
  have hBridge1 : q11EdgeS004G037082P06LogP4 = N3.frac (286897455559753346324643912560433042566440535183330895201573153519819990127479274374241) (3092080235416882959842947017834662687173806344681112599446968328914297211925559264680314963041) := rfl
  have hBridge2 : q11EdgeS004G037082P06LogP3 = N3.frac (69709990321532482893757955475283535068827895339144219465204610281) (13112577440469965403657371357167001410191118006767710498073315597595881) := rfl
  have hBridge3 : q11EdgeS004G037082P06LogY = N3.frac (-64152832619) (485602981269) := rfl
  have hInt4 : (485602981269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (485602981269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (235810255417340764850361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-64152832619 : Int) * (-64152832619 : Int) * (235810255417340764850361 : Int) = (4115585933041430399161 : Int) * 485602981269 * 485602981269 := rfl
  have hBridge8 : (q11EdgeS004G037082P06LogY * q11EdgeS004G037082P06LogY) = N3.frac (4115585933041430399161) (235810255417340764850361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082P06LogY ^ 2) = (q11EdgeS004G037082P06LogY * q11EdgeS004G037082P06LogY) := pow_two q11EdgeS004G037082P06LogY
  have hBridge10 : (q11EdgeS004G037082P06LogY ^ 2) = N3.frac (4115585933041430399161) (235810255417340764850361) := hBridge9.trans hBridge8
  have hInt11 : (13112577440469965403657371357167001410191118006767710498073315597595881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (235810255417340764850361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3092080235416882959842947017834662687173806344681112599446968328914297211925559264680314963041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (69709990321532482893757955475283535068827895339144219465204610281 : Int) * (4115585933041430399161 : Int) * (3092080235416882959842947017834662687173806344681112599446968328914297211925559264680314963041 : Int) = (286897455559753346324643912560433042566440535183330895201573153519819990127479274374241 : Int) * 13112577440469965403657371357167001410191118006767710498073315597595881 * 235810255417340764850361 := rfl
  have hBridge15 : (q11EdgeS004G037082P06LogP3 * (q11EdgeS004G037082P06LogY ^ 2)) = N3.frac (286897455559753346324643912560433042566440535183330895201573153519819990127479274374241) (3092080235416882959842947017834662687173806344681112599446968328914297211925559264680314963041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3092080235416882959842947017834662687173806344681112599446968328914297211925559264680314963041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3092080235416882959842947017834662687173806344681112599446968328914297211925559264680314963041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (286897455559753346324643912560433042566440535183330895201573153519819990127479274374241 : Int) * 3092080235416882959842947017834662687173806344681112599446968328914297211925559264680314963041 = (286897455559753346324643912560433042566440535183330895201573153519819990127479274374241 : Int) * 3092080235416882959842947017834662687173806344681112599446968328914297211925559264680314963041 := rfl
  have hBridge19 : (q11EdgeS004G037082P06LogP3 * (q11EdgeS004G037082P06LogY ^ 2)) = q11EdgeS004G037082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082P06LogY ^ 2) 3 q11EdgeS004G037082P06LogP3 q11EdgeS004G037082P06LogP4 q11EdgeS004G037082P06LogP3_exact hBridge19
theorem q11EdgeS004G037082P06LogP5_exact : (q11EdgeS004G037082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G037082P06LogP5 := by
  have hBridge1 : q11EdgeS004G037082P06LogP5 = N3.frac (1180751132327099789185497577592735711963400406970049543611507533398365223366320252679522182763932443126411801) (729144230084566332493286330255854195151088524040181993764370466310803629741174695313851070994205149763980015610507801) := rfl
  have hBridge2 : q11EdgeS004G037082P06LogP4 = N3.frac (286897455559753346324643912560433042566440535183330895201573153519819990127479274374241) (3092080235416882959842947017834662687173806344681112599446968328914297211925559264680314963041) := rfl
  have hBridge3 : q11EdgeS004G037082P06LogY = N3.frac (-64152832619) (485602981269) := rfl
  have hInt4 : (485602981269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (485602981269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (235810255417340764850361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-64152832619 : Int) * (-64152832619 : Int) * (235810255417340764850361 : Int) = (4115585933041430399161 : Int) * 485602981269 * 485602981269 := rfl
  have hBridge8 : (q11EdgeS004G037082P06LogY * q11EdgeS004G037082P06LogY) = N3.frac (4115585933041430399161) (235810255417340764850361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082P06LogY ^ 2) = (q11EdgeS004G037082P06LogY * q11EdgeS004G037082P06LogY) := pow_two q11EdgeS004G037082P06LogY
  have hBridge10 : (q11EdgeS004G037082P06LogY ^ 2) = N3.frac (4115585933041430399161) (235810255417340764850361) := hBridge9.trans hBridge8
  have hInt11 : (3092080235416882959842947017834662687173806344681112599446968328914297211925559264680314963041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (235810255417340764850361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (729144230084566332493286330255854195151088524040181993764370466310803629741174695313851070994205149763980015610507801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (286897455559753346324643912560433042566440535183330895201573153519819990127479274374241 : Int) * (4115585933041430399161 : Int) * (729144230084566332493286330255854195151088524040181993764370466310803629741174695313851070994205149763980015610507801 : Int) = (1180751132327099789185497577592735711963400406970049543611507533398365223366320252679522182763932443126411801 : Int) * 3092080235416882959842947017834662687173806344681112599446968328914297211925559264680314963041 * 235810255417340764850361 := rfl
  have hBridge15 : (q11EdgeS004G037082P06LogP4 * (q11EdgeS004G037082P06LogY ^ 2)) = N3.frac (1180751132327099789185497577592735711963400406970049543611507533398365223366320252679522182763932443126411801) (729144230084566332493286330255854195151088524040181993764370466310803629741174695313851070994205149763980015610507801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (729144230084566332493286330255854195151088524040181993764370466310803629741174695313851070994205149763980015610507801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (729144230084566332493286330255854195151088524040181993764370466310803629741174695313851070994205149763980015610507801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1180751132327099789185497577592735711963400406970049543611507533398365223366320252679522182763932443126411801 : Int) * 729144230084566332493286330255854195151088524040181993764370466310803629741174695313851070994205149763980015610507801 = (1180751132327099789185497577592735711963400406970049543611507533398365223366320252679522182763932443126411801 : Int) * 729144230084566332493286330255854195151088524040181993764370466310803629741174695313851070994205149763980015610507801 := rfl
  have hBridge19 : (q11EdgeS004G037082P06LogP4 * (q11EdgeS004G037082P06LogY ^ 2)) = q11EdgeS004G037082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082P06LogY ^ 2) 4 q11EdgeS004G037082P06LogP4 q11EdgeS004G037082P06LogP5 q11EdgeS004G037082P06LogP4_exact hBridge19
theorem q11EdgeS004G037082P06LogP6_exact : (q11EdgeS004G037082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G037082P06LogP6 := by
  have hBridge1 : q11EdgeS004G037082P06LogP6 = N3.frac (4859482750628152437781213833029673214855376135813034255884229420541610233104483347929774624736966406536046664313560504697090898961) (171939687132321869099377149776015246006455910741147755493421317943218319972842871294182781073251500720878844652954949987368317151866988166161) := rfl
  have hBridge2 : q11EdgeS004G037082P06LogP5 = N3.frac (1180751132327099789185497577592735711963400406970049543611507533398365223366320252679522182763932443126411801) (729144230084566332493286330255854195151088524040181993764370466310803629741174695313851070994205149763980015610507801) := rfl
  have hBridge3 : q11EdgeS004G037082P06LogY = N3.frac (-64152832619) (485602981269) := rfl
  have hInt4 : (485602981269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (485602981269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (235810255417340764850361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-64152832619 : Int) * (-64152832619 : Int) * (235810255417340764850361 : Int) = (4115585933041430399161 : Int) * 485602981269 * 485602981269 := rfl
  have hBridge8 : (q11EdgeS004G037082P06LogY * q11EdgeS004G037082P06LogY) = N3.frac (4115585933041430399161) (235810255417340764850361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082P06LogY ^ 2) = (q11EdgeS004G037082P06LogY * q11EdgeS004G037082P06LogY) := pow_two q11EdgeS004G037082P06LogY
  have hBridge10 : (q11EdgeS004G037082P06LogY ^ 2) = N3.frac (4115585933041430399161) (235810255417340764850361) := hBridge9.trans hBridge8
  have hInt11 : (729144230084566332493286330255854195151088524040181993764370466310803629741174695313851070994205149763980015610507801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (235810255417340764850361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (171939687132321869099377149776015246006455910741147755493421317943218319972842871294182781073251500720878844652954949987368317151866988166161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1180751132327099789185497577592735711963400406970049543611507533398365223366320252679522182763932443126411801 : Int) * (4115585933041430399161 : Int) * (171939687132321869099377149776015246006455910741147755493421317943218319972842871294182781073251500720878844652954949987368317151866988166161 : Int) = (4859482750628152437781213833029673214855376135813034255884229420541610233104483347929774624736966406536046664313560504697090898961 : Int) * 729144230084566332493286330255854195151088524040181993764370466310803629741174695313851070994205149763980015610507801 * 235810255417340764850361 := rfl
  have hBridge15 : (q11EdgeS004G037082P06LogP5 * (q11EdgeS004G037082P06LogY ^ 2)) = N3.frac (4859482750628152437781213833029673214855376135813034255884229420541610233104483347929774624736966406536046664313560504697090898961) (171939687132321869099377149776015246006455910741147755493421317943218319972842871294182781073251500720878844652954949987368317151866988166161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (171939687132321869099377149776015246006455910741147755493421317943218319972842871294182781073251500720878844652954949987368317151866988166161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (171939687132321869099377149776015246006455910741147755493421317943218319972842871294182781073251500720878844652954949987368317151866988166161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4859482750628152437781213833029673214855376135813034255884229420541610233104483347929774624736966406536046664313560504697090898961 : Int) * 171939687132321869099377149776015246006455910741147755493421317943218319972842871294182781073251500720878844652954949987368317151866988166161 = (4859482750628152437781213833029673214855376135813034255884229420541610233104483347929774624736966406536046664313560504697090898961 : Int) * 171939687132321869099377149776015246006455910741147755493421317943218319972842871294182781073251500720878844652954949987368317151866988166161 := rfl
  have hBridge19 : (q11EdgeS004G037082P06LogP5 * (q11EdgeS004G037082P06LogY ^ 2)) = q11EdgeS004G037082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082P06LogY ^ 2) 5 q11EdgeS004G037082P06LogP5 q11EdgeS004G037082P06LogP6 q11EdgeS004G037082P06LogP5_exact hBridge19
def q11EdgeS004G037082P06LogPositive : QI := ⟨((234951602237 : Rat) / 549755813888), ((469903204493 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G037082P06LogPositive_exact : logPos q11EdgeS004G037082P06LogArgument q11EdgeS004G037082P06LogK = q11EdgeS004G037082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G037082P06LogArgument q11EdgeS004G037082P06LogK q11EdgeS004G037082P06LogDown q11EdgeS004G037082P06LogUp q11EdgeS004G037082P06LogY q11EdgeS004G037082P06LogH0 q11EdgeS004G037082P06LogP6 q11EdgeS004G037082P06LogPositive
    q11EdgeS004G037082P06LogDown_exact q11EdgeS004G037082P06LogUp_exact q11EdgeS004G037082P06LogY_exact q11EdgeS004G037082P06LogH0_exact q11EdgeS004G037082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G037082P06LogDown = N3.frac (210725074325) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G037082P06LogUp = N3.frac (842900297301) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G037082P06LogY = N3.frac (-64152832619) (485602981269) := rfl
  have hBridge7 : q11EdgeS004G037082P06LogH0 = N3.frac (1494026353658954787863847741585821942721554988455114927177549827295218801487376621076799345694618075254256922109918108) (1485293802024116603227064746817480767900365511933704061371865764707192579102392897861548477951158638408107439206589965) := rfl
  have hBridge8 : q11EdgeS004G037082P06LogP6 = N3.frac (4859482750628152437781213833029673214855376135813034255884229420541610233104483347929774624736966406536046664313560504697090898961) (171939687132321869099377149776015246006455910741147755493421317943218319972842871294182781073251500720878844652954949987368317151866988166161) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (210725074325 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 210725074324 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G037082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (485602981269 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 485602981268 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-64152832619 : Int) * 1 < (0 : Int) * 485602981269 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64152832618 rfl
  have hBridge16 : q11EdgeS004G037082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G037082P06LogY) = N3.frac (64152832619) (485602981269) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-64152832619) (485602981269))
  have hInt18 : (485602981269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1485293802024116603227064746817480767900365511933704061371865764707192579102392897861548477951158638408107439206589965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (721263098323278889163144227202659340696488930149796089284151357382689199259435099213340155693851947783739740778777262995258365585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-64152832619 : Int) * (1494026353658954787863847741585821942721554988455114927177549827295218801487376621076799345694618075254256922109918108 : Int) * (721263098323278889163144227202659340696488930149796089284151357382689199259435099213340155693851947783739740778777262995258365585 : Int) = (-95846022594657824716318076727256400714953322497765465317629728165002529270801460613353695968595551670918290191339696702321164852 : Int) * 485602981269 * 1485293802024116603227064746817480767900365511933704061371865764707192579102392897861548477951158638408107439206589965 := rfl
  have hBridge22 : (q11EdgeS004G037082P06LogY * q11EdgeS004G037082P06LogH0) = N3.frac (-95846022594657824716318076727256400714953322497765465317629728165002529270801460613353695968595551670918290191339696702321164852) (721263098323278889163144227202659340696488930149796089284151357382689199259435099213340155693851947783739740778777262995258365585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (721263098323278889163144227202659340696488930149796089284151357382689199259435099213340155693851947783739740778777262995258365585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (721263098323278889163144227202659340696488930149796089284151357382689199259435099213340155693851947783739740778777262995258365585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-95846022594657824716318076727256400714953322497765465317629728165002529270801460613353695968595551670918290191339696702321164852 : Int) * (721263098323278889163144227202659340696488930149796089284151357382689199259435099213340155693851947783739740778777262995258365585 : Int) = (-191692045189315649432636153454512801429906644995530930635259456330005058541602921226707391937191103341836580382679393404642329704 : Int) * 1 * 721263098323278889163144227202659340696488930149796089284151357382689199259435099213340155693851947783739740778777262995258365585 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G037082P06LogY * q11EdgeS004G037082P06LogH0)) = N3.frac (-191692045189315649432636153454512801429906644995530930635259456330005058541602921226707391937191103341836580382679393404642329704) (721263098323278889163144227202659340696488930149796089284151357382689199259435099213340155693851947783739740778777262995258365585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (485602981269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (171939687132321869099377149776015246006455910741147755493421317943218319972842871294182781073251500720878844652954949987368317151866988166161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (83494424669914616924743911962248939051931436676707909418433264109905939439350065417749218826176476221487069597227243384216848700502116482831724742638309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (64152832619 : Int) * (4859482750628152437781213833029673214855376135813034255884229420541610233104483347929774624736966406536046664313560504697090898961 : Int) * (83494424669914616924743911962248939051931436676707909418433264109905939439350065417749218826176476221487069597227243384216848700502116482831724742638309 : Int) = (311749583515965580450195022773000039412884569533100598096254185857801281609089492958211571667144142780332909245681127589761635737273274008859 : Int) * 485602981269 * 171939687132321869099377149776015246006455910741147755493421317943218319972842871294182781073251500720878844652954949987368317151866988166161 := rfl
  have hBridge32 : ((-q11EdgeS004G037082P06LogY) * q11EdgeS004G037082P06LogP6) = N3.frac (311749583515965580450195022773000039412884569533100598096254185857801281609089492958211571667144142780332909245681127589761635737273274008859) (83494424669914616924743911962248939051931436676707909418433264109905939439350065417749218826176476221487069597227243384216848700502116482831724742638309) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (485602981269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (485602981269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (235810255417340764850361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-64152832619 : Int) * (-64152832619 : Int) * (235810255417340764850361 : Int) = (4115585933041430399161 : Int) * 485602981269 * 485602981269 := rfl
  have hBridge37 : (q11EdgeS004G037082P06LogY * q11EdgeS004G037082P06LogY) = N3.frac (4115585933041430399161) (235810255417340764850361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G037082P06LogY ^ 2) = (q11EdgeS004G037082P06LogY * q11EdgeS004G037082P06LogY) := pow_two q11EdgeS004G037082P06LogY
  have hBridge39 : (q11EdgeS004G037082P06LogY ^ 2) = N3.frac (4115585933041430399161) (235810255417340764850361) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (235810255417340764850361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (235810255417340764850361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 235810255417340764850361 - (4115585933041430399161 : Int) * 1) * (235810255417340764850361 : Int) = (231694669484299334451200 : Int) * 1 * 235810255417340764850361 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G037082P06LogY ^ 2)) = N3.frac (231694669484299334451200) (235810255417340764850361) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (83494424669914616924743911962248939051931436676707909418433264109905939439350065417749218826176476221487069597227243384216848700502116482831724742638309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (235810255417340764850361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (82037200177914772435290056324821886132580577231486218747667865743064140077620827471942733239689520043905130481543642737802086609141184619245892062412800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (231694669484299334451200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (311749583515965580450195022773000039412884569533100598096254185857801281609089492958211571667144142780332909245681127589761635737273274008859 : Int) * 235810255417340764850361 * (82037200177914772435290056324821886132580577231486218747667865743064140077620827471942733239689520043905130481543642737802086609141184619245892062412800 : Int) = (311749583515965580450195022773000039412884569533100598096254185857801281609089492958211571667144142780332909245681127589761635737273274008859 : Int) * 83494424669914616924743911962248939051931436676707909418433264109905939439350065417749218826176476221487069597227243384216848700502116482831724742638309 * (231694669484299334451200 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G037082P06LogY) * q11EdgeS004G037082P06LogP6) / ((1 : Rat) - (q11EdgeS004G037082P06LogY ^ 2))) = N3.frac (311749583515965580450195022773000039412884569533100598096254185857801281609089492958211571667144142780332909245681127589761635737273274008859) (82037200177914772435290056324821886132580577231486218747667865743064140077620827471942733239689520043905130481543642737802086609141184619245892062412800) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (82037200177914772435290056324821886132580577231486218747667865743064140077620827471942733239689520043905130481543642737802086609141184619245892062412800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (41018600088957386217645028162410943066290288615743109373833932871532070038810413735971366619844760021952565240771821368901043304570592309622946031206400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (311749583515965580450195022773000039412884569533100598096254185857801281609089492958211571667144142780332909245681127589761635737273274008859 : Int) * (41018600088957386217645028162410943066290288615743109373833932871532070038810413735971366619844760021952565240771821368901043304570592309622946031206400 : Int) = (311749583515965580450195022773000039412884569533100598096254185857801281609089492958211571667144142780332909245681127589761635737273274008859 : Int) * 1 * 82037200177914772435290056324821886132580577231486218747667865743064140077620827471942733239689520043905130481543642737802086609141184619245892062412800 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G037082P06LogY) * q11EdgeS004G037082P06LogP6) / ((1 : Rat) - (q11EdgeS004G037082P06LogY ^ 2)))) = N3.frac (311749583515965580450195022773000039412884569533100598096254185857801281609089492958211571667144142780332909245681127589761635737273274008859) (41018600088957386217645028162410943066290288615743109373833932871532070038810413735971366619844760021952565240771821368901043304570592309622946031206400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS004G037082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G037082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS004G037082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G037082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((842900297301 : Int) * 274877906944 - (210725074325 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS004G037082P06LogUp - q11EdgeS004G037082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (842900297300 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (210725074325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (842900297300 : Int) = (1 : Int) * 1099511627776 * (210725074325 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G037082P06LogUp - q11EdgeS004G037082P06LogDown) / q11EdgeS004G037082P06LogDown) = N3.frac (1) (842900297300) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (721263098323278889163144227202659340696488930149796089284151357382689199259435099213340155693851947783739740778777262995258365585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (41018600088957386217645028162410943066290288615743109373833932871532070038810413735971366619844760021952565240771821368901043304570592309622946031206400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (451204600978531248394095309786520373729193174773174203112173261586852770426914551095685032818292360241478217648490035057911476350276515405852406343270400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-191692045189315649432636153454512801429906644995530930635259456330005058541602921226707391937191103341836580382679393404642329704 : Int) * 41018600088957386217645028162410943066290288615743109373833932871532070038810413735971366619844760021952565240771821368901043304570592309622946031206400 - (311749583515965580450195022773000039412884569533100598096254185857801281609089492958211571667144142780332909245681127589761635737273274008859 : Int) * 721263098323278889163144227202659340696488930149796089284151357382689199259435099213340155693851947783739740778777262995258365585) * (451204600978531248394095309786520373729193174773174203112173261586852770426914551095685032818292360241478217648490035057911476350276515405852406343270400 : Int) = (-119917867646280471837467528148199278093267366786286225005866425574117833728888077381903089718944628941356250836337600868143392203866158265991644019898409 : Int) * 721263098323278889163144227202659340696488930149796089284151357382689199259435099213340155693851947783739740778777262995258365585 * 41018600088957386217645028162410943066290288615743109373833932871532070038810413735971366619844760021952565240771821368901043304570592309622946031206400 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G037082P06LogY * q11EdgeS004G037082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G037082P06LogY) * q11EdgeS004G037082P06LogP6) / ((1 : Rat) - (q11EdgeS004G037082P06LogY ^ 2))))) = N3.frac (-119917867646280471837467528148199278093267366786286225005866425574117833728888077381903089718944628941356250836337600868143392203866158265991644019898409) (451204600978531248394095309786520373729193174773174203112173261586852770426914551095685032818292360241478217648490035057911476350276515405852406343270400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G037082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (451204600978531248394095309786520373729193174773174203112173261586852770426914551095685032818292360241478217648490035057911476350276515405852406343270400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (8606044787951111762887865253191382860740531440223201811068978530633025558985034009851170212140891270474972107858467770727376486783533390156791808000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-119917867646280471837467528148199278093267366786286225005866425574117833728888077381903089718944628941356250836337600868143392203866158265991644019898409 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 451204600978531248394095309786520373729193174773174203112173261586852770426914551095685032818292360241478217648490035057911476350276515405852406343270400) * (8606044787951111762887865253191382860740531440223201811068978530633025558985034009851170212140891270474972107858467770727376486783533390156791808000000000000000000000 : Int) = (3678003871491691654855286890750669547345554063159068373569741865522379884458150763835129479315856648456249426863121940784425871683275599413916935455172991561671402811 : Int) * 451204600978531248394095309786520373729193174773174203112173261586852770426914551095685032818292360241478217648490035057911476350276515405852406343270400 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G037082P06LogY * q11EdgeS004G037082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G037082P06LogY) * q11EdgeS004G037082P06LogP6) / ((1 : Rat) - (q11EdgeS004G037082P06LogY ^ 2))))) + ((q11EdgeS004G037082P06LogK : Rat) * L2.lo)) = N3.frac (3678003871491691654855286890750669547345554063159068373569741865522379884458150763835129479315856648456249426863121940784425871683275599413916935455172991561671402811) (8606044787951111762887865253191382860740531440223201811068978530633025558985034009851170212140891270474972107858467770727376486783533390156791808000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (721263098323278889163144227202659340696488930149796089284151357382689199259435099213340155693851947783739740778777262995258365585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (41018600088957386217645028162410943066290288615743109373833932871532070038810413735971366619844760021952565240771821368901043304570592309622946031206400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (451204600978531248394095309786520373729193174773174203112173261586852770426914551095685032818292360241478217648490035057911476350276515405852406343270400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-191692045189315649432636153454512801429906644995530930635259456330005058541602921226707391937191103341836580382679393404642329704 : Int) * 41018600088957386217645028162410943066290288615743109373833932871532070038810413735971366619844760021952565240771821368901043304570592309622946031206400 + (311749583515965580450195022773000039412884569533100598096254185857801281609089492958211571667144142780332909245681127589761635737273274008859 : Int) * 721263098323278889163144227202659340696488930149796089284151357382689199259435099213340155693851947783739740778777262995258365585) * (451204600978531248394095309786520373729193174773174203112173261586852770426914551095685032818292360241478217648490035057911476350276515405852406343270400 : Int) = (-119917867639421981000116285378294987592261365919202764476138212416000241640016449186503120873863974364679079695170276864738407396891402279771631991703511 : Int) * 721263098323278889163144227202659340696488930149796089284151357382689199259435099213340155693851947783739740778777262995258365585 * 41018600088957386217645028162410943066290288615743109373833932871532070038810413735971366619844760021952565240771821368901043304570592309622946031206400 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G037082P06LogY * q11EdgeS004G037082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G037082P06LogY) * q11EdgeS004G037082P06LogP6) / ((1 : Rat) - (q11EdgeS004G037082P06LogY ^ 2))))) = N3.frac (-119917867639421981000116285378294987592261365919202764476138212416000241640016449186503120873863974364679079695170276864738407396891402279771631991703511) (451204600978531248394095309786520373729193174773174203112173261586852770426914551095685032818292360241478217648490035057911476350276515405852406343270400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (451204600978531248394095309786520373729193174773174203112173261586852770426914551095685032818292360241478217648490035057911476350276515405852406343270400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (842900297300 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (451204600978531248394095309786520373729193174773174203112173261586852770426914551095685032818292360241478217648490035057911476350276515405852406343270400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-119917867639421981000116285378294987592261365919202764476138212416000241640016449186503120873863974364679079695170276864738407396891402279771631991703511 : Int) * 842900297300 + (1 : Int) * 451204600978531248394095309786520373729193174773174203112173261586852770426914551095685032818292360241478217648490035057911476350276515405852406343270400) * (451204600978531248394095309786520373729193174773174203112173261586852770426914551095685032818292360241478217648490035057911476350276515405852406343270400 : Int) = (-119917867638886680914894057460599252180178814772463249410157259649391016644567093837904746911591930172794450305039584574082728166704575441704651853973463 : Int) * 451204600978531248394095309786520373729193174773174203112173261586852770426914551095685032818292360241478217648490035057911476350276515405852406343270400 * 842900297300 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G037082P06LogY * q11EdgeS004G037082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G037082P06LogY) * q11EdgeS004G037082P06LogP6) / ((1 : Rat) - (q11EdgeS004G037082P06LogY ^ 2))))) + ((q11EdgeS004G037082P06LogUp - q11EdgeS004G037082P06LogDown) / q11EdgeS004G037082P06LogDown)) = N3.frac (-119917867638886680914894057460599252180178814772463249410157259649391016644567093837904746911591930172794450305039584574082728166704575441704651853973463) (451204600978531248394095309786520373729193174773174203112173261586852770426914551095685032818292360241478217648490035057911476350276515405852406343270400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G037082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (451204600978531248394095309786520373729193174773174203112173261586852770426914551095685032818292360241478217648490035057911476350276515405852406343270400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (8606044787951111762887865253191382860740531440223201811068978530633025558985034009851170212140891270474972107858467770727376486783533390156791808000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-119917867638886680914894057460599252180178814772463249410157259649391016644567093837904746911591930172794450305039584574082728166704575441704651853973463 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 451204600978531248394095309786520373729193174773174203112173261586852770426914551095685032818292360241478217648490035057911476350276515405852406343270400) * (8606044787951111762887865253191382860740531440223201811068978530633025558985034009851170212140891270474972107858467770727376486783533390156791808000000000000000000000 : Int) = (3678003871632717024938612759139390196330132144740365217469246700641627154802563697291268005808540313153085623078108906999600398943294384115167081220004963977707100869 : Int) * 451204600978531248394095309786520373729193174773174203112173261586852770426914551095685032818292360241478217648490035057911476350276515405852406343270400 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G037082P06LogY * q11EdgeS004G037082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G037082P06LogY) * q11EdgeS004G037082P06LogP6) / ((1 : Rat) - (q11EdgeS004G037082P06LogY ^ 2))))) + ((q11EdgeS004G037082P06LogUp - q11EdgeS004G037082P06LogDown) / q11EdgeS004G037082P06LogDown)) + ((q11EdgeS004G037082P06LogK : Rat) * L2.hi)) = N3.frac (3678003871632717024938612759139390196330132144740365217469246700641627154802563697291268005808540313153085623078108906999600398943294384115167081220004963977707100869) (8606044787951111762887865253191382860740531440223201811068978530633025558985034009851170212140891270474972107858467770727376486783533390156791808000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (8606044787951111762887865253191382860740531440223201811068978530633025558985034009851170212140891270474972107858467770727376486783533390156791808000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (469903204474 : Int) * 8606044787951111762887865253191382860740531440223201811068978530633025558985034009851170212140891270474972107858467770727376486783533390156791808000000000000000000000 ≤ (3678003871491691654855286890750669547345554063159068373569741865522379884458150763835129479315856648456249426863121940784425871683275599413916935455172991561671402811 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5266570457888512164992391098406235526009071413634399422280117417007565858242399790481678425400147351673903536619027505463610216164561415898634439644836395951992078336 rfl
  have hInt115 : (3678003871491691654855286890750669547345554063159068373569741865522379884458150763835129479315856648456249426863121940784425871683275599413916935455172991561671402811 : Int) * 1099511627776 < ((469903204474 : Int)+1) * 8606044787951111762887865253191382860740531440223201811068978530633025558985034009851170212140891270474972107858467770727376486783533390156791808000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3339474330062599597895474154785147334731460026588802388788861113625459700742634219369491786740743918801068571239440265263766270618971974258157368355163604048007921663 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G037082P06LogY * q11EdgeS004G037082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G037082P06LogY) * q11EdgeS004G037082P06LogP6) / ((1 : Rat) - (q11EdgeS004G037082P06LogY ^ 2))))) + ((q11EdgeS004G037082P06LogK : Rat) * L2.lo))) = N3.frac (469903204474) 1099511627776 := root129_rdn_cert (469903204474 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (8606044787951111762887865253191382860740531440223201811068978530633025558985034009851170212140891270474972107858467770727376486783533390156791808000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((469903204493 : Int)-1) * 8606044787951111762887865253191382860740531440223201811068978530633025558985034009851170212140891270474972107858467770727376486783533390156791808000000000000000000000 < (3678003871632717024938612759139390196330132144740365217469246700641627154802563697291268005808540313153085623078108906999600398943294384115167081220004963977707100869 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5416798492798938740941799624137912032702522402612703445384561149843302407977828376477330932327456140700854865037069971965372625269794025124056381928978252628014137343 rfl
  have hInt119 : (3678003871632717024938612759139390196330132144740365217469246700641627154802563697291268005808540313153085623078108906999600398943294384115167081220004963977707100869 : Int) * 1099511627776 ≤ (469903204493 : Int) * 8606044787951111762887865253191382860740531440223201811068978530633025558985034009851170212140891270474972107858467770727376486783533390156791808000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3189246295152173021946065629053470828038009037610498365684417380789723151007205633373839279813435129774117242821397798762003861513739365032735426071021747371985862656 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G037082P06LogY * q11EdgeS004G037082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G037082P06LogY) * q11EdgeS004G037082P06LogP6) / ((1 : Rat) - (q11EdgeS004G037082P06LogY ^ 2))))) + ((q11EdgeS004G037082P06LogUp - q11EdgeS004G037082P06LogDown) / q11EdgeS004G037082P06LogDown)) + ((q11EdgeS004G037082P06LogK : Rat) * L2.hi))) = N3.frac (469903204493) 1099511627776 := root129_rup_cert (469903204493 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G037082P06LogPositive.lo = N3.frac (234951602237) (549755813888) := rfl
  have hBridge122 : q11EdgeS004G037082P06LogPositive.hi = N3.frac (469903204493) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (469903204474 : Int) * 549755813888 = (234951602237 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G037082P06LogY * q11EdgeS004G037082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G037082P06LogY) * q11EdgeS004G037082P06LogP6) / ((1 : Rat) - (q11EdgeS004G037082P06LogY ^ 2))))) + ((q11EdgeS004G037082P06LogK : Rat) * L2.lo))) = q11EdgeS004G037082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (469903204493 : Int) * 1099511627776 = (469903204493 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G037082P06LogY * q11EdgeS004G037082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G037082P06LogY) * q11EdgeS004G037082P06LogP6) / ((1 : Rat) - (q11EdgeS004G037082P06LogY ^ 2))))) + ((q11EdgeS004G037082P06LogUp - q11EdgeS004G037082P06LogDown) / q11EdgeS004G037082P06LogDown)) + ((q11EdgeS004G037082P06LogK : Rat) * L2.hi))) = q11EdgeS004G037082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G037082P06LogValue : QI := ⟨((234951602237 : Rat) / 549755813888), ((469903204493 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G037082P06LogValue_exact : logI q11EdgeS004G037082P06LogArgument = q11EdgeS004G037082P06LogValue := by
  refine q11LogI082_exact q11EdgeS004G037082P06LogArgument q11EdgeS004G037082P06LogK q11EdgeS004G037082P06LogPositive q11EdgeS004G037082P06LogValue q11EdgeS004G037082P06LogK_exact q11EdgeS004G037082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G037082P06LogArgument = N3.frac (74082641574206065993987073046326043134711841) (48318126169862809623498142125536946025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (48318126169862809623498142125536946025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48318126169862809623498142125536946024999999 rfl
  have hInt7 : (0 : Int) * 48318126169862809623498142125536946025000000 < (74082641574206065993987073046326043134711841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74082641574206065993987073046326043134711840 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G037082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G037082P06LogPositive.lo = N3.frac (234951602237) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G037082P06LogPositive.hi = N3.frac (469903204493) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G037082P06LogValue.lo = N3.frac (234951602237) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G037082P06LogValue.hi = N3.frac (469903204493) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (234951602237 : Int) * 549755813888 = (234951602237 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G037082P06LogPositive.lo = q11EdgeS004G037082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (469903204493 : Int) * 1099511627776 = (469903204493 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G037082P06LogPositive.hi = q11EdgeS004G037082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G037082P06AtanMagnitude : Rat := ((1595939022369349458907 : Rat) / 2384194466950000000000)
def q11EdgeS004G037082P06AtanReduced : Rat := ((1595939022369349458907 : Rat) / 2384194466950000000000)
def q11EdgeS004G037082P06AtanRatio : Rat := ((-768827311372602164372 : Rat) / 14324594934908048376721)
def q11EdgeS004G037082P06AtanDown : Rat := ((-59012807863 : Rat) / 1099511627776)
def q11EdgeS004G037082P06AtanUp : Rat := ((-29506403931 : Rat) / 549755813888)
def q11EdgeS004G037082P06AtanIndex : Nat := 3
theorem q11EdgeS004G037082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G037082P06AtanArgument = q11EdgeS004G037082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS004G037082P06AtanArgument = N3.frac (1595939022369349458907) (2384194466950000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2384194466950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2384194466949999999999 rfl
  have hInt5 : (0 : Int) * 2384194466950000000000 ≤ (1595939022369349458907 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1595939022369349458907 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G037082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G037082P06AtanMagnitude = N3.frac (1595939022369349458907) (2384194466950000000000) := rfl
  have hInt8 : (2384194466950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2384194466950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1595939022369349458907 : Int) * 2384194466950000000000 = (1595939022369349458907 : Int) * 2384194466950000000000 := rfl
  have hBridge11 : q11EdgeS004G037082P06AtanArgument = q11EdgeS004G037082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G037082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS004G037082P06AtanMagnitude = q11EdgeS004G037082P06AtanReduced := by
  have hBridge1 : q11EdgeS004G037082P06AtanMagnitude = N3.frac (1595939022369349458907) (2384194466950000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (2384194466950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2384194466949999999999 rfl
  have hInt4 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt5 : (1595939022369349458907 : Int) * 1 ≤ (1 : Int) * 2384194466950000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 788255444580650541093 rfl
  have hBridge6 : q11EdgeS004G037082P06AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G037082P06AtanReduced = N3.frac (1595939022369349458907) (2384194466950000000000) := rfl
  have hInt8 : (2384194466950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2384194466950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1595939022369349458907 : Int) * 2384194466950000000000 = (1595939022369349458907 : Int) * 2384194466950000000000 := rfl
  have hBridge11 : q11EdgeS004G037082P06AtanMagnitude = q11EdgeS004G037082P06AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G037082P06AtanIndex_exact : atIdx q11EdgeS004G037082P06AtanReduced = q11EdgeS004G037082P06AtanIndex := by
  have hBridge1 : q11EdgeS004G037082P06AtanReduced = N3.frac (1595939022369349458907) (2384194466950000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (2384194466950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2384194466949999999999 rfl
  have hInt12 : (1 : Int) * 2384194466950000000000 ≤ (1595939022369349458907 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10383317712004795671256 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G037082P06AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (2384194466950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2384194466949999999999 rfl
  have hInt24 : (3 : Int) * 2384194466950000000000 ≤ (1595939022369349458907 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5614928778104795671256 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G037082P06AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (2384194466950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2384194466949999999999 rfl
  have hInt36 : (5 : Int) * 2384194466950000000000 ≤ (1595939022369349458907 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 846539844204795671256 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G037082P06AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G037082P06AtanIndex]
theorem q11EdgeS004G037082P06AtanRatio_exact : (q11EdgeS004G037082P06AtanReduced - (q11EdgeS004G037082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS004G037082P06AtanReduced * ((q11EdgeS004G037082P06AtanIndex : Rat) / 4)) = q11EdgeS004G037082P06AtanRatio := by
  have hBridge1 : q11EdgeS004G037082P06AtanReduced = N3.frac (1595939022369349458907) (2384194466950000000000) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G037082P06AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G037082P06AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G037082P06AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G037082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2384194466950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2384194466950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1595939022369349458907 : Int) * 4 - (3 : Int) * 2384194466950000000000) * (2384194466950000000000 : Int) = (-192206827843150541093 : Int) * 2384194466950000000000 * 4 := rfl
  have hBridge16 : (q11EdgeS004G037082P06AtanReduced - ((q11EdgeS004G037082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (-192206827843150541093) (2384194466950000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2384194466950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9536777867800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1595939022369349458907 : Int) * (3 : Int) * (9536777867800000000000 : Int) = (4787817067108048376721 : Int) * 2384194466950000000000 * 4 := rfl
  have hBridge22 : (q11EdgeS004G037082P06AtanReduced * ((q11EdgeS004G037082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (4787817067108048376721) (9536777867800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (9536777867800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9536777867800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 9536777867800000000000 + (4787817067108048376721 : Int) * 1) * (9536777867800000000000 : Int) = (14324594934908048376721 : Int) * 1 * 9536777867800000000000 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G037082P06AtanReduced * ((q11EdgeS004G037082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (14324594934908048376721) (9536777867800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2384194466950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9536777867800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14324594934908048376721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14324594934908048376721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-192206827843150541093 : Int) * 9536777867800000000000 * (14324594934908048376721 : Int) = (-768827311372602164372 : Int) * 2384194466950000000000 * (14324594934908048376721 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G037082P06AtanReduced - ((q11EdgeS004G037082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G037082P06AtanReduced * ((q11EdgeS004G037082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-768827311372602164372) (14324594934908048376721) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G037082P06AtanRatio = N3.frac (-768827311372602164372) (14324594934908048376721) := rfl
  have hInt35 : (14324594934908048376721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (14324594934908048376721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-768827311372602164372 : Int) * 14324594934908048376721 = (-768827311372602164372 : Int) * 14324594934908048376721 := rfl
  have hBridge38 : ((q11EdgeS004G037082P06AtanReduced - ((q11EdgeS004G037082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G037082P06AtanReduced * ((q11EdgeS004G037082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G037082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G037082P06AtanDown_exact : rdn q11EdgeS004G037082P06AtanRatio = q11EdgeS004G037082P06AtanDown := by
  have hBridge1 : q11EdgeS004G037082P06AtanRatio = N3.frac (-768827311372602164372) (14324594934908048376721) := rfl
  have hInt2 : 0 < (14324594934908048376721 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-59012807863 : Int) * 14324594934908048376721 ≤ (-768827311372602164372 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3096247830226982160551 rfl
  have hInt4 : (-768827311372602164372 : Int) * 1099511627776 < ((-59012807863 : Int)+1) * 14324594934908048376721 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11228347104681066216169 rfl
  have hBridge5 : (rdn q11EdgeS004G037082P06AtanRatio) = N3.frac (-59012807863) 1099511627776 := root129_rdn_cert (-59012807863 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G037082P06AtanDown = N3.frac (-59012807863) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-59012807863 : Int) * 1099511627776 = (-59012807863 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G037082P06AtanRatio) = q11EdgeS004G037082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G037082P06AtanUp_exact : rup q11EdgeS004G037082P06AtanRatio = q11EdgeS004G037082P06AtanUp := by
  have hBridge1 : q11EdgeS004G037082P06AtanRatio = N3.frac (-768827311372602164372) (14324594934908048376721) := rfl
  have hInt2 : 0 < (14324594934908048376721 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-59012807862 : Int)-1) * 14324594934908048376721 < (-768827311372602164372 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3096247830226982160550 rfl
  have hInt4 : (-768827311372602164372 : Int) * 1099511627776 ≤ (-59012807862 : Int) * 14324594934908048376721 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11228347104681066216170 rfl
  have hBridge5 : (rup q11EdgeS004G037082P06AtanRatio) = N3.frac (-59012807862) 1099511627776 := root129_rup_cert (-59012807862 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G037082P06AtanUp = N3.frac (-29506403931) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-59012807862 : Int) * 549755813888 = (-29506403931 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G037082P06AtanRatio) = q11EdgeS004G037082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G037082P06AtanH0 : Rat := ((8938919064465857673213650118363329769867104620227438115000125647456622108240717556856118198252851436967346523487297639144213 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS004G037082P06AtanH1 : Rat := ((2462809706526466727069951517874764791534685609352911147599182489965716580811053125797555803839212283 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G037082P06AtanH2 : Rat := ((1221911247705000733368405338104691724770183763462216414861947354269969665013 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G037082P06AtanH3 : Rat := ((144365248602004000754507451795872530773886298302879 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G037082P06AtanH4 : Rat := ((13266841412334042730127015 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G037082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G037082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G037082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G037082P06AtanP1 : Rat := ((3482511491875354626769 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G037082P06AtanP2 : Rat := ((12127886291043908174612363127763895291379361 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G037082P06AtanP3 : Rat := ((42235503380717981981430001010681379694106279947076228051344714609 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G037082P06AtanP4 : Rat := ((147085625888490763378890153960441044148063476795468214113836447306635252844122016768321 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G037082P06AtanP5 : Rat := ((512227382446348251267051544184227379727160180728486668681101380556193549986153992252356941000340188497784849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G037082P06AtanP6 : Rat := ((1783837745822640085207447307965731806663125244742290711776108406712445669507481607493812991873114969102561103892709422279658022881 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G037082P06AtanH6_exact : hsum (-q11EdgeS004G037082P06AtanDown ^ 2) 6 0 = q11EdgeS004G037082P06AtanH6 := by
  have hBridge1 : q11EdgeS004G037082P06AtanDown = N3.frac (-59012807863) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-59012807863 : Int) * (-59012807863 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3482511491875354626769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G037082P06AtanDown * q11EdgeS004G037082P06AtanDown) = N3.frac (3482511491875354626769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P06AtanDown ^ 2) = (q11EdgeS004G037082P06AtanDown * q11EdgeS004G037082P06AtanDown) := pow_two q11EdgeS004G037082P06AtanDown
  have hBridge8 : (q11EdgeS004G037082P06AtanDown ^ 2) = N3.frac (3482511491875354626769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G037082P06AtanDown ^ 2)) = N3.frac (-3482511491875354626769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3482511491875354626769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G037082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G037082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G037082P06AtanH5_exact : hsum (-q11EdgeS004G037082P06AtanDown ^ 2) 5 1 = q11EdgeS004G037082P06AtanH5 := by
  have hBridge1 : q11EdgeS004G037082P06AtanDown = N3.frac (-59012807863) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-59012807863 : Int) * (-59012807863 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3482511491875354626769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G037082P06AtanDown * q11EdgeS004G037082P06AtanDown) = N3.frac (3482511491875354626769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P06AtanDown ^ 2) = (q11EdgeS004G037082P06AtanDown * q11EdgeS004G037082P06AtanDown) := pow_two q11EdgeS004G037082P06AtanDown
  have hBridge8 : (q11EdgeS004G037082P06AtanDown ^ 2) = N3.frac (3482511491875354626769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G037082P06AtanDown ^ 2)) = N3.frac (-3482511491875354626769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3482511491875354626769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G037082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G037082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3482511491875354626769 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G037082P06AtanDown ^ 2)) * q11EdgeS004G037082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G037082P06AtanDown ^ 2)) * q11EdgeS004G037082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G037082P06AtanDown ^ 2)) * q11EdgeS004G037082P06AtanH6)) = q11EdgeS004G037082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G037082P06AtanDown ^ 2) 5 0 q11EdgeS004G037082P06AtanH6 q11EdgeS004G037082P06AtanH5 q11EdgeS004G037082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_9ebf024fbe1380b5 : q11EdgeS004G037082P06AtanH4 = N3.frac (13266841412334042730127015) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G037082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082P06AtanH4_exact : hsum (-q11EdgeS004G037082P06AtanDown ^ 2) 4 2 = q11EdgeS004G037082P06AtanH4 := by
  have hBridge1 : q11EdgeS004G037082P06AtanDown = N3.frac (-59012807863) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-59012807863 : Int) * (-59012807863 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3482511491875354626769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G037082P06AtanDown * q11EdgeS004G037082P06AtanDown) = N3.frac (3482511491875354626769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P06AtanDown ^ 2) = (q11EdgeS004G037082P06AtanDown * q11EdgeS004G037082P06AtanDown) := pow_two q11EdgeS004G037082P06AtanDown
  have hBridge8 : (q11EdgeS004G037082P06AtanDown ^ 2) = N3.frac (3482511491875354626769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G037082P06AtanDown ^ 2)) = N3.frac (-3482511491875354626769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3482511491875354626769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G037082P06AtanH4 = N3.frac (13266841412334042730127015) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9ebf024fbe1380b5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G037082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3482511491875354626769 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-3482511491875354626769 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G037082P06AtanDown ^ 2)) * q11EdgeS004G037082P06AtanH5) = N3.frac (-3482511491875354626769) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-3482511491875354626769 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13266841412334042730127015 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G037082P06AtanDown ^ 2)) * q11EdgeS004G037082P06AtanH5)) = N3.frac (13266841412334042730127015) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13266841412334042730127015 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13266841412334042730127015 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G037082P06AtanDown ^ 2)) * q11EdgeS004G037082P06AtanH5)) = q11EdgeS004G037082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G037082P06AtanDown ^ 2) 4 1 q11EdgeS004G037082P06AtanH5 q11EdgeS004G037082P06AtanH4 q11EdgeS004G037082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_746e52de7b87e9fc : q11EdgeS004G037082P06AtanH3 = N3.frac (144365248602004000754507451795872530773886298302879) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G037082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082P06AtanH3_exact : hsum (-q11EdgeS004G037082P06AtanDown ^ 2) 3 3 = q11EdgeS004G037082P06AtanH3 := by
  have hBridge1 : q11EdgeS004G037082P06AtanDown = N3.frac (-59012807863) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-59012807863 : Int) * (-59012807863 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3482511491875354626769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G037082P06AtanDown * q11EdgeS004G037082P06AtanDown) = N3.frac (3482511491875354626769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P06AtanDown ^ 2) = (q11EdgeS004G037082P06AtanDown * q11EdgeS004G037082P06AtanDown) := pow_two q11EdgeS004G037082P06AtanDown
  have hBridge8 : (q11EdgeS004G037082P06AtanDown ^ 2) = N3.frac (3482511491875354626769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G037082P06AtanDown ^ 2)) = N3.frac (-3482511491875354626769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3482511491875354626769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G037082P06AtanH3 = N3.frac (144365248602004000754507451795872530773886298302879) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_746e52de7b87e9fc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G037082P06AtanH4 = N3.frac (13266841412334042730127015) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9ebf024fbe1380b5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3482511491875354626769 : Int) * (13266841412334042730127015 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-46201927679341163951049520434212596007289064535 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G037082P06AtanDown ^ 2)) * q11EdgeS004G037082P06AtanH4) = N3.frac (-46201927679341163951049520434212596007289064535) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-46201927679341163951049520434212596007289064535 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144365248602004000754507451795872530773886298302879 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G037082P06AtanDown ^ 2)) * q11EdgeS004G037082P06AtanH4)) = N3.frac (144365248602004000754507451795872530773886298302879) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144365248602004000754507451795872530773886298302879 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144365248602004000754507451795872530773886298302879 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G037082P06AtanDown ^ 2)) * q11EdgeS004G037082P06AtanH4)) = q11EdgeS004G037082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G037082P06AtanDown ^ 2) 3 2 q11EdgeS004G037082P06AtanH4 q11EdgeS004G037082P06AtanH3 q11EdgeS004G037082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c773dc2483599b5b : q11EdgeS004G037082P06AtanH2 = N3.frac (1221911247705000733368405338104691724770183763462216414861947354269969665013) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G037082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082P06AtanH2_exact : hsum (-q11EdgeS004G037082P06AtanDown ^ 2) 2 4 = q11EdgeS004G037082P06AtanH2 := by
  have hBridge1 : q11EdgeS004G037082P06AtanDown = N3.frac (-59012807863) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-59012807863 : Int) * (-59012807863 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3482511491875354626769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G037082P06AtanDown * q11EdgeS004G037082P06AtanDown) = N3.frac (3482511491875354626769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P06AtanDown ^ 2) = (q11EdgeS004G037082P06AtanDown * q11EdgeS004G037082P06AtanDown) := pow_two q11EdgeS004G037082P06AtanDown
  have hBridge8 : (q11EdgeS004G037082P06AtanDown ^ 2) = N3.frac (3482511491875354626769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G037082P06AtanDown ^ 2)) = N3.frac (-3482511491875354626769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3482511491875354626769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G037082P06AtanH2 = N3.frac (1221911247705000733368405338104691724770183763462216414861947354269969665013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c773dc2483599b5b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G037082P06AtanH3 = N3.frac (144365248602004000754507451795872530773886298302879) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_746e52de7b87e9fc
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3482511491875354626769 : Int) * (144365248602004000754507451795872530773886298302879 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-502753637283921406563965982030161339652515414517504623265148645163167951 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G037082P06AtanDown ^ 2)) * q11EdgeS004G037082P06AtanH3) = N3.frac (-502753637283921406563965982030161339652515414517504623265148645163167951) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-502753637283921406563965982030161339652515414517504623265148645163167951 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1221911247705000733368405338104691724770183763462216414861947354269969665013 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G037082P06AtanDown ^ 2)) * q11EdgeS004G037082P06AtanH3)) = N3.frac (1221911247705000733368405338104691724770183763462216414861947354269969665013) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1221911247705000733368405338104691724770183763462216414861947354269969665013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1221911247705000733368405338104691724770183763462216414861947354269969665013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G037082P06AtanDown ^ 2)) * q11EdgeS004G037082P06AtanH3)) = q11EdgeS004G037082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G037082P06AtanDown ^ 2) 2 3 q11EdgeS004G037082P06AtanH3 q11EdgeS004G037082P06AtanH2 q11EdgeS004G037082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e9707c20c156fa8e : q11EdgeS004G037082P06AtanH1 = N3.frac (2462809706526466727069951517874764791534685609352911147599182489965716580811053125797555803839212283) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G037082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082P06AtanH1_exact : hsum (-q11EdgeS004G037082P06AtanDown ^ 2) 1 5 = q11EdgeS004G037082P06AtanH1 := by
  have hBridge1 : q11EdgeS004G037082P06AtanDown = N3.frac (-59012807863) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-59012807863 : Int) * (-59012807863 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3482511491875354626769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G037082P06AtanDown * q11EdgeS004G037082P06AtanDown) = N3.frac (3482511491875354626769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P06AtanDown ^ 2) = (q11EdgeS004G037082P06AtanDown * q11EdgeS004G037082P06AtanDown) := pow_two q11EdgeS004G037082P06AtanDown
  have hBridge8 : (q11EdgeS004G037082P06AtanDown ^ 2) = N3.frac (3482511491875354626769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G037082P06AtanDown ^ 2)) = N3.frac (-3482511491875354626769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3482511491875354626769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G037082P06AtanH1 = N3.frac (2462809706526466727069951517874764791534685609352911147599182489965716580811053125797555803839212283) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e9707c20c156fa8e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G037082P06AtanH2 = N3.frac (1221911247705000733368405338104691724770183763462216414861947354269969665013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c773dc2483599b5b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3482511491875354626769 : Int) * (1221911247705000733368405338104691724770183763462216414861947354269969665013 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-4255319962184418096298552751067900831438113969022801689650567068947202465586709478965406572532997 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G037082P06AtanDown ^ 2)) * q11EdgeS004G037082P06AtanH2) = N3.frac (-4255319962184418096298552751067900831438113969022801689650567068947202465586709478965406572532997) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-4255319962184418096298552751067900831438113969022801689650567068947202465586709478965406572532997 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2462809706526466727069951517874764791534685609352911147599182489965716580811053125797555803839212283 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G037082P06AtanDown ^ 2)) * q11EdgeS004G037082P06AtanH2)) = N3.frac (2462809706526466727069951517874764791534685609352911147599182489965716580811053125797555803839212283) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2462809706526466727069951517874764791534685609352911147599182489965716580811053125797555803839212283 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2462809706526466727069951517874764791534685609352911147599182489965716580811053125797555803839212283 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G037082P06AtanDown ^ 2)) * q11EdgeS004G037082P06AtanH2)) = q11EdgeS004G037082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G037082P06AtanDown ^ 2) 1 4 q11EdgeS004G037082P06AtanH2 q11EdgeS004G037082P06AtanH1 q11EdgeS004G037082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a9b179479acf0044 : q11EdgeS004G037082P06AtanH0 = N3.frac (8938919064465857673213650118363329769867104620227438115000125647456622108240717556856118198252851436967346523487297639144213) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G037082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082P06AtanH0_exact : hsum (-q11EdgeS004G037082P06AtanDown ^ 2) 0 6 = q11EdgeS004G037082P06AtanH0 := by
  have hBridge1 : q11EdgeS004G037082P06AtanDown = N3.frac (-59012807863) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-59012807863 : Int) * (-59012807863 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3482511491875354626769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G037082P06AtanDown * q11EdgeS004G037082P06AtanDown) = N3.frac (3482511491875354626769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P06AtanDown ^ 2) = (q11EdgeS004G037082P06AtanDown * q11EdgeS004G037082P06AtanDown) := pow_two q11EdgeS004G037082P06AtanDown
  have hBridge8 : (q11EdgeS004G037082P06AtanDown ^ 2) = N3.frac (3482511491875354626769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G037082P06AtanDown ^ 2)) = N3.frac (-3482511491875354626769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3482511491875354626769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G037082P06AtanH0 = N3.frac (8938919064465857673213650118363329769867104620227438115000125647456622108240717556856118198252851436967346523487297639144213) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a9b179479acf0044
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G037082P06AtanH1 = N3.frac (2462809706526466727069951517874764791534685609352911147599182489965716580811053125797555803839212283) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e9707c20c156fa8e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3482511491875354626769 : Int) * (2462809706526466727069951517874764791534685609352911147599182489965716580811053125797555803839212283 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-8576763105280589944109812627106374685325951925821356958109022956721902047637182535602950862826148958057967398272425403627 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G037082P06AtanDown ^ 2)) * q11EdgeS004G037082P06AtanH1) = N3.frac (-8576763105280589944109812627106374685325951925821356958109022956721902047637182535602950862826148958057967398272425403627) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-8576763105280589944109812627106374685325951925821356958109022956721902047637182535602950862826148958057967398272425403627 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8938919064465857673213650118363329769867104620227438115000125647456622108240717556856118198252851436967346523487297639144213 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G037082P06AtanDown ^ 2)) * q11EdgeS004G037082P06AtanH1)) = N3.frac (8938919064465857673213650118363329769867104620227438115000125647456622108240717556856118198252851436967346523487297639144213) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8938919064465857673213650118363329769867104620227438115000125647456622108240717556856118198252851436967346523487297639144213 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8938919064465857673213650118363329769867104620227438115000125647456622108240717556856118198252851436967346523487297639144213 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G037082P06AtanDown ^ 2)) * q11EdgeS004G037082P06AtanH1)) = q11EdgeS004G037082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G037082P06AtanDown ^ 2) 0 5 q11EdgeS004G037082P06AtanH1 q11EdgeS004G037082P06AtanH0 q11EdgeS004G037082P06AtanH1_exact hBridge33
theorem q11EdgeS004G037082P06AtanP0_exact : (q11EdgeS004G037082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G037082P06AtanP0 := by
  have hBridge1 : q11EdgeS004G037082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G037082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_cae7af495fe6a60d : q11EdgeS004G037082P06AtanP1 = N3.frac (3482511491875354626769) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G037082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082P06AtanP1_exact : (q11EdgeS004G037082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G037082P06AtanP1 := by
  have hBridge1 : q11EdgeS004G037082P06AtanP1 = N3.frac (3482511491875354626769) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cae7af495fe6a60d
  have hBridge2 : q11EdgeS004G037082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G037082P06AtanDown = N3.frac (-59012807863) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-59012807863 : Int) * (-59012807863 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3482511491875354626769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G037082P06AtanDown * q11EdgeS004G037082P06AtanDown) = N3.frac (3482511491875354626769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082P06AtanDown ^ 2) = (q11EdgeS004G037082P06AtanDown * q11EdgeS004G037082P06AtanDown) := pow_two q11EdgeS004G037082P06AtanDown
  have hBridge10 : (q11EdgeS004G037082P06AtanDown ^ 2) = N3.frac (3482511491875354626769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3482511491875354626769 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3482511491875354626769 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G037082P06AtanP0 * (q11EdgeS004G037082P06AtanDown ^ 2)) = N3.frac (3482511491875354626769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3482511491875354626769 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (3482511491875354626769 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G037082P06AtanP0 * (q11EdgeS004G037082P06AtanDown ^ 2)) = q11EdgeS004G037082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082P06AtanDown ^ 2) 0 q11EdgeS004G037082P06AtanP0 q11EdgeS004G037082P06AtanP1 q11EdgeS004G037082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_915867734c45f19f : q11EdgeS004G037082P06AtanP2 = N3.frac (12127886291043908174612363127763895291379361) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G037082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082P06AtanP2_exact : (q11EdgeS004G037082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G037082P06AtanP2 := by
  have hBridge1 : q11EdgeS004G037082P06AtanP2 = N3.frac (12127886291043908174612363127763895291379361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_915867734c45f19f
  have hBridge2 : q11EdgeS004G037082P06AtanP1 = N3.frac (3482511491875354626769) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cae7af495fe6a60d
  have hBridge3 : q11EdgeS004G037082P06AtanDown = N3.frac (-59012807863) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-59012807863 : Int) * (-59012807863 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3482511491875354626769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G037082P06AtanDown * q11EdgeS004G037082P06AtanDown) = N3.frac (3482511491875354626769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082P06AtanDown ^ 2) = (q11EdgeS004G037082P06AtanDown * q11EdgeS004G037082P06AtanDown) := pow_two q11EdgeS004G037082P06AtanDown
  have hBridge10 : (q11EdgeS004G037082P06AtanDown ^ 2) = N3.frac (3482511491875354626769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3482511491875354626769 : Int) * (3482511491875354626769 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (12127886291043908174612363127763895291379361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G037082P06AtanP1 * (q11EdgeS004G037082P06AtanDown ^ 2)) = N3.frac (12127886291043908174612363127763895291379361) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12127886291043908174612363127763895291379361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (12127886291043908174612363127763895291379361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G037082P06AtanP1 * (q11EdgeS004G037082P06AtanDown ^ 2)) = q11EdgeS004G037082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082P06AtanDown ^ 2) 1 q11EdgeS004G037082P06AtanP1 q11EdgeS004G037082P06AtanP2 q11EdgeS004G037082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_045dd99a0a084c5f : q11EdgeS004G037082P06AtanP3 = N3.frac (42235503380717981981430001010681379694106279947076228051344714609) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G037082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082P06AtanP3_exact : (q11EdgeS004G037082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G037082P06AtanP3 := by
  have hBridge1 : q11EdgeS004G037082P06AtanP3 = N3.frac (42235503380717981981430001010681379694106279947076228051344714609) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_045dd99a0a084c5f
  have hBridge2 : q11EdgeS004G037082P06AtanP2 = N3.frac (12127886291043908174612363127763895291379361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_915867734c45f19f
  have hBridge3 : q11EdgeS004G037082P06AtanDown = N3.frac (-59012807863) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-59012807863 : Int) * (-59012807863 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3482511491875354626769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G037082P06AtanDown * q11EdgeS004G037082P06AtanDown) = N3.frac (3482511491875354626769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082P06AtanDown ^ 2) = (q11EdgeS004G037082P06AtanDown * q11EdgeS004G037082P06AtanDown) := pow_two q11EdgeS004G037082P06AtanDown
  have hBridge10 : (q11EdgeS004G037082P06AtanDown ^ 2) = N3.frac (3482511491875354626769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12127886291043908174612363127763895291379361 : Int) * (3482511491875354626769 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (42235503380717981981430001010681379694106279947076228051344714609 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G037082P06AtanP2 * (q11EdgeS004G037082P06AtanDown ^ 2)) = N3.frac (42235503380717981981430001010681379694106279947076228051344714609) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (42235503380717981981430001010681379694106279947076228051344714609 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (42235503380717981981430001010681379694106279947076228051344714609 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G037082P06AtanP2 * (q11EdgeS004G037082P06AtanDown ^ 2)) = q11EdgeS004G037082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082P06AtanDown ^ 2) 2 q11EdgeS004G037082P06AtanP2 q11EdgeS004G037082P06AtanP3 q11EdgeS004G037082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_3992ea6111df8518 : q11EdgeS004G037082P06AtanP4 = N3.frac (147085625888490763378890153960441044148063476795468214113836447306635252844122016768321) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G037082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082P06AtanP4_exact : (q11EdgeS004G037082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G037082P06AtanP4 := by
  have hBridge1 : q11EdgeS004G037082P06AtanP4 = N3.frac (147085625888490763378890153960441044148063476795468214113836447306635252844122016768321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3992ea6111df8518
  have hBridge2 : q11EdgeS004G037082P06AtanP3 = N3.frac (42235503380717981981430001010681379694106279947076228051344714609) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_045dd99a0a084c5f
  have hBridge3 : q11EdgeS004G037082P06AtanDown = N3.frac (-59012807863) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-59012807863 : Int) * (-59012807863 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3482511491875354626769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G037082P06AtanDown * q11EdgeS004G037082P06AtanDown) = N3.frac (3482511491875354626769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082P06AtanDown ^ 2) = (q11EdgeS004G037082P06AtanDown * q11EdgeS004G037082P06AtanDown) := pow_two q11EdgeS004G037082P06AtanDown
  have hBridge10 : (q11EdgeS004G037082P06AtanDown ^ 2) = N3.frac (3482511491875354626769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (42235503380717981981430001010681379694106279947076228051344714609 : Int) * (3482511491875354626769 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (147085625888490763378890153960441044148063476795468214113836447306635252844122016768321 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G037082P06AtanP3 * (q11EdgeS004G037082P06AtanDown ^ 2)) = N3.frac (147085625888490763378890153960441044148063476795468214113836447306635252844122016768321) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (147085625888490763378890153960441044148063476795468214113836447306635252844122016768321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (147085625888490763378890153960441044148063476795468214113836447306635252844122016768321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G037082P06AtanP3 * (q11EdgeS004G037082P06AtanDown ^ 2)) = q11EdgeS004G037082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082P06AtanDown ^ 2) 3 q11EdgeS004G037082P06AtanP3 q11EdgeS004G037082P06AtanP4 q11EdgeS004G037082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ebe8787c0bd3bc43 : q11EdgeS004G037082P06AtanP5 = N3.frac (512227382446348251267051544184227379727160180728486668681101380556193549986153992252356941000340188497784849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G037082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082P06AtanP5_exact : (q11EdgeS004G037082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G037082P06AtanP5 := by
  have hBridge1 : q11EdgeS004G037082P06AtanP5 = N3.frac (512227382446348251267051544184227379727160180728486668681101380556193549986153992252356941000340188497784849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ebe8787c0bd3bc43
  have hBridge2 : q11EdgeS004G037082P06AtanP4 = N3.frac (147085625888490763378890153960441044148063476795468214113836447306635252844122016768321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3992ea6111df8518
  have hBridge3 : q11EdgeS004G037082P06AtanDown = N3.frac (-59012807863) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-59012807863 : Int) * (-59012807863 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3482511491875354626769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G037082P06AtanDown * q11EdgeS004G037082P06AtanDown) = N3.frac (3482511491875354626769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082P06AtanDown ^ 2) = (q11EdgeS004G037082P06AtanDown * q11EdgeS004G037082P06AtanDown) := pow_two q11EdgeS004G037082P06AtanDown
  have hBridge10 : (q11EdgeS004G037082P06AtanDown ^ 2) = N3.frac (3482511491875354626769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (147085625888490763378890153960441044148063476795468214113836447306635252844122016768321 : Int) * (3482511491875354626769 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (512227382446348251267051544184227379727160180728486668681101380556193549986153992252356941000340188497784849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G037082P06AtanP4 * (q11EdgeS004G037082P06AtanDown ^ 2)) = N3.frac (512227382446348251267051544184227379727160180728486668681101380556193549986153992252356941000340188497784849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (512227382446348251267051544184227379727160180728486668681101380556193549986153992252356941000340188497784849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (512227382446348251267051544184227379727160180728486668681101380556193549986153992252356941000340188497784849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G037082P06AtanP4 * (q11EdgeS004G037082P06AtanDown ^ 2)) = q11EdgeS004G037082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082P06AtanDown ^ 2) 4 q11EdgeS004G037082P06AtanP4 q11EdgeS004G037082P06AtanP5 q11EdgeS004G037082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c89571e05ac0cc6f : q11EdgeS004G037082P06AtanP6 = N3.frac (1783837745822640085207447307965731806663125244742290711776108406712445669507481607493812991873114969102561103892709422279658022881) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G037082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082P06AtanP6_exact : (q11EdgeS004G037082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G037082P06AtanP6 := by
  have hBridge1 : q11EdgeS004G037082P06AtanP6 = N3.frac (1783837745822640085207447307965731806663125244742290711776108406712445669507481607493812991873114969102561103892709422279658022881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c89571e05ac0cc6f
  have hBridge2 : q11EdgeS004G037082P06AtanP5 = N3.frac (512227382446348251267051544184227379727160180728486668681101380556193549986153992252356941000340188497784849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ebe8787c0bd3bc43
  have hBridge3 : q11EdgeS004G037082P06AtanDown = N3.frac (-59012807863) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-59012807863 : Int) * (-59012807863 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3482511491875354626769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G037082P06AtanDown * q11EdgeS004G037082P06AtanDown) = N3.frac (3482511491875354626769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082P06AtanDown ^ 2) = (q11EdgeS004G037082P06AtanDown * q11EdgeS004G037082P06AtanDown) := pow_two q11EdgeS004G037082P06AtanDown
  have hBridge10 : (q11EdgeS004G037082P06AtanDown ^ 2) = N3.frac (3482511491875354626769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (512227382446348251267051544184227379727160180728486668681101380556193549986153992252356941000340188497784849 : Int) * (3482511491875354626769 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1783837745822640085207447307965731806663125244742290711776108406712445669507481607493812991873114969102561103892709422279658022881 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G037082P06AtanP5 * (q11EdgeS004G037082P06AtanDown ^ 2)) = N3.frac (1783837745822640085207447307965731806663125244742290711776108406712445669507481607493812991873114969102561103892709422279658022881) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1783837745822640085207447307965731806663125244742290711776108406712445669507481607493812991873114969102561103892709422279658022881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1783837745822640085207447307965731806663125244742290711776108406712445669507481607493812991873114969102561103892709422279658022881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G037082P06AtanP5 * (q11EdgeS004G037082P06AtanDown ^ 2)) = q11EdgeS004G037082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082P06AtanDown ^ 2) 5 q11EdgeS004G037082P06AtanP5 q11EdgeS004G037082P06AtanP6 q11EdgeS004G037082P06AtanP5_exact hBridge19
def q11EdgeS004G037082P06AtanSeries : QI := ⟨((-8290377177892801109234564498805140600496764699761555424824491956606434364867526058187083411933146999229351412735046449458962618128143278125609835521557993898767 : Rat) / (45045 * 2 ^ 520)), ((-8290377177752181216269510748463019302699908705488348792531956812000130258607532815490279676257956898628200755811245006923362497702955274950347116383164909731057 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS004G037082P06AtanShifted : QI := ⟨((8697784144024044057917679083143955325219226090786412045334888230292176722074604557885595821325964140397611434372299739220105382285130321129782763725268029708512183202539544609 : Rat) / (4295825958251953125 * 2 ^ 520)), ((8697784144037454615962080839015004534346894076227669265701221810419299763451012185559346711297054820427965076495579220416516160006392550171874495665834731814795246953015107551 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G037082P06AtanPositive : QI := ⟨((8697784144024044057917679083143955325219226090786412045334888230292176722074604557885595821325964140397611434372299739220105382285130321129782763725268029708512183202539544609 : Rat) / (4295825958251953125 * 2 ^ 520)), ((8697784144037454615962080839015004534346894076227669265701221810419299763451012185559346711297054820427965076495579220416516160006392550171874495665834731814795246953015107551 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G037082P06AtanValue : QI := ⟨((324290355699 : Rat) / 549755813888), ((81072588925 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_d5f8132433d981dd : q11EdgeS004G037082P06AtanSeries.lo = N3.frac (-8290377177892801109234564498805140600496764699761555424824491956606434364867526058187083411933146999229351412735046449458962618128143278125609835521557993898767) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G037082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_db792693a7b4f307 : q11EdgeS004G037082P06AtanSeries.hi = N3.frac (-8290377177752181216269510748463019302699908705488348792531956812000130258607532815490279676257956898628200755811245006923362497702955274950347116383164909731057) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G037082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082P06AtanSeries_exact : atser q11EdgeS004G037082P06AtanRatio = q11EdgeS004G037082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G037082P06AtanRatio q11EdgeS004G037082P06AtanDown q11EdgeS004G037082P06AtanUp q11EdgeS004G037082P06AtanH0 q11EdgeS004G037082P06AtanP6 q11EdgeS004G037082P06AtanSeries
    q11EdgeS004G037082P06AtanDown_exact q11EdgeS004G037082P06AtanUp_exact q11EdgeS004G037082P06AtanH0_exact q11EdgeS004G037082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G037082P06AtanDown = N3.frac (-59012807863) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G037082P06AtanUp = N3.frac (-29506403931) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G037082P06AtanH0 = N3.frac (8938919064465857673213650118363329769867104620227438115000125647456622108240717556856118198252851436967346523487297639144213) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a9b179479acf0044
  have hBridge7 : q11EdgeS004G037082P06AtanP6 = N3.frac (1783837745822640085207447307965731806663125244742290711776108406712445669507481607493812991873114969102561103892709422279658022881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c89571e05ac0cc6f
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-59012807863 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 59012807862 rfl
  have hBridge11 : q11EdgeS004G037082P06AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-59012807863 : Int) * (8938919064465857673213650118363329769867104620227438115000125647456622108240717556856118198252851436967346523487297639144213 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-527510713254231369592861376183882387734075451997601388841225313054216115100607454136000881569513264141637475795496912299910949517346819 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G037082P06AtanDown * q11EdgeS004G037082P06AtanH0) = N3.frac (-527510713254231369592861376183882387734075451997601388841225313054216115100607454136000881569513264141637475795496912299910949517346819) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G037082P06AtanDown) = N3.frac (59012807863) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-59012807863) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (59012807863 : Int) * (1783837745822640085207447307965731806663125244742290711776108406712445669507481607493812991873114969102561103892709422279658022881 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (105269274152998490223749036481678320494798873235081652724532996879180615785471409944038767050661314146958619965237642503479190357622910713303 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G037082P06AtanDown) * q11EdgeS004G037082P06AtanP6) = N3.frac (105269274152998490223749036481678320494798873235081652724532996879180615785471409944038767050661314146958619965237642503479190357622910713303) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (105269274152998490223749036481678320494798873235081652724532996879180615785471409944038767050661314146958619965237642503479190357622910713303 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (105269274152998490223749036481678320494798873235081652724532996879180615785471409944038767050661314146958619965237642503479190357622910713303 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G037082P06AtanDown) * q11EdgeS004G037082P06AtanP6) / (13 : Rat)) = N3.frac (105269274152998490223749036481678320494798873235081652724532996879180615785471409944038767050661314146958619965237642503479190357622910713303) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-527510713254231369592861376183882387734075451997601388841225313054216115100607454136000881569513264141637475795496912299910949517346819 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (105269274152998490223749036481678320494798873235081652724532996879180615785471409944038767050661314146958619965237642503479190357622910713303 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-8290377177892801109234564498805140600496764699761555424824491956606434364867526058187083411933146999229351412735046449458962618128143278125609835521557993898767 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G037082P06AtanDown * q11EdgeS004G037082P06AtanH0) - (((-q11EdgeS004G037082P06AtanDown) * q11EdgeS004G037082P06AtanP6) / (13 : Rat))) = N3.frac (-8290377177892801109234564498805140600496764699761555424824491956606434364867526058187083411933146999229351412735046449458962618128143278125609835521557993898767) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-527510713254231369592861376183882387734075451997601388841225313054216115100607454136000881569513264141637475795496912299910949517346819 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (105269274152998490223749036481678320494798873235081652724532996879180615785471409944038767050661314146958619965237642503479190357622910713303 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-8290377177892800379718494618525603349915941881730794395868300437490580983853857685465416018616276087040695751652139411035726259031280729014820657194786750708977 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G037082P06AtanDown * q11EdgeS004G037082P06AtanH0) + (((-q11EdgeS004G037082P06AtanDown) * q11EdgeS004G037082P06AtanP6) / (13 : Rat))) = N3.frac (-8290377177892800379718494618525603349915941881730794395868300437490580983853857685465416018616276087040695751652139411035726259031280729014820657194786750708977) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-29506403931 : Int) * 1099511627776 - (-59012807863 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G037082P06AtanUp - q11EdgeS004G037082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-8290377177892800379718494618525603349915941881730794395868300437490580983853857685465416018616276087040695751652139411035726259031280729014820657194786750708977 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-8290377177752181216269510748463019302699908705488348792531956812000130258607532815490279676257956898628200755811245006923362497702955274950347116383164909731057 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G037082P06AtanDown * q11EdgeS004G037082P06AtanH0) + (((-q11EdgeS004G037082P06AtanDown) * q11EdgeS004G037082P06AtanP6) / (13 : Rat))) + (q11EdgeS004G037082P06AtanUp - q11EdgeS004G037082P06AtanDown)) = N3.frac (-8290377177752181216269510748463019302699908705488348792531956812000130258607532815490279676257956898628200755811245006923362497702955274950347116383164909731057) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G037082P06AtanSeries.lo = N3.frac (-8290377177892801109234564498805140600496764699761555424824491956606434364867526058187083411933146999229351412735046449458962618128143278125609835521557993898767) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d5f8132433d981dd
  have hBridge53 : q11EdgeS004G037082P06AtanSeries.hi = N3.frac (-8290377177752181216269510748463019302699908705488348792531956812000130258607532815490279676257956898628200755811245006923362497702955274950347116383164909731057) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_db792693a7b4f307
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-8290377177892801109234564498805140600496764699761555424824491956606434364867526058187083411933146999229351412735046449458962618128143278125609835521557993898767 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-8290377177892801109234564498805140600496764699761555424824491956606434364867526058187083411933146999229351412735046449458962618128143278125609835521557993898767 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G037082P06AtanDown * q11EdgeS004G037082P06AtanH0) - (((-q11EdgeS004G037082P06AtanDown) * q11EdgeS004G037082P06AtanP6) / (13 : Rat))) = q11EdgeS004G037082P06AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-8290377177752181216269510748463019302699908705488348792531956812000130258607532815490279676257956898628200755811245006923362497702955274950347116383164909731057 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-8290377177752181216269510748463019302699908705488348792531956812000130258607532815490279676257956898628200755811245006923362497702955274950347116383164909731057 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G037082P06AtanDown * q11EdgeS004G037082P06AtanH0) + (((-q11EdgeS004G037082P06AtanDown) * q11EdgeS004G037082P06AtanP6) / (13 : Rat))) + (q11EdgeS004G037082P06AtanUp - q11EdgeS004G037082P06AtanDown)) = q11EdgeS004G037082P06AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_df704a077412e0a8 : q11EdgeS004G037082P06AtanShifted.lo = N3.frac (8697784144024044057917679083143955325219226090786412045334888230292176722074604557885595821325964140397611434372299739220105382285130321129782763725268029708512183202539544609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G037082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6b681b875ee73485 : q11EdgeS004G037082P06AtanShifted.hi = N3.frac (8697784144037454615962080839015004534346894076227669265701221810419299763451012185559346711297054820427965076495579220416516160006392550171874495665834731814795246953015107551) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G037082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082P06AtanShifted_exact : atanS q11EdgeS004G037082P06AtanReduced = q11EdgeS004G037082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G037082P06AtanReduced q11EdgeS004G037082P06AtanRatio q11EdgeS004G037082P06AtanIndex q11EdgeS004G037082P06AtanSeries q11EdgeS004G037082P06AtanShifted
    q11EdgeS004G037082P06AtanIndex_exact q11EdgeS004G037082P06AtanRatio_exact q11EdgeS004G037082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G037082P06AtanSeries.lo = N3.frac (-8290377177892801109234564498805140600496764699761555424824491956606434364867526058187083411933146999229351412735046449458962618128143278125609835521557993898767) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d5f8132433d981dd
  have hBridge9 : q11EdgeS004G037082P06AtanSeries.hi = N3.frac (-8290377177752181216269510748463019302699908705488348792531956812000130258607532815490279676257956898628200755811245006923362497702955274950347116383164909731057) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_db792693a7b4f307
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-8290377177892801109234564498805140600496764699761555424824491956606434364867526058187083411933146999229351412735046449458962618128143278125609835521557993898767 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (8697784144024044057917679083143955325219226090786412045334888230292176722074604557885595821325964140397611434372299739220105382285130321129782763725268029708512183202539544609 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G037082P06AtanSeries.lo) = N3.frac (8697784144024044057917679083143955325219226090786412045334888230292176722074604557885595821325964140397611434372299739220105382285130321129782763725268029708512183202539544609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-8290377177752181216269510748463019302699908705488348792531956812000130258607532815490279676257956898628200755811245006923362497702955274950347116383164909731057 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (8697784144037454615962080839015004534346894076227669265701221810419299763451012185559346711297054820427965076495579220416516160006392550171874495665834731814795246953015107551 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G037082P06AtanSeries.hi) = N3.frac (8697784144037454615962080839015004534346894076227669265701221810419299763451012185559346711297054820427965076495579220416516160006392550171874495665834731814795246953015107551) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G037082P06AtanShifted.lo = N3.frac (8697784144024044057917679083143955325219226090786412045334888230292176722074604557885595821325964140397611434372299739220105382285130321129782763725268029708512183202539544609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_df704a077412e0a8
  have hBridge21 : q11EdgeS004G037082P06AtanShifted.hi = N3.frac (8697784144037454615962080839015004534346894076227669265701221810419299763451012185559346711297054820427965076495579220416516160006392550171874495665834731814795246953015107551) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6b681b875ee73485
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (8697784144024044057917679083143955325219226090786412045334888230292176722074604557885595821325964140397611434372299739220105382285130321129782763725268029708512183202539544609 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (8697784144024044057917679083143955325219226090786412045334888230292176722074604557885595821325964140397611434372299739220105382285130321129782763725268029708512183202539544609 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G037082P06AtanSeries.lo) = q11EdgeS004G037082P06AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (8697784144037454615962080839015004534346894076227669265701221810419299763451012185559346711297054820427965076495579220416516160006392550171874495665834731814795246953015107551 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (8697784144037454615962080839015004534346894076227669265701221810419299763451012185559346711297054820427965076495579220416516160006392550171874495665834731814795246953015107551 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G037082P06AtanSeries.hi) = q11EdgeS004G037082P06AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G037082P06AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_fc6088da295cea1e : q11EdgeS004G037082P06AtanPositive.lo = N3.frac (8697784144024044057917679083143955325219226090786412045334888230292176722074604557885595821325964140397611434372299739220105382285130321129782763725268029708512183202539544609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G037082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_37567bf8349df46b : q11EdgeS004G037082P06AtanPositive.hi = N3.frac (8697784144037454615962080839015004534346894076227669265701221810419299763451012185559346711297054820427965076495579220416516160006392550171874495665834731814795246953015107551) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G037082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082P06AtanPositive_exact : atanP q11EdgeS004G037082P06AtanMagnitude = q11EdgeS004G037082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G037082P06AtanMagnitude q11EdgeS004G037082P06AtanReduced q11EdgeS004G037082P06AtanShifted q11EdgeS004G037082P06AtanPositive
    q11EdgeS004G037082P06AtanReduced_exact q11EdgeS004G037082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G037082P06AtanMagnitude = N3.frac (1595939022369349458907) (2384194466950000000000) := rfl
  have hInt5 : 0 < (2384194466950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2384194466949999999999 rfl
  have hInt6 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt7 : (1595939022369349458907 : Int) * 1 ≤ (1 : Int) * 2384194466950000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 788255444580650541093 rfl
  have hBridge8 : q11EdgeS004G037082P06AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G037082P06AtanShifted.lo = N3.frac (8697784144024044057917679083143955325219226090786412045334888230292176722074604557885595821325964140397611434372299739220105382285130321129782763725268029708512183202539544609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_df704a077412e0a8
  have hBridge10 : q11EdgeS004G037082P06AtanShifted.hi = N3.frac (8697784144037454615962080839015004534346894076227669265701221810419299763451012185559346711297054820427965076495579220416516160006392550171874495665834731814795246953015107551) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6b681b875ee73485
  have hBridge11 : q11EdgeS004G037082P06AtanPositive.lo = N3.frac (8697784144024044057917679083143955325219226090786412045334888230292176722074604557885595821325964140397611434372299739220105382285130321129782763725268029708512183202539544609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fc6088da295cea1e
  have hBridge12 : q11EdgeS004G037082P06AtanPositive.hi = N3.frac (8697784144037454615962080839015004534346894076227669265701221810419299763451012185559346711297054820427965076495579220416516160006392550171874495665834731814795246953015107551) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_37567bf8349df46b
  have hInt13 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (8697784144024044057917679083143955325219226090786412045334888230292176722074604557885595821325964140397611434372299739220105382285130321129782763725268029708512183202539544609 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (8697784144024044057917679083143955325219226090786412045334888230292176722074604557885595821325964140397611434372299739220105382285130321129782763725268029708512183202539544609 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS004G037082P06AtanShifted.lo = q11EdgeS004G037082P06AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt19 : (8697784144037454615962080839015004534346894076227669265701221810419299763451012185559346711297054820427965076495579220416516160006392550171874495665834731814795246953015107551 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (8697784144037454615962080839015004534346894076227669265701221810419299763451012185559346711297054820427965076495579220416516160006392550171874495665834731814795246953015107551 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS004G037082P06AtanShifted.hi = q11EdgeS004G037082P06AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS004G037082P06AtanValue_exact : atanI q11EdgeS004G037082P06AtanArgument = q11EdgeS004G037082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G037082P06AtanArgument q11EdgeS004G037082P06AtanMagnitude q11EdgeS004G037082P06AtanPositive q11EdgeS004G037082P06AtanValue
    q11EdgeS004G037082P06AtanMagnitude_exact q11EdgeS004G037082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G037082P06AtanArgument = N3.frac (1595939022369349458907) (2384194466950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2384194466950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2384194466949999999999 rfl
  have hInt7 : (0 : Int) * 2384194466950000000000 ≤ (1595939022369349458907 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1595939022369349458907 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G037082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G037082P06AtanPositive.lo = N3.frac (8697784144024044057917679083143955325219226090786412045334888230292176722074604557885595821325964140397611434372299739220105382285130321129782763725268029708512183202539544609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fc6088da295cea1e
  have hBridge10 : q11EdgeS004G037082P06AtanPositive.hi = N3.frac (8697784144037454615962080839015004534346894076227669265701221810419299763451012185559346711297054820427965076495579220416516160006392550171874495665834731814795246953015107551) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_37567bf8349df46b
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (648580711398 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (8697784144024044057917679083143955325219226090786412045334888230292176722074604557885595821325964140397611434372299739220105382285130321129782763725268029708512183202539544609 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 11320688150621873486088597885510771122787537881581703527616692278235075978684005906848318248799618653434744809110400468779894900276695919082590423133056940151779390051355459584 rfl
  have hInt13 : (8697784144024044057917679083143955325219226090786412045334888230292176722074604557885595821325964140397611434372299739220105382285130321129782763725268029708512183202539544609 : Int) * 1099511627776 < ((648580711398 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3424299842646297567385815103849149258372326214819281816610793689353958707220850625623371882082416622451424259542193871081124231834244833926127929393287251848220609948644540415 rfl
  have hBridge14 : (rdn q11EdgeS004G037082P06AtanPositive.lo) = N3.frac (648580711398) 1099511627776 := root129_rdn_cert (648580711398 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((648580711400 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (8697784144037454615962080839015004534346894076227669265701221810419299763451012185559346711297054820427965076495579220416516160006392550171874495665834731814795246953015107551 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 11320764662138408314504065577110514413027069778081291897971986542255791519647534674019215300194493517445758974104204309974025227582176571957417991390091929457545094519718936575 rfl
  have hInt17 : (8697784144037454615962080839015004534346894076227669265701221810419299763451012185559346711297054820427965076495579220416516160006392550171874495665834731814795246953015107551 : Int) * 1099511627776 ≤ (648580711400 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3424223331129762738970347412249405968132794318319693446255499425333243166257321858452474830687541758440410094548390029886993904528764181051300361136252262542454905480281063424 rfl
  have hBridge18 : (rup q11EdgeS004G037082P06AtanPositive.hi) = N3.frac (648580711400) 1099511627776 := root129_rup_cert (648580711400 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G037082P06AtanValue.lo = N3.frac (324290355699) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G037082P06AtanValue.hi = N3.frac (81072588925) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (648580711398 : Int) * 549755813888 = (324290355699 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G037082P06AtanPositive.lo) = q11EdgeS004G037082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (648580711400 : Int) * 137438953472 = (81072588925 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G037082P06AtanPositive.hi) = q11EdgeS004G037082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G037082P06 : EV := ⟨⟨((35941840333 : Rat) / 549755813888), ((71883680675 : Rat) / 1099511627776)⟩, ⟨((234951602237 : Rat) / 1099511627776), ((469903204493 : Rat) / 2199023255552)⟩, ⟨((324290355699 : Rat) / 549755813888), ((81072588925 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS004G037082P06AtU_exact : edge q11EdgeS004G037082P06U q11EdgeS004G037082Y = q11EdgeS004G037082P06 := by
  refine q11Edge082_exact q11EdgeS004G037082P06U q11EdgeS004G037082Y q11EdgeS004G037082P06LogArgument q11EdgeS004G037082P06AtanArgument q11EdgeS004G037082P06LogValue q11EdgeS004G037082P06AtanValue q11EdgeS004G037082P06
    q11EdgeS004G037082P06LogArgument_exact q11EdgeS004G037082P06AtanArgument_exact q11EdgeS004G037082P06LogValue_exact q11EdgeS004G037082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G037082P06U = N3.frac (4787817067108048376721) (6951124093976657645000) := rfl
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
  have hInt18 : (0 : Int) * 6951124093976657645000 ≤ (4787817067108048376721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4787817067108048376721 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G037082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1390224818795331529 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1390224818795331528 rfl
  have hInt22 : (0 : Int) * 1390224818795331529 ≤ (1430516680170000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1430516680170000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G037082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G037082P06LogValue.lo = N3.frac (234951602237) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G037082P06LogValue.hi = N3.frac (469903204493) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (234951602237 : Int) * (1099511627776 : Int) = (234951602237 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082P06LogValue.lo) = N3.frac (234951602237) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (469903204493 : Int) * (2199023255552 : Int) = (469903204493 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082P06LogValue.hi) = N3.frac (469903204493) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G037082P06AtanValue.lo = N3.frac (324290355699) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G037082P06AtanValue.hi = N3.frac (81072588925) (137438953472) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((234951602237 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-864560025539 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082P06LogValue.lo) - (1 : Rat)) = N3.frac (-864560025539) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (6951124093976657645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (7642841767441248044201824747520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4787817067108048376721 : Int) * (-864560025539 : Int) * (7642841767441248044201824747520000 : Int) = (-4139355245814994381450355253077619 : Int) * 6951124093976657645000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G037082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082P06LogValue.lo) - (1 : Rat))) = N3.frac (-4139355245814994381450355253077619) (7642841767441248044201824747520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1390224818795331529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (5970970130813475034532675584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1430516680170000000 : Int) * (324290355699 : Int) * (5970970130813475034532675584 : Int) = (3624240336294389998350234375 : Int) * 1390224818795331529 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G037082Y * q11EdgeS004G037082P06AtanValue.lo) = N3.frac (3624240336294389998350234375) (5970970130813475034532675584) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (7642841767441248044201824747520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (5970970130813475034532675584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (7642841767441248044201824747520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-4139355245814994381450355253077619 : Int) * 5970970130813475034532675584 + (3624240336294389998350234375 : Int) * 7642841767441248044201824747520000) * (7642841767441248044201824747520000 : Int) = (499672384641824816437944746922381 : Int) * 7642841767441248044201824747520000 * 5970970130813475034532675584 := rfl
  have hBridge57 : ((q11EdgeS004G037082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS004G037082Y * q11EdgeS004G037082P06AtanValue.lo)) = N3.frac (499672384641824816437944746922381) (7642841767441248044201824747520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((469903204493 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1729120051059 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082P06LogValue.hi) - (1 : Rat)) = N3.frac (-1729120051059) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (6951124093976657645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (15285683534882496088403649495040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (4787817067108048376721 : Int) * (-1729120051059 : Int) * (15285683534882496088403649495040000 : Int) = (-8278710491539020238625657586997539 : Int) * 6951124093976657645000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G037082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082P06LogValue.hi) - (1 : Rat))) = N3.frac (-8278710491539020238625657586997539) (15285683534882496088403649495040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1390224818795331529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1492742532703368758633168896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1430516680170000000 : Int) * (81072588925 : Int) * (1492742532703368758633168896 : Int) = (906060084076391477478515625 : Int) * 1390224818795331529 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS004G037082Y * q11EdgeS004G037082P06AtanValue.hi) = N3.frac (906060084076391477478515625) (1492742532703368758633168896) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (15285683534882496088403649495040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1492742532703368758633168896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (15285683534882496088403649495040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-8278710491539020238625657586997539 : Int) * 1492742532703368758633168896 + (906060084076391477478515625 : Int) * 15285683534882496088403649495040000) * (15285683534882496088403649495040000 : Int) = (999344769403228490754342413002461 : Int) * 15285683534882496088403649495040000 * 1492742532703368758633168896 := rfl
  have hBridge77 : ((q11EdgeS004G037082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS004G037082Y * q11EdgeS004G037082P06AtanValue.hi)) = N3.frac (999344769403228490754342413002461) (15285683534882496088403649495040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (7642841767441248044201824747520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (71883680666 : Int) * 7642841767441248044201824747520000 ≤ (499672384641824816437944746922381 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 734676326816007775351744187334656 rfl
  have hInt80 : (499672384641824816437944746922381 : Int) * 1099511627776 < ((71883680666 : Int)+1) * 7642841767441248044201824747520000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6908165440625240268850080560185343 rfl
  have hBridge81 : (rdn ((q11EdgeS004G037082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS004G037082Y * q11EdgeS004G037082P06AtanValue.lo))) = N3.frac (71883680666) 1099511627776 := root129_rdn_cert (71883680666 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (15285683534882496088403649495040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((71883680675 : Int)-1) * 15285683534882496088403649495040000 < (999344769403228490754342413002461 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10662229048104777943134854746996735 rfl
  have hInt84 : (999344769403228490754342413002461 : Int) * 1099511627776 ≤ (71883680675 : Int) * 15285683534882496088403649495040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4623454486777718145268794748043264 rfl
  have hBridge85 : (rup ((q11EdgeS004G037082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS004G037082Y * q11EdgeS004G037082P06AtanValue.hi))) = N3.frac (71883680675) 1099511627776 := root129_rup_cert (71883680675 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G037082P06.g.lo = N3.frac (35941840333) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (71883680666 : Int) * 549755813888 = (35941840333 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G037082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS004G037082Y * q11EdgeS004G037082P06AtanValue.lo))) = q11EdgeS004G037082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G037082P06.g.hi = N3.frac (71883680675) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (71883680675 : Int) * 1099511627776 = (71883680675 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G037082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS004G037082Y * q11EdgeS004G037082P06AtanValue.hi))) = q11EdgeS004G037082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G037082P06.l.lo = N3.frac (234951602237) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (234951602237 : Int) * 1099511627776 = (234951602237 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082P06LogValue.lo) = q11EdgeS004G037082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G037082P06.l.hi = N3.frac (469903204493) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (469903204493 : Int) * 2199023255552 = (469903204493 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082P06LogValue.hi) = q11EdgeS004G037082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G037082P06.a.lo = N3.frac (324290355699) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (324290355699 : Int) * 549755813888 = (324290355699 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G037082P06AtanValue.lo = q11EdgeS004G037082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G037082P06.a.hi = N3.frac (81072588925) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (81072588925 : Int) * 137438953472 = (81072588925 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS004G037082P06AtanValue.hi = q11EdgeS004G037082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G037082P06_exact : edge (q11EdgeS004G037082X - pinnedEdge 6) q11EdgeS004G037082Y = q11EdgeS004G037082P06 := by
  rw [q11EdgeS004G037082P06U_exact]
  exact q11EdgeS004G037082P06AtU_exact

end Li2Lean.P0.Q11Data
end
