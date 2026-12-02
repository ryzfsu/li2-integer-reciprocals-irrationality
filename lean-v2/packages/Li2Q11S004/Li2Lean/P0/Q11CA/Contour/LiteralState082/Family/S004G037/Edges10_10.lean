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
def q11EdgeS004G037082F01U : Rat := ((22165627302049692489221 : Rat) / 6951124093976657645000)
def q11EdgeS004G037082F01LogArgument : Rat := ((542474482999485681376287645966968979201186841 : Rat) / 48318126169862809623498142125536946025000000)
def q11EdgeS004G037082F01AtanArgument : Rat := ((22165627302049692489221 : Rat) / 7152583400850000000000)
theorem q11EdgeS004G037082F01U_exact : q11EdgeS004G037082X + frequencyEdge 1 = q11EdgeS004G037082F01U := by
  have hBridge1 : q11EdgeS004G037082X = N3.frac (11738941161084706021721) (6951124093976657645000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (6951124093976657645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6951124093976657645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11738941161084706021721 : Int) * 2 + (3 : Int) * 6951124093976657645000) * (6951124093976657645000 : Int) = (22165627302049692489221 : Int) * 6951124093976657645000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G037082X + frequencyEdge 1) = N3.frac (22165627302049692489221) (6951124093976657645000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G037082F01U = N3.frac (22165627302049692489221) (6951124093976657645000) := rfl
  have hInt9 : (6951124093976657645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6951124093976657645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (22165627302049692489221 : Int) * 6951124093976657645000 = (22165627302049692489221 : Int) * 6951124093976657645000 := rfl
  have hBridge12 : (q11EdgeS004G037082X + frequencyEdge 1) = q11EdgeS004G037082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G037082F01LogArgument_exact : q11EdgeS004G037082F01U ^ 2 + q11EdgeS004G037082Y ^ 2 = q11EdgeS004G037082F01LogArgument := by
  have hBridge1 : q11EdgeS004G037082F01U = N3.frac (22165627302049692489221) (6951124093976657645000) := rfl
  have hInt2 : (6951124093976657645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (6951124093976657645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (48318126169862809623498142125536946025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (22165627302049692489221 : Int) * (22165627302049692489221 : Int) * (48318126169862809623498142125536946025000000 : Int) = (491315033693370729595565145966968979201186841 : Int) * 6951124093976657645000 * 6951124093976657645000 := rfl
  have hBridge6 : (q11EdgeS004G037082F01U * q11EdgeS004G037082F01U) = N3.frac (491315033693370729595565145966968979201186841) (48318126169862809623498142125536946025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082F01U ^ 2) = (q11EdgeS004G037082F01U * q11EdgeS004G037082F01U) := pow_two q11EdgeS004G037082F01U
  have hBridge8 : (q11EdgeS004G037082F01U ^ 2) = N3.frac (491315033693370729595565145966968979201186841) (48318126169862809623498142125536946025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((491315033693370729595565145966968979201186841 : Int) * 1932725046794512384939925685021477841 + (2046377972244598071228900000000000000 : Int) * 48318126169862809623498142125536946025000000) * (48318126169862809623498142125536946025000000 : Int) = (542474482999485681376287645966968979201186841 : Int) * 48318126169862809623498142125536946025000000 * 1932725046794512384939925685021477841 := rfl
  have hBridge21 : ((q11EdgeS004G037082F01U ^ 2) + (q11EdgeS004G037082Y ^ 2)) = N3.frac (542474482999485681376287645966968979201186841) (48318126169862809623498142125536946025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G037082F01LogArgument = N3.frac (542474482999485681376287645966968979201186841) (48318126169862809623498142125536946025000000) := rfl
  have hInt23 : (48318126169862809623498142125536946025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (48318126169862809623498142125536946025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (542474482999485681376287645966968979201186841 : Int) * 48318126169862809623498142125536946025000000 = (542474482999485681376287645966968979201186841 : Int) * 48318126169862809623498142125536946025000000 := rfl
  have hBridge26 : ((q11EdgeS004G037082F01U ^ 2) + (q11EdgeS004G037082Y ^ 2)) = q11EdgeS004G037082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G037082F01AtanArgument_exact : q11EdgeS004G037082F01U / q11EdgeS004G037082Y = q11EdgeS004G037082F01AtanArgument := by
  have hBridge1 : q11EdgeS004G037082F01U = N3.frac (22165627302049692489221) (6951124093976657645000) := rfl
  have hBridge2 : q11EdgeS004G037082Y = N3.frac (1430516680170000000) (1390224818795331529) := rfl
  have hInt3 : (6951124093976657645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1390224818795331529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7152583400850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1430516680170000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (22165627302049692489221 : Int) * 1390224818795331529 * (7152583400850000000000 : Int) = (22165627302049692489221 : Int) * 6951124093976657645000 * (1430516680170000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G037082F01U / q11EdgeS004G037082Y) = N3.frac (22165627302049692489221) (7152583400850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G037082F01AtanArgument = N3.frac (22165627302049692489221) (7152583400850000000000) := rfl
  have hInt10 : (7152583400850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7152583400850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (22165627302049692489221 : Int) * 7152583400850000000000 = (22165627302049692489221 : Int) * 7152583400850000000000 := rfl
  have hBridge13 : (q11EdgeS004G037082F01U / q11EdgeS004G037082Y) = q11EdgeS004G037082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G037082F01LogK : Int := 4
def q11EdgeS004G037082F01LogDown : Rat := ((771523350953 : Rat) / 1099511627776)
def q11EdgeS004G037082F01LogUp : Rat := ((385761675477 : Rat) / 549755813888)
def q11EdgeS004G037082F01LogY : Rat := ((-327988276823 : Rat) / 1871034978729)
theorem q11EdgeS004G037082F01LogK_exact : logRed q11EdgeS004G037082F01LogArgument = q11EdgeS004G037082F01LogK := by
  have hBridge1 : q11EdgeS004G037082F01LogArgument = N3.frac (542474482999485681376287645966968979201186841) (48318126169862809623498142125536946025000000) := rfl
  have hInt2 : (48318126169862809623498142125536946025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-9198097920175594851812027032847356918545239 : Int) * 542474482999485681376287645966968979201186841 + (103268355156912488312164594033196923295852958 : Int) * 48318126169862809623498142125536946025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G037082F01LogArgument.num = (542474482999485681376287645966968979201186841 : Int) ∧ q11EdgeS004G037082F01LogArgument.den = (48318126169862809623498142125536946025000000 : Nat) := N3.canonical hInt2 (-9198097920175594851812027032847356918545239) (103268355156912488312164594033196923295852958) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 542474482999485681376287645966968979201186841 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (542474482999485681376287645966968979201186841 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 542474482999485681376287645966968979201186841 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 145 ≤ 48318126169862809623498142125536946025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (48318126169862809623498142125536946025000000 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 48318126169862809623498142125536946025000000 = 145 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (48318126169862809623498142125536946025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (386545009358902476987985137004295568200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (542474482999485681376287645966968979201186841 : Int) * 1 * (386545009358902476987985137004295568200000000 : Int) = (542474482999485681376287645966968979201186841 : Int) * 48318126169862809623498142125536946025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS004G037082F01LogArgument / pow2z (3 : Int)) = N3.frac (542474482999485681376287645966968979201186841) (386545009358902476987985137004295568200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (386545009358902476987985137004295568200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 386545009358902476987985137004295568199999999 rfl
  have hInt41 : (4 : Int) * 386545009358902476987985137004295568200000000 < (542474482999485681376287645966968979201186841 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 81243411562847136176922389883724664803560522 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS004G037082F01LogArgument / pow2z (3 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (148 : Int) - 145 = 3 := rfl
  have he : (Nat.log2 q11EdgeS004G037082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G037082F01LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 542474482999485681376287645966968979201186841 : Int) - (Nat.log2 48318126169862809623498142125536946025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS004G037082F01LogArgument (3) he hBridge42
theorem q11EdgeS004G037082F01LogDown_exact : rdn (q11EdgeS004G037082F01LogArgument / pow2z q11EdgeS004G037082F01LogK) = q11EdgeS004G037082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G037082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS004G037082F01LogK]
  have hBridge8 : pow2z q11EdgeS004G037082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082F01LogArgument = N3.frac (542474482999485681376287645966968979201186841) (48318126169862809623498142125536946025000000) := rfl
  have hInt10 : (48318126169862809623498142125536946025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (773090018717804953975970274008591136400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (542474482999485681376287645966968979201186841 : Int) * 1 * (773090018717804953975970274008591136400000000 : Int) = (542474482999485681376287645966968979201186841 : Int) * 48318126169862809623498142125536946025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS004G037082F01LogArgument / pow2z q11EdgeS004G037082F01LogK) = N3.frac (542474482999485681376287645966968979201186841) (773090018717804953975970274008591136400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (773090018717804953975970274008591136400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (771523350953 : Int) * 773090018717804953975970274008591136400000000 ≤ (542474482999485681376287645966968979201186841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 230169924641991142515430384571738749821295616 rfl
  have hInt18 : (542474482999485681376287645966968979201186841 : Int) * 1099511627776 < ((771523350953 : Int)+1) * 773090018717804953975970274008591136400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 542920094075813811460539889436852386578704383 rfl
  have hBridge19 : (rdn (q11EdgeS004G037082F01LogArgument / pow2z q11EdgeS004G037082F01LogK)) = N3.frac (771523350953) 1099511627776 := root129_rdn_cert (771523350953 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G037082F01LogDown = N3.frac (771523350953) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (771523350953 : Int) * 1099511627776 = (771523350953 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G037082F01LogArgument / pow2z q11EdgeS004G037082F01LogK)) = q11EdgeS004G037082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G037082F01LogUp_exact : rup (q11EdgeS004G037082F01LogArgument / pow2z q11EdgeS004G037082F01LogK) = q11EdgeS004G037082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G037082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS004G037082F01LogK]
  have hBridge8 : pow2z q11EdgeS004G037082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082F01LogArgument = N3.frac (542474482999485681376287645966968979201186841) (48318126169862809623498142125536946025000000) := rfl
  have hInt10 : (48318126169862809623498142125536946025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (773090018717804953975970274008591136400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (542474482999485681376287645966968979201186841 : Int) * 1 * (773090018717804953975970274008591136400000000 : Int) = (542474482999485681376287645966968979201186841 : Int) * 48318126169862809623498142125536946025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS004G037082F01LogArgument / pow2z q11EdgeS004G037082F01LogK) = N3.frac (542474482999485681376287645966968979201186841) (773090018717804953975970274008591136400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (773090018717804953975970274008591136400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((771523350954 : Int)-1) * 773090018717804953975970274008591136400000000 < (542474482999485681376287645966968979201186841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 230169924641991142515430384571738749821295615 rfl
  have hInt18 : (542474482999485681376287645966968979201186841 : Int) * 1099511627776 ≤ (771523350954 : Int) * 773090018717804953975970274008591136400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 542920094075813811460539889436852386578704384 rfl
  have hBridge19 : (rup (q11EdgeS004G037082F01LogArgument / pow2z q11EdgeS004G037082F01LogK)) = N3.frac (771523350954) 1099511627776 := root129_rup_cert (771523350954 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G037082F01LogUp = N3.frac (385761675477) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (771523350954 : Int) * 549755813888 = (385761675477 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G037082F01LogArgument / pow2z q11EdgeS004G037082F01LogK)) = q11EdgeS004G037082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G037082F01LogY_exact : logCoordinate q11EdgeS004G037082F01LogDown = q11EdgeS004G037082F01LogY := by
  have hBridge1 : q11EdgeS004G037082F01LogDown = N3.frac (771523350953) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((771523350953 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-327988276823 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G037082F01LogDown - (1 : Rat)) = N3.frac (-327988276823) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((771523350953 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1871034978729 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G037082F01LogDown + (1 : Rat)) = N3.frac (1871034978729) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1871034978729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1871034978729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-327988276823 : Int) * 1099511627776 * (1871034978729 : Int) = (-327988276823 : Int) * 1099511627776 * (1871034978729 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G037082F01LogDown - (1 : Rat)) / (q11EdgeS004G037082F01LogDown + (1 : Rat))) = N3.frac (-327988276823) (1871034978729) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G037082F01LogDown = ((q11EdgeS004G037082F01LogDown - (1 : Rat)) / (q11EdgeS004G037082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G037082F01LogDown = N3.frac (-327988276823) (1871034978729) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G037082F01LogY = N3.frac (-327988276823) (1871034978729) := rfl
  have hInt23 : (1871034978729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1871034978729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-327988276823 : Int) * 1871034978729 = (-327988276823 : Int) * 1871034978729 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G037082F01LogDown = q11EdgeS004G037082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G037082F01LogH0 : Rat := ((9740234256706173758121076911904937532496182503575032027109031716222603392773618050295182713656151862869381664351766249570972 : Rat) / 9639633033239987210342684796854728976639042528978782864041034679341177441123574385861616189702205895624724421650736766308685)
def q11EdgeS004G037082F01LogH1 : Rat := ((935161502709793590605781889369185766707191277696730357890835741300467886198572132377049841774228703 : Rat) / 2753573592239607581007287710193984271254971847044766504508167615316570669955890255834839466019788285)
def q11EdgeS004G037082F01LogH2 : Rat := ((160849899692782795803141971263018870081111664922709812626478678370128995552 : Rat) / 786561843353790654254490866157310048386651622111811367884646061121144403885)
def q11EdgeS004G037082F01LogH3 : Rat := ((6576784481256366713935976016811370196876914102395 : Rat) / 44936480736431866534051142197264603333978685183097)
def q11EdgeS004G037082F01LogH4 : Rat := ((1462099170203763415472956 : Rat) / 12836163602633908102336617)
def q11EdgeS004G037082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G037082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G037082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G037082F01LogP1 : Rat := ((107576309733320878973329 : Rat) / 3500771891627429482455441)
def q11EdgeS004G037082F01LogP2 : Rat := ((11572662415839388482932398063537838673093342241 : Rat) / 12255403837208690872923038781072164545630550504481)
def q11EdgeS004G037082F01LogP3 : Rat := ((1244944316485499524655926286027758481592015087520954154967877308090289 : Rat) / 42903373273843126595699501790398729911999179387916983702798876061153331121)
def q11EdgeS004G037082F01LogP4 : Rat := ((133926515390981551321735837136725807800096485133931685049245651809683765429077285159954902081 : Rat) / 150194923213069504418579329646944596613907555293350900245900051744540218361230377590991243601079361)
def q11EdgeS004G037082F01LogP5 : Rat := ((14407320301204597162636078628240157687780385760259938079137173107241837642138744410313114177003263150896692005597649 : Rat) / 525798165449453847836873716192076125998493228853388156220420073418609678606740421046997246711029412488621332090040187253201)
def q11EdgeS004G037082F01LogP6 : Rat := ((1549886351149547603517904359451626655478908108292849818104237379637688599987627090921090796631250832069109617741020206737116212532176103521 : Rat) / 1840699438274716682633089826163592864990182342339808099669631932680554238911645487601091385960675811175802777727606928537016640728969899194667116641)
theorem q11EdgeS004G037082F01LogH6_exact : hsum (q11EdgeS004G037082F01LogY ^ 2) 6 0 = q11EdgeS004G037082F01LogH6 := by
  have hBridge1 : q11EdgeS004G037082F01LogY = N3.frac (-327988276823) (1871034978729) := rfl
  have hInt2 : (1871034978729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1871034978729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3500771891627429482455441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-327988276823 : Int) * (-327988276823 : Int) * (3500771891627429482455441 : Int) = (107576309733320878973329 : Int) * 1871034978729 * 1871034978729 := rfl
  have hBridge6 : (q11EdgeS004G037082F01LogY * q11EdgeS004G037082F01LogY) = N3.frac (107576309733320878973329) (3500771891627429482455441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082F01LogY ^ 2) = (q11EdgeS004G037082F01LogY * q11EdgeS004G037082F01LogY) := pow_two q11EdgeS004G037082F01LogY
  have hBridge8 : (q11EdgeS004G037082F01LogY ^ 2) = N3.frac (107576309733320878973329) (3500771891627429482455441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G037082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G037082F01LogH5_exact : hsum (q11EdgeS004G037082F01LogY ^ 2) 5 1 = q11EdgeS004G037082F01LogH5 := by
  have hBridge1 : q11EdgeS004G037082F01LogY = N3.frac (-327988276823) (1871034978729) := rfl
  have hInt2 : (1871034978729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1871034978729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3500771891627429482455441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-327988276823 : Int) * (-327988276823 : Int) * (3500771891627429482455441 : Int) = (107576309733320878973329 : Int) * 1871034978729 * 1871034978729 := rfl
  have hBridge6 : (q11EdgeS004G037082F01LogY * q11EdgeS004G037082F01LogY) = N3.frac (107576309733320878973329) (3500771891627429482455441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082F01LogY ^ 2) = (q11EdgeS004G037082F01LogY * q11EdgeS004G037082F01LogY) := pow_two q11EdgeS004G037082F01LogY
  have hBridge8 : (q11EdgeS004G037082F01LogY ^ 2) = N3.frac (107576309733320878973329) (3500771891627429482455441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G037082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3500771891627429482455441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (107576309733320878973329 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3500771891627429482455441 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G037082F01LogY ^ 2) * q11EdgeS004G037082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G037082F01LogY ^ 2) * q11EdgeS004G037082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G037082F01LogY ^ 2) * q11EdgeS004G037082F01LogH6)) = q11EdgeS004G037082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G037082F01LogY ^ 2) 5 0 q11EdgeS004G037082F01LogH6 q11EdgeS004G037082F01LogH5 q11EdgeS004G037082F01LogH6_exact hBridge32
theorem q11EdgeS004G037082F01LogH4_exact : hsum (q11EdgeS004G037082F01LogY ^ 2) 4 2 = q11EdgeS004G037082F01LogH4 := by
  have hBridge1 : q11EdgeS004G037082F01LogY = N3.frac (-327988276823) (1871034978729) := rfl
  have hInt2 : (1871034978729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1871034978729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3500771891627429482455441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-327988276823 : Int) * (-327988276823 : Int) * (3500771891627429482455441 : Int) = (107576309733320878973329 : Int) * 1871034978729 * 1871034978729 := rfl
  have hBridge6 : (q11EdgeS004G037082F01LogY * q11EdgeS004G037082F01LogY) = N3.frac (107576309733320878973329) (3500771891627429482455441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082F01LogY ^ 2) = (q11EdgeS004G037082F01LogY * q11EdgeS004G037082F01LogY) := pow_two q11EdgeS004G037082F01LogY
  have hBridge8 : (q11EdgeS004G037082F01LogY ^ 2) = N3.frac (107576309733320878973329) (3500771891627429482455441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082F01LogH4 = N3.frac (1462099170203763415472956) (12836163602633908102336617) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G037082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3500771891627429482455441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (38508490807901724307009851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (107576309733320878973329 : Int) * (1 : Int) * (38508490807901724307009851 : Int) = (107576309733320878973329 : Int) * 3500771891627429482455441 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G037082F01LogY ^ 2) * q11EdgeS004G037082F01LogH5) = N3.frac (107576309733320878973329) (38508490807901724307009851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (38508490807901724307009851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12836163602633908102336617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 38508490807901724307009851 + (107576309733320878973329 : Int) * 9) * (12836163602633908102336617 : Int) = (1462099170203763415472956 : Int) * 9 * 38508490807901724307009851 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G037082F01LogY ^ 2) * q11EdgeS004G037082F01LogH5)) = N3.frac (1462099170203763415472956) (12836163602633908102336617) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12836163602633908102336617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12836163602633908102336617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1462099170203763415472956 : Int) * 12836163602633908102336617 = (1462099170203763415472956 : Int) * 12836163602633908102336617 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G037082F01LogY ^ 2) * q11EdgeS004G037082F01LogH5)) = q11EdgeS004G037082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G037082F01LogY ^ 2) 4 1 q11EdgeS004G037082F01LogH5 q11EdgeS004G037082F01LogH4 q11EdgeS004G037082F01LogH5_exact hBridge32
theorem q11EdgeS004G037082F01LogH3_exact : hsum (q11EdgeS004G037082F01LogY ^ 2) 3 3 = q11EdgeS004G037082F01LogH3 := by
  have hBridge1 : q11EdgeS004G037082F01LogY = N3.frac (-327988276823) (1871034978729) := rfl
  have hInt2 : (1871034978729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1871034978729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3500771891627429482455441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-327988276823 : Int) * (-327988276823 : Int) * (3500771891627429482455441 : Int) = (107576309733320878973329 : Int) * 1871034978729 * 1871034978729 := rfl
  have hBridge6 : (q11EdgeS004G037082F01LogY * q11EdgeS004G037082F01LogY) = N3.frac (107576309733320878973329) (3500771891627429482455441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082F01LogY ^ 2) = (q11EdgeS004G037082F01LogY * q11EdgeS004G037082F01LogY) := pow_two q11EdgeS004G037082F01LogY
  have hBridge8 : (q11EdgeS004G037082F01LogY ^ 2) = N3.frac (107576309733320878973329) (3500771891627429482455441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082F01LogH3 = N3.frac (6576784481256366713935976016811370196876914102395) (44936480736431866534051142197264603333978685183097) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G037082F01LogH4 = N3.frac (1462099170203763415472956) (12836163602633908102336617) := rfl
  have hInt19 : (3500771891627429482455441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12836163602633908102336617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (44936480736431866534051142197264603333978685183097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (107576309733320878973329 : Int) * (1462099170203763415472956 : Int) * (44936480736431866534051142197264603333978685183097 : Int) = (157287233194671494785812845773569720594244790524 : Int) * 3500771891627429482455441 * 12836163602633908102336617 := rfl
  have hBridge23 : ((q11EdgeS004G037082F01LogY ^ 2) * q11EdgeS004G037082F01LogH4) = N3.frac (157287233194671494785812845773569720594244790524) (44936480736431866534051142197264603333978685183097) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (44936480736431866534051142197264603333978685183097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (44936480736431866534051142197264603333978685183097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 44936480736431866534051142197264603333978685183097 + (157287233194671494785812845773569720594244790524 : Int) * 7) * (44936480736431866534051142197264603333978685183097 : Int) = (6576784481256366713935976016811370196876914102395 : Int) * 7 * 44936480736431866534051142197264603333978685183097 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G037082F01LogY ^ 2) * q11EdgeS004G037082F01LogH4)) = N3.frac (6576784481256366713935976016811370196876914102395) (44936480736431866534051142197264603333978685183097) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (44936480736431866534051142197264603333978685183097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (44936480736431866534051142197264603333978685183097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6576784481256366713935976016811370196876914102395 : Int) * 44936480736431866534051142197264603333978685183097 = (6576784481256366713935976016811370196876914102395 : Int) * 44936480736431866534051142197264603333978685183097 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G037082F01LogY ^ 2) * q11EdgeS004G037082F01LogH4)) = q11EdgeS004G037082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G037082F01LogY ^ 2) 3 2 q11EdgeS004G037082F01LogH4 q11EdgeS004G037082F01LogH3 q11EdgeS004G037082F01LogH4_exact hBridge32
theorem q11EdgeS004G037082F01LogH2_exact : hsum (q11EdgeS004G037082F01LogY ^ 2) 2 4 = q11EdgeS004G037082F01LogH2 := by
  have hBridge1 : q11EdgeS004G037082F01LogY = N3.frac (-327988276823) (1871034978729) := rfl
  have hInt2 : (1871034978729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1871034978729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3500771891627429482455441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-327988276823 : Int) * (-327988276823 : Int) * (3500771891627429482455441 : Int) = (107576309733320878973329 : Int) * 1871034978729 * 1871034978729 := rfl
  have hBridge6 : (q11EdgeS004G037082F01LogY * q11EdgeS004G037082F01LogY) = N3.frac (107576309733320878973329) (3500771891627429482455441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082F01LogY ^ 2) = (q11EdgeS004G037082F01LogY * q11EdgeS004G037082F01LogY) := pow_two q11EdgeS004G037082F01LogY
  have hBridge8 : (q11EdgeS004G037082F01LogY ^ 2) = N3.frac (107576309733320878973329) (3500771891627429482455441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082F01LogH2 = N3.frac (160849899692782795803141971263018870081111664922709812626478678370128995552) (786561843353790654254490866157310048386651622111811367884646061121144403885) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G037082F01LogH3 = N3.frac (6576784481256366713935976016811370196876914102395) (44936480736431866534051142197264603333978685183097) := rfl
  have hInt19 : (3500771891627429482455441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (44936480736431866534051142197264603333978685183097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (157312368670758130850898173231462009677330324422362273576929212224228880777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (107576309733320878973329 : Int) * (6576784481256366713935976016811370196876914102395 : Int) * (157312368670758130850898173231462009677330324422362273576929212224228880777 : Int) = (707506204404932990448759606311372080756268100069507809909893229180022955 : Int) * 3500771891627429482455441 * 44936480736431866534051142197264603333978685183097 := rfl
  have hBridge23 : ((q11EdgeS004G037082F01LogY ^ 2) * q11EdgeS004G037082F01LogH3) = N3.frac (707506204404932990448759606311372080756268100069507809909893229180022955) (157312368670758130850898173231462009677330324422362273576929212224228880777) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (157312368670758130850898173231462009677330324422362273576929212224228880777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (786561843353790654254490866157310048386651622111811367884646061121144403885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 157312368670758130850898173231462009677330324422362273576929212224228880777 + (707506204404932990448759606311372080756268100069507809909893229180022955 : Int) * 5) * (786561843353790654254490866157310048386651622111811367884646061121144403885 : Int) = (160849899692782795803141971263018870081111664922709812626478678370128995552 : Int) * 5 * 157312368670758130850898173231462009677330324422362273576929212224228880777 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G037082F01LogY ^ 2) * q11EdgeS004G037082F01LogH3)) = N3.frac (160849899692782795803141971263018870081111664922709812626478678370128995552) (786561843353790654254490866157310048386651622111811367884646061121144403885) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (786561843353790654254490866157310048386651622111811367884646061121144403885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (786561843353790654254490866157310048386651622111811367884646061121144403885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (160849899692782795803141971263018870081111664922709812626478678370128995552 : Int) * 786561843353790654254490866157310048386651622111811367884646061121144403885 = (160849899692782795803141971263018870081111664922709812626478678370128995552 : Int) * 786561843353790654254490866157310048386651622111811367884646061121144403885 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G037082F01LogY ^ 2) * q11EdgeS004G037082F01LogH3)) = q11EdgeS004G037082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G037082F01LogY ^ 2) 2 3 q11EdgeS004G037082F01LogH3 q11EdgeS004G037082F01LogH2 q11EdgeS004G037082F01LogH3_exact hBridge32
theorem q11EdgeS004G037082F01LogH1_exact : hsum (q11EdgeS004G037082F01LogY ^ 2) 1 5 = q11EdgeS004G037082F01LogH1 := by
  have hBridge1 : q11EdgeS004G037082F01LogY = N3.frac (-327988276823) (1871034978729) := rfl
  have hInt2 : (1871034978729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1871034978729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3500771891627429482455441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-327988276823 : Int) * (-327988276823 : Int) * (3500771891627429482455441 : Int) = (107576309733320878973329 : Int) * 1871034978729 * 1871034978729 := rfl
  have hBridge6 : (q11EdgeS004G037082F01LogY * q11EdgeS004G037082F01LogY) = N3.frac (107576309733320878973329) (3500771891627429482455441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082F01LogY ^ 2) = (q11EdgeS004G037082F01LogY * q11EdgeS004G037082F01LogY) := pow_two q11EdgeS004G037082F01LogY
  have hBridge8 : (q11EdgeS004G037082F01LogY ^ 2) = N3.frac (107576309733320878973329) (3500771891627429482455441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082F01LogH1 = N3.frac (935161502709793590605781889369185766707191277696730357890835741300467886198572132377049841774228703) (2753573592239607581007287710193984271254971847044766504508167615316570669955890255834839466019788285) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G037082F01LogH2 = N3.frac (160849899692782795803141971263018870081111664922709812626478678370128995552) (786561843353790654254490866157310048386651622111811367884646061121144403885) := rfl
  have hInt19 : (3500771891627429482455441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (786561843353790654254490866157310048386651622111811367884646061121144403885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2753573592239607581007287710193984271254971847044766504508167615316570669955890255834839466019788285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (107576309733320878973329 : Int) * (160849899692782795803141971263018870081111664922709812626478678370128995552 : Int) * (2753573592239607581007287710193984271254971847044766504508167615316570669955890255834839466019788285 : Int) = (17303638629924396936685985971191009622200662015141523054779869528277662879942047098770019767632608 : Int) * 3500771891627429482455441 * 786561843353790654254490866157310048386651622111811367884646061121144403885 := rfl
  have hBridge23 : ((q11EdgeS004G037082F01LogY ^ 2) * q11EdgeS004G037082F01LogH2) = N3.frac (17303638629924396936685985971191009622200662015141523054779869528277662879942047098770019767632608) (2753573592239607581007287710193984271254971847044766504508167615316570669955890255834839466019788285) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2753573592239607581007287710193984271254971847044766504508167615316570669955890255834839466019788285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2753573592239607581007287710193984271254971847044766504508167615316570669955890255834839466019788285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2753573592239607581007287710193984271254971847044766504508167615316570669955890255834839466019788285 + (17303638629924396936685985971191009622200662015141523054779869528277662879942047098770019767632608 : Int) * 3) * (2753573592239607581007287710193984271254971847044766504508167615316570669955890255834839466019788285 : Int) = (935161502709793590605781889369185766707191277696730357890835741300467886198572132377049841774228703 : Int) * 3 * 2753573592239607581007287710193984271254971847044766504508167615316570669955890255834839466019788285 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G037082F01LogY ^ 2) * q11EdgeS004G037082F01LogH2)) = N3.frac (935161502709793590605781889369185766707191277696730357890835741300467886198572132377049841774228703) (2753573592239607581007287710193984271254971847044766504508167615316570669955890255834839466019788285) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2753573592239607581007287710193984271254971847044766504508167615316570669955890255834839466019788285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2753573592239607581007287710193984271254971847044766504508167615316570669955890255834839466019788285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (935161502709793590605781889369185766707191277696730357890835741300467886198572132377049841774228703 : Int) * 2753573592239607581007287710193984271254971847044766504508167615316570669955890255834839466019788285 = (935161502709793590605781889369185766707191277696730357890835741300467886198572132377049841774228703 : Int) * 2753573592239607581007287710193984271254971847044766504508167615316570669955890255834839466019788285 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G037082F01LogY ^ 2) * q11EdgeS004G037082F01LogH2)) = q11EdgeS004G037082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G037082F01LogY ^ 2) 1 4 q11EdgeS004G037082F01LogH2 q11EdgeS004G037082F01LogH1 q11EdgeS004G037082F01LogH2_exact hBridge32
theorem q11EdgeS004G037082F01LogH0_exact : hsum (q11EdgeS004G037082F01LogY ^ 2) 0 6 = q11EdgeS004G037082F01LogH0 := by
  have hBridge1 : q11EdgeS004G037082F01LogY = N3.frac (-327988276823) (1871034978729) := rfl
  have hInt2 : (1871034978729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1871034978729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3500771891627429482455441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-327988276823 : Int) * (-327988276823 : Int) * (3500771891627429482455441 : Int) = (107576309733320878973329 : Int) * 1871034978729 * 1871034978729 := rfl
  have hBridge6 : (q11EdgeS004G037082F01LogY * q11EdgeS004G037082F01LogY) = N3.frac (107576309733320878973329) (3500771891627429482455441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082F01LogY ^ 2) = (q11EdgeS004G037082F01LogY * q11EdgeS004G037082F01LogY) := pow_two q11EdgeS004G037082F01LogY
  have hBridge8 : (q11EdgeS004G037082F01LogY ^ 2) = N3.frac (107576309733320878973329) (3500771891627429482455441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082F01LogH0 = N3.frac (9740234256706173758121076911904937532496182503575032027109031716222603392773618050295182713656151862869381664351766249570972) (9639633033239987210342684796854728976639042528978782864041034679341177441123574385861616189702205895624724421650736766308685) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G037082F01LogH1 = N3.frac (935161502709793590605781889369185766707191277696730357890835741300467886198572132377049841774228703) (2753573592239607581007287710193984271254971847044766504508167615316570669955890255834839466019788285) := rfl
  have hInt19 : (3500771891627429482455441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2753573592239607581007287710193984271254971847044766504508167615316570669955890255834839466019788285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9639633033239987210342684796854728976639042528978782864041034679341177441123574385861616189702205895624724421650736766308685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (107576309733320878973329 : Int) * (935161502709793590605781889369185766707191277696730357890835741300467886198572132377049841774228703 : Int) * (9639633033239987210342684796854728976639042528978782864041034679341177441123574385861616189702205895624724421650736766308685 : Int) = (100601223466186547778392115050208555857139974596249163067997036881425951650043664433566523953945967244657242701029483262287 : Int) * 3500771891627429482455441 * 2753573592239607581007287710193984271254971847044766504508167615316570669955890255834839466019788285 := rfl
  have hBridge23 : ((q11EdgeS004G037082F01LogY ^ 2) * q11EdgeS004G037082F01LogH1) = N3.frac (100601223466186547778392115050208555857139974596249163067997036881425951650043664433566523953945967244657242701029483262287) (9639633033239987210342684796854728976639042528978782864041034679341177441123574385861616189702205895624724421650736766308685) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9639633033239987210342684796854728976639042528978782864041034679341177441123574385861616189702205895624724421650736766308685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9639633033239987210342684796854728976639042528978782864041034679341177441123574385861616189702205895624724421650736766308685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9639633033239987210342684796854728976639042528978782864041034679341177441123574385861616189702205895624724421650736766308685 + (100601223466186547778392115050208555857139974596249163067997036881425951650043664433566523953945967244657242701029483262287 : Int) * 1) * (9639633033239987210342684796854728976639042528978782864041034679341177441123574385861616189702205895624724421650736766308685 : Int) = (9740234256706173758121076911904937532496182503575032027109031716222603392773618050295182713656151862869381664351766249570972 : Int) * 1 * 9639633033239987210342684796854728976639042528978782864041034679341177441123574385861616189702205895624724421650736766308685 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G037082F01LogY ^ 2) * q11EdgeS004G037082F01LogH1)) = N3.frac (9740234256706173758121076911904937532496182503575032027109031716222603392773618050295182713656151862869381664351766249570972) (9639633033239987210342684796854728976639042528978782864041034679341177441123574385861616189702205895624724421650736766308685) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9639633033239987210342684796854728976639042528978782864041034679341177441123574385861616189702205895624724421650736766308685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9639633033239987210342684796854728976639042528978782864041034679341177441123574385861616189702205895624724421650736766308685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9740234256706173758121076911904937532496182503575032027109031716222603392773618050295182713656151862869381664351766249570972 : Int) * 9639633033239987210342684796854728976639042528978782864041034679341177441123574385861616189702205895624724421650736766308685 = (9740234256706173758121076911904937532496182503575032027109031716222603392773618050295182713656151862869381664351766249570972 : Int) * 9639633033239987210342684796854728976639042528978782864041034679341177441123574385861616189702205895624724421650736766308685 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G037082F01LogY ^ 2) * q11EdgeS004G037082F01LogH1)) = q11EdgeS004G037082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G037082F01LogY ^ 2) 0 5 q11EdgeS004G037082F01LogH1 q11EdgeS004G037082F01LogH0 q11EdgeS004G037082F01LogH1_exact hBridge32
theorem q11EdgeS004G037082F01LogP0_exact : (q11EdgeS004G037082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G037082F01LogP0 := by
  have hBridge1 : q11EdgeS004G037082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G037082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G037082F01LogP1_exact : (q11EdgeS004G037082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G037082F01LogP1 := by
  have hBridge1 : q11EdgeS004G037082F01LogP1 = N3.frac (107576309733320878973329) (3500771891627429482455441) := rfl
  have hBridge2 : q11EdgeS004G037082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G037082F01LogY = N3.frac (-327988276823) (1871034978729) := rfl
  have hInt4 : (1871034978729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1871034978729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3500771891627429482455441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-327988276823 : Int) * (-327988276823 : Int) * (3500771891627429482455441 : Int) = (107576309733320878973329 : Int) * 1871034978729 * 1871034978729 := rfl
  have hBridge8 : (q11EdgeS004G037082F01LogY * q11EdgeS004G037082F01LogY) = N3.frac (107576309733320878973329) (3500771891627429482455441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082F01LogY ^ 2) = (q11EdgeS004G037082F01LogY * q11EdgeS004G037082F01LogY) := pow_two q11EdgeS004G037082F01LogY
  have hBridge10 : (q11EdgeS004G037082F01LogY ^ 2) = N3.frac (107576309733320878973329) (3500771891627429482455441) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3500771891627429482455441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3500771891627429482455441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (107576309733320878973329 : Int) * (3500771891627429482455441 : Int) = (107576309733320878973329 : Int) * 1 * 3500771891627429482455441 := rfl
  have hBridge15 : (q11EdgeS004G037082F01LogP0 * (q11EdgeS004G037082F01LogY ^ 2)) = N3.frac (107576309733320878973329) (3500771891627429482455441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3500771891627429482455441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3500771891627429482455441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (107576309733320878973329 : Int) * 3500771891627429482455441 = (107576309733320878973329 : Int) * 3500771891627429482455441 := rfl
  have hBridge19 : (q11EdgeS004G037082F01LogP0 * (q11EdgeS004G037082F01LogY ^ 2)) = q11EdgeS004G037082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082F01LogY ^ 2) 0 q11EdgeS004G037082F01LogP0 q11EdgeS004G037082F01LogP1 q11EdgeS004G037082F01LogP0_exact hBridge19
theorem q11EdgeS004G037082F01LogP2_exact : (q11EdgeS004G037082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G037082F01LogP2 := by
  have hBridge1 : q11EdgeS004G037082F01LogP2 = N3.frac (11572662415839388482932398063537838673093342241) (12255403837208690872923038781072164545630550504481) := rfl
  have hBridge2 : q11EdgeS004G037082F01LogP1 = N3.frac (107576309733320878973329) (3500771891627429482455441) := rfl
  have hBridge3 : q11EdgeS004G037082F01LogY = N3.frac (-327988276823) (1871034978729) := rfl
  have hInt4 : (1871034978729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1871034978729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3500771891627429482455441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-327988276823 : Int) * (-327988276823 : Int) * (3500771891627429482455441 : Int) = (107576309733320878973329 : Int) * 1871034978729 * 1871034978729 := rfl
  have hBridge8 : (q11EdgeS004G037082F01LogY * q11EdgeS004G037082F01LogY) = N3.frac (107576309733320878973329) (3500771891627429482455441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082F01LogY ^ 2) = (q11EdgeS004G037082F01LogY * q11EdgeS004G037082F01LogY) := pow_two q11EdgeS004G037082F01LogY
  have hBridge10 : (q11EdgeS004G037082F01LogY ^ 2) = N3.frac (107576309733320878973329) (3500771891627429482455441) := hBridge9.trans hBridge8
  have hInt11 : (3500771891627429482455441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3500771891627429482455441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12255403837208690872923038781072164545630550504481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (107576309733320878973329 : Int) * (107576309733320878973329 : Int) * (12255403837208690872923038781072164545630550504481 : Int) = (11572662415839388482932398063537838673093342241 : Int) * 3500771891627429482455441 * 3500771891627429482455441 := rfl
  have hBridge15 : (q11EdgeS004G037082F01LogP1 * (q11EdgeS004G037082F01LogY ^ 2)) = N3.frac (11572662415839388482932398063537838673093342241) (12255403837208690872923038781072164545630550504481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12255403837208690872923038781072164545630550504481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12255403837208690872923038781072164545630550504481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11572662415839388482932398063537838673093342241 : Int) * 12255403837208690872923038781072164545630550504481 = (11572662415839388482932398063537838673093342241 : Int) * 12255403837208690872923038781072164545630550504481 := rfl
  have hBridge19 : (q11EdgeS004G037082F01LogP1 * (q11EdgeS004G037082F01LogY ^ 2)) = q11EdgeS004G037082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082F01LogY ^ 2) 1 q11EdgeS004G037082F01LogP1 q11EdgeS004G037082F01LogP2 q11EdgeS004G037082F01LogP1_exact hBridge19
theorem q11EdgeS004G037082F01LogP3_exact : (q11EdgeS004G037082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G037082F01LogP3 := by
  have hBridge1 : q11EdgeS004G037082F01LogP3 = N3.frac (1244944316485499524655926286027758481592015087520954154967877308090289) (42903373273843126595699501790398729911999179387916983702798876061153331121) := rfl
  have hBridge2 : q11EdgeS004G037082F01LogP2 = N3.frac (11572662415839388482932398063537838673093342241) (12255403837208690872923038781072164545630550504481) := rfl
  have hBridge3 : q11EdgeS004G037082F01LogY = N3.frac (-327988276823) (1871034978729) := rfl
  have hInt4 : (1871034978729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1871034978729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3500771891627429482455441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-327988276823 : Int) * (-327988276823 : Int) * (3500771891627429482455441 : Int) = (107576309733320878973329 : Int) * 1871034978729 * 1871034978729 := rfl
  have hBridge8 : (q11EdgeS004G037082F01LogY * q11EdgeS004G037082F01LogY) = N3.frac (107576309733320878973329) (3500771891627429482455441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082F01LogY ^ 2) = (q11EdgeS004G037082F01LogY * q11EdgeS004G037082F01LogY) := pow_two q11EdgeS004G037082F01LogY
  have hBridge10 : (q11EdgeS004G037082F01LogY ^ 2) = N3.frac (107576309733320878973329) (3500771891627429482455441) := hBridge9.trans hBridge8
  have hInt11 : (12255403837208690872923038781072164545630550504481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3500771891627429482455441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (42903373273843126595699501790398729911999179387916983702798876061153331121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11572662415839388482932398063537838673093342241 : Int) * (107576309733320878973329 : Int) * (42903373273843126595699501790398729911999179387916983702798876061153331121 : Int) = (1244944316485499524655926286027758481592015087520954154967877308090289 : Int) * 12255403837208690872923038781072164545630550504481 * 3500771891627429482455441 := rfl
  have hBridge15 : (q11EdgeS004G037082F01LogP2 * (q11EdgeS004G037082F01LogY ^ 2)) = N3.frac (1244944316485499524655926286027758481592015087520954154967877308090289) (42903373273843126595699501790398729911999179387916983702798876061153331121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (42903373273843126595699501790398729911999179387916983702798876061153331121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (42903373273843126595699501790398729911999179387916983702798876061153331121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1244944316485499524655926286027758481592015087520954154967877308090289 : Int) * 42903373273843126595699501790398729911999179387916983702798876061153331121 = (1244944316485499524655926286027758481592015087520954154967877308090289 : Int) * 42903373273843126595699501790398729911999179387916983702798876061153331121 := rfl
  have hBridge19 : (q11EdgeS004G037082F01LogP2 * (q11EdgeS004G037082F01LogY ^ 2)) = q11EdgeS004G037082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082F01LogY ^ 2) 2 q11EdgeS004G037082F01LogP2 q11EdgeS004G037082F01LogP3 q11EdgeS004G037082F01LogP2_exact hBridge19
theorem q11EdgeS004G037082F01LogP4_exact : (q11EdgeS004G037082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G037082F01LogP4 := by
  have hBridge1 : q11EdgeS004G037082F01LogP4 = N3.frac (133926515390981551321735837136725807800096485133931685049245651809683765429077285159954902081) (150194923213069504418579329646944596613907555293350900245900051744540218361230377590991243601079361) := rfl
  have hBridge2 : q11EdgeS004G037082F01LogP3 = N3.frac (1244944316485499524655926286027758481592015087520954154967877308090289) (42903373273843126595699501790398729911999179387916983702798876061153331121) := rfl
  have hBridge3 : q11EdgeS004G037082F01LogY = N3.frac (-327988276823) (1871034978729) := rfl
  have hInt4 : (1871034978729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1871034978729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3500771891627429482455441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-327988276823 : Int) * (-327988276823 : Int) * (3500771891627429482455441 : Int) = (107576309733320878973329 : Int) * 1871034978729 * 1871034978729 := rfl
  have hBridge8 : (q11EdgeS004G037082F01LogY * q11EdgeS004G037082F01LogY) = N3.frac (107576309733320878973329) (3500771891627429482455441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082F01LogY ^ 2) = (q11EdgeS004G037082F01LogY * q11EdgeS004G037082F01LogY) := pow_two q11EdgeS004G037082F01LogY
  have hBridge10 : (q11EdgeS004G037082F01LogY ^ 2) = N3.frac (107576309733320878973329) (3500771891627429482455441) := hBridge9.trans hBridge8
  have hInt11 : (42903373273843126595699501790398729911999179387916983702798876061153331121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3500771891627429482455441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (150194923213069504418579329646944596613907555293350900245900051744540218361230377590991243601079361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1244944316485499524655926286027758481592015087520954154967877308090289 : Int) * (107576309733320878973329 : Int) * (150194923213069504418579329646944596613907555293350900245900051744540218361230377590991243601079361 : Int) = (133926515390981551321735837136725807800096485133931685049245651809683765429077285159954902081 : Int) * 42903373273843126595699501790398729911999179387916983702798876061153331121 * 3500771891627429482455441 := rfl
  have hBridge15 : (q11EdgeS004G037082F01LogP3 * (q11EdgeS004G037082F01LogY ^ 2)) = N3.frac (133926515390981551321735837136725807800096485133931685049245651809683765429077285159954902081) (150194923213069504418579329646944596613907555293350900245900051744540218361230377590991243601079361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (150194923213069504418579329646944596613907555293350900245900051744540218361230377590991243601079361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (150194923213069504418579329646944596613907555293350900245900051744540218361230377590991243601079361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (133926515390981551321735837136725807800096485133931685049245651809683765429077285159954902081 : Int) * 150194923213069504418579329646944596613907555293350900245900051744540218361230377590991243601079361 = (133926515390981551321735837136725807800096485133931685049245651809683765429077285159954902081 : Int) * 150194923213069504418579329646944596613907555293350900245900051744540218361230377590991243601079361 := rfl
  have hBridge19 : (q11EdgeS004G037082F01LogP3 * (q11EdgeS004G037082F01LogY ^ 2)) = q11EdgeS004G037082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082F01LogY ^ 2) 3 q11EdgeS004G037082F01LogP3 q11EdgeS004G037082F01LogP4 q11EdgeS004G037082F01LogP3_exact hBridge19
theorem q11EdgeS004G037082F01LogP5_exact : (q11EdgeS004G037082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G037082F01LogP5 := by
  have hBridge1 : q11EdgeS004G037082F01LogP5 = N3.frac (14407320301204597162636078628240157687780385760259938079137173107241837642138744410313114177003263150896692005597649) (525798165449453847836873716192076125998493228853388156220420073418609678606740421046997246711029412488621332090040187253201) := rfl
  have hBridge2 : q11EdgeS004G037082F01LogP4 = N3.frac (133926515390981551321735837136725807800096485133931685049245651809683765429077285159954902081) (150194923213069504418579329646944596613907555293350900245900051744540218361230377590991243601079361) := rfl
  have hBridge3 : q11EdgeS004G037082F01LogY = N3.frac (-327988276823) (1871034978729) := rfl
  have hInt4 : (1871034978729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1871034978729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3500771891627429482455441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-327988276823 : Int) * (-327988276823 : Int) * (3500771891627429482455441 : Int) = (107576309733320878973329 : Int) * 1871034978729 * 1871034978729 := rfl
  have hBridge8 : (q11EdgeS004G037082F01LogY * q11EdgeS004G037082F01LogY) = N3.frac (107576309733320878973329) (3500771891627429482455441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082F01LogY ^ 2) = (q11EdgeS004G037082F01LogY * q11EdgeS004G037082F01LogY) := pow_two q11EdgeS004G037082F01LogY
  have hBridge10 : (q11EdgeS004G037082F01LogY ^ 2) = N3.frac (107576309733320878973329) (3500771891627429482455441) := hBridge9.trans hBridge8
  have hInt11 : (150194923213069504418579329646944596613907555293350900245900051744540218361230377590991243601079361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3500771891627429482455441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (525798165449453847836873716192076125998493228853388156220420073418609678606740421046997246711029412488621332090040187253201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (133926515390981551321735837136725807800096485133931685049245651809683765429077285159954902081 : Int) * (107576309733320878973329 : Int) * (525798165449453847836873716192076125998493228853388156220420073418609678606740421046997246711029412488621332090040187253201 : Int) = (14407320301204597162636078628240157687780385760259938079137173107241837642138744410313114177003263150896692005597649 : Int) * 150194923213069504418579329646944596613907555293350900245900051744540218361230377590991243601079361 * 3500771891627429482455441 := rfl
  have hBridge15 : (q11EdgeS004G037082F01LogP4 * (q11EdgeS004G037082F01LogY ^ 2)) = N3.frac (14407320301204597162636078628240157687780385760259938079137173107241837642138744410313114177003263150896692005597649) (525798165449453847836873716192076125998493228853388156220420073418609678606740421046997246711029412488621332090040187253201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (525798165449453847836873716192076125998493228853388156220420073418609678606740421046997246711029412488621332090040187253201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (525798165449453847836873716192076125998493228853388156220420073418609678606740421046997246711029412488621332090040187253201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14407320301204597162636078628240157687780385760259938079137173107241837642138744410313114177003263150896692005597649 : Int) * 525798165449453847836873716192076125998493228853388156220420073418609678606740421046997246711029412488621332090040187253201 = (14407320301204597162636078628240157687780385760259938079137173107241837642138744410313114177003263150896692005597649 : Int) * 525798165449453847836873716192076125998493228853388156220420073418609678606740421046997246711029412488621332090040187253201 := rfl
  have hBridge19 : (q11EdgeS004G037082F01LogP4 * (q11EdgeS004G037082F01LogY ^ 2)) = q11EdgeS004G037082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082F01LogY ^ 2) 4 q11EdgeS004G037082F01LogP4 q11EdgeS004G037082F01LogP5 q11EdgeS004G037082F01LogP4_exact hBridge19
theorem q11EdgeS004G037082F01LogP6_exact : (q11EdgeS004G037082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G037082F01LogP6 := by
  have hBridge1 : q11EdgeS004G037082F01LogP6 = N3.frac (1549886351149547603517904359451626655478908108292849818104237379637688599987627090921090796631250832069109617741020206737116212532176103521) (1840699438274716682633089826163592864990182342339808099669631932680554238911645487601091385960675811175802777727606928537016640728969899194667116641) := rfl
  have hBridge2 : q11EdgeS004G037082F01LogP5 = N3.frac (14407320301204597162636078628240157687780385760259938079137173107241837642138744410313114177003263150896692005597649) (525798165449453847836873716192076125998493228853388156220420073418609678606740421046997246711029412488621332090040187253201) := rfl
  have hBridge3 : q11EdgeS004G037082F01LogY = N3.frac (-327988276823) (1871034978729) := rfl
  have hInt4 : (1871034978729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1871034978729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3500771891627429482455441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-327988276823 : Int) * (-327988276823 : Int) * (3500771891627429482455441 : Int) = (107576309733320878973329 : Int) * 1871034978729 * 1871034978729 := rfl
  have hBridge8 : (q11EdgeS004G037082F01LogY * q11EdgeS004G037082F01LogY) = N3.frac (107576309733320878973329) (3500771891627429482455441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082F01LogY ^ 2) = (q11EdgeS004G037082F01LogY * q11EdgeS004G037082F01LogY) := pow_two q11EdgeS004G037082F01LogY
  have hBridge10 : (q11EdgeS004G037082F01LogY ^ 2) = N3.frac (107576309733320878973329) (3500771891627429482455441) := hBridge9.trans hBridge8
  have hInt11 : (525798165449453847836873716192076125998493228853388156220420073418609678606740421046997246711029412488621332090040187253201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3500771891627429482455441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1840699438274716682633089826163592864990182342339808099669631932680554238911645487601091385960675811175802777727606928537016640728969899194667116641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14407320301204597162636078628240157687780385760259938079137173107241837642138744410313114177003263150896692005597649 : Int) * (107576309733320878973329 : Int) * (1840699438274716682633089826163592864990182342339808099669631932680554238911645487601091385960675811175802777727606928537016640728969899194667116641 : Int) = (1549886351149547603517904359451626655478908108292849818104237379637688599987627090921090796631250832069109617741020206737116212532176103521 : Int) * 525798165449453847836873716192076125998493228853388156220420073418609678606740421046997246711029412488621332090040187253201 * 3500771891627429482455441 := rfl
  have hBridge15 : (q11EdgeS004G037082F01LogP5 * (q11EdgeS004G037082F01LogY ^ 2)) = N3.frac (1549886351149547603517904359451626655478908108292849818104237379637688599987627090921090796631250832069109617741020206737116212532176103521) (1840699438274716682633089826163592864990182342339808099669631932680554238911645487601091385960675811175802777727606928537016640728969899194667116641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1840699438274716682633089826163592864990182342339808099669631932680554238911645487601091385960675811175802777727606928537016640728969899194667116641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1840699438274716682633089826163592864990182342339808099669631932680554238911645487601091385960675811175802777727606928537016640728969899194667116641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1549886351149547603517904359451626655478908108292849818104237379637688599987627090921090796631250832069109617741020206737116212532176103521 : Int) * 1840699438274716682633089826163592864990182342339808099669631932680554238911645487601091385960675811175802777727606928537016640728969899194667116641 = (1549886351149547603517904359451626655478908108292849818104237379637688599987627090921090796631250832069109617741020206737116212532176103521 : Int) * 1840699438274716682633089826163592864990182342339808099669631932680554238911645487601091385960675811175802777727606928537016640728969899194667116641 := rfl
  have hBridge19 : (q11EdgeS004G037082F01LogP5 * (q11EdgeS004G037082F01LogY ^ 2)) = q11EdgeS004G037082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082F01LogY ^ 2) 5 q11EdgeS004G037082F01LogP5 q11EdgeS004G037082F01LogP6 q11EdgeS004G037082F01LogP5_exact hBridge19
def q11EdgeS004G037082F01LogPositive : QI := ⟨((2658986654995 : Rat) / 1099511627776), ((664746663917 : Rat) / 274877906944)⟩
theorem q11EdgeS004G037082F01LogPositive_exact : logPos q11EdgeS004G037082F01LogArgument q11EdgeS004G037082F01LogK = q11EdgeS004G037082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G037082F01LogArgument q11EdgeS004G037082F01LogK q11EdgeS004G037082F01LogDown q11EdgeS004G037082F01LogUp q11EdgeS004G037082F01LogY q11EdgeS004G037082F01LogH0 q11EdgeS004G037082F01LogP6 q11EdgeS004G037082F01LogPositive
    q11EdgeS004G037082F01LogDown_exact q11EdgeS004G037082F01LogUp_exact q11EdgeS004G037082F01LogY_exact q11EdgeS004G037082F01LogH0_exact q11EdgeS004G037082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G037082F01LogDown = N3.frac (771523350953) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G037082F01LogUp = N3.frac (385761675477) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G037082F01LogY = N3.frac (-327988276823) (1871034978729) := rfl
  have hBridge7 : q11EdgeS004G037082F01LogH0 = N3.frac (9740234256706173758121076911904937532496182503575032027109031716222603392773618050295182713656151862869381664351766249570972) (9639633033239987210342684796854728976639042528978782864041034679341177441123574385861616189702205895624724421650736766308685) := rfl
  have hBridge8 : q11EdgeS004G037082F01LogP6 = N3.frac (1549886351149547603517904359451626655478908108292849818104237379637688599987627090921090796631250832069109617741020206737116212532176103521) (1840699438274716682633089826163592864990182342339808099669631932680554238911645487601091385960675811175802777727606928537016640728969899194667116641) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (771523350953 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 771523350952 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G037082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1871034978729 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1871034978728 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-327988276823 : Int) * 1 < (0 : Int) * 1871034978729 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 327988276822 rfl
  have hBridge16 : q11EdgeS004G037082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G037082F01LogY) = N3.frac (327988276823) (1871034978729) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-327988276823) (1871034978729))
  have hInt18 : (1871034978729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (9639633033239987210342684796854728976639042528978782864041034679341177441123574385861616189702205895624724421650736766308685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18036090587303545220055757297683839516908890876118743362113327020244271269286461650911038285837028836764584652429773092617548682822961365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-327988276823 : Int) * (9740234256706173758121076911904937532496182503575032027109031716222603392773618050295182713656151862869381664351766249570972 : Int) * (18036090587303545220055757297683839516908890876118743362113327020244271269286461650911038285837028836764584652429773092617548682822961365 : Int) = (-3194682649709412162751754018532750635668880465173296791658527934943906021478772434851485924750018279635729888418247579513272469321181956 : Int) * 1871034978729 * 9639633033239987210342684796854728976639042528978782864041034679341177441123574385861616189702205895624724421650736766308685 := rfl
  have hBridge22 : (q11EdgeS004G037082F01LogY * q11EdgeS004G037082F01LogH0) = N3.frac (-3194682649709412162751754018532750635668880465173296791658527934943906021478772434851485924750018279635729888418247579513272469321181956) (18036090587303545220055757297683839516908890876118743362113327020244271269286461650911038285837028836764584652429773092617548682822961365) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (18036090587303545220055757297683839516908890876118743362113327020244271269286461650911038285837028836764584652429773092617548682822961365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18036090587303545220055757297683839516908890876118743362113327020244271269286461650911038285837028836764584652429773092617548682822961365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-3194682649709412162751754018532750635668880465173296791658527934943906021478772434851485924750018279635729888418247579513272469321181956 : Int) * (18036090587303545220055757297683839516908890876118743362113327020244271269286461650911038285837028836764584652429773092617548682822961365 : Int) = (-6389365299418824325503508037065501271337760930346593583317055869887812042957544869702971849500036559271459776836495159026544938642363912 : Int) * 1 * 18036090587303545220055757297683839516908890876118743362113327020244271269286461650911038285837028836764584652429773092617548682822961365 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G037082F01LogY * q11EdgeS004G037082F01LogH0)) = N3.frac (-6389365299418824325503508037065501271337760930346593583317055869887812042957544869702971849500036559271459776836495159026544938642363912) (18036090587303545220055757297683839516908890876118743362113327020244271269286461650911038285837028836764584652429773092617548682822961365) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1871034978729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1840699438274716682633089826163592864990182342339808099669631932680554238911645487601091385960675811175802777727606928537016640728969899194667116641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3444013034338816776748904666607544283821121987693594243855311695090219960353981399004096854568118195593782970705072144491329953475447230393775262814629196929289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (327988276823 : Int) * (1549886351149547603517904359451626655478908108292849818104237379637688599987627090921090796631250832069109617741020206737116212532176103521 : Int) * (3444013034338816776748904666607544283821121987693594243855311695090219960353981399004096854568118195593782970705072144491329953475447230393775262814629196929289 : Int) = (508344553585027203653846663684658619954861762260534488091937806741910351976613148671920918254608293761432211170773447489729961904724677636231252993783 : Int) * 1871034978729 * 1840699438274716682633089826163592864990182342339808099669631932680554238911645487601091385960675811175802777727606928537016640728969899194667116641 := rfl
  have hBridge32 : ((-q11EdgeS004G037082F01LogY) * q11EdgeS004G037082F01LogP6) = N3.frac (508344553585027203653846663684658619954861762260534488091937806741910351976613148671920918254608293761432211170773447489729961904724677636231252993783) (3444013034338816776748904666607544283821121987693594243855311695090219960353981399004096854568118195593782970705072144491329953475447230393775262814629196929289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1871034978729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1871034978729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3500771891627429482455441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-327988276823 : Int) * (-327988276823 : Int) * (3500771891627429482455441 : Int) = (107576309733320878973329 : Int) * 1871034978729 * 1871034978729 := rfl
  have hBridge37 : (q11EdgeS004G037082F01LogY * q11EdgeS004G037082F01LogY) = N3.frac (107576309733320878973329) (3500771891627429482455441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G037082F01LogY ^ 2) = (q11EdgeS004G037082F01LogY * q11EdgeS004G037082F01LogY) := pow_two q11EdgeS004G037082F01LogY
  have hBridge39 : (q11EdgeS004G037082F01LogY ^ 2) = N3.frac (107576309733320878973329) (3500771891627429482455441) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3500771891627429482455441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3500771891627429482455441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3500771891627429482455441 - (107576309733320878973329 : Int) * 1) * (3500771891627429482455441 : Int) = (3393195581894108603482112 : Int) * 1 * 3500771891627429482455441 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G037082F01LogY ^ 2)) = N3.frac (3393195581894108603482112) (3500771891627429482455441) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3444013034338816776748904666607544283821121987693594243855311695090219960353981399004096854568118195593782970705072144491329953475447230393775262814629196929289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3500771891627429482455441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3338180885208016806197329434272005817266859860848975978779889761126333910603055697275421502507894428375587745939830169493384126818549014928895696979432726069248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3393195581894108603482112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (508344553585027203653846663684658619954861762260534488091937806741910351976613148671920918254608293761432211170773447489729961904724677636231252993783 : Int) * 3500771891627429482455441 * (3338180885208016806197329434272005817266859860848975978779889761126333910603055697275421502507894428375587745939830169493384126818549014928895696979432726069248 : Int) = (508344553585027203653846663684658619954861762260534488091937806741910351976613148671920918254608293761432211170773447489729961904724677636231252993783 : Int) * 3444013034338816776748904666607544283821121987693594243855311695090219960353981399004096854568118195593782970705072144491329953475447230393775262814629196929289 * (3393195581894108603482112 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G037082F01LogY) * q11EdgeS004G037082F01LogP6) / ((1 : Rat) - (q11EdgeS004G037082F01LogY ^ 2))) = N3.frac (508344553585027203653846663684658619954861762260534488091937806741910351976613148671920918254608293761432211170773447489729961904724677636231252993783) (3338180885208016806197329434272005817266859860848975978779889761126333910603055697275421502507894428375587745939830169493384126818549014928895696979432726069248) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3338180885208016806197329434272005817266859860848975978779889761126333910603055697275421502507894428375587745939830169493384126818549014928895696979432726069248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1669090442604008403098664717136002908633429930424487989389944880563166955301527848637710751253947214187793872969915084746692063409274507464447848489716363034624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (508344553585027203653846663684658619954861762260534488091937806741910351976613148671920918254608293761432211170773447489729961904724677636231252993783 : Int) * (1669090442604008403098664717136002908633429930424487989389944880563166955301527848637710751253947214187793872969915084746692063409274507464447848489716363034624 : Int) = (508344553585027203653846663684658619954861762260534488091937806741910351976613148671920918254608293761432211170773447489729961904724677636231252993783 : Int) * 1 * 3338180885208016806197329434272005817266859860848975978779889761126333910603055697275421502507894428375587745939830169493384126818549014928895696979432726069248 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G037082F01LogY) * q11EdgeS004G037082F01LogP6) / ((1 : Rat) - (q11EdgeS004G037082F01LogY ^ 2)))) = N3.frac (508344553585027203653846663684658619954861762260534488091937806741910351976613148671920918254608293761432211170773447489729961904724677636231252993783) (1669090442604008403098664717136002908633429930424487989389944880563166955301527848637710751253947214187793872969915084746692063409274507464447848489716363034624) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS004G037082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS004G037082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G037082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G037082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((385761675477 : Int) * 1099511627776 - (771523350953 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G037082F01LogUp - q11EdgeS004G037082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (771523350953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (771523350953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (771523350953 : Int) = (1 : Int) * 1099511627776 * (771523350953 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G037082F01LogUp - q11EdgeS004G037082F01LogDown) / q11EdgeS004G037082F01LogDown) = N3.frac (1) (771523350953) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (18036090587303545220055757297683839516908890876118743362113327020244271269286461650911038285837028836764584652429773092617548682822961365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1669090442604008403098664717136002908633429930424487989389944880563166955301527848637710751253947214187793872969915084746692063409274507464447848489716363034624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (91799974343220462170426559442480159974838646173346839416446968430974182541584031675074091318967096780328663013345329661068063487510097910544631666934399966904320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-6389365299418824325503508037065501271337760930346593583317055869887812042957544869702971849500036559271459776836495159026544938642363912 : Int) * 1669090442604008403098664717136002908633429930424487989389944880563166955301527848637710751253947214187793872969915084746692063409274507464447848489716363034624 - (508344553585027203653846663684658619954861762260534488091937806741910351976613148671920918254608293761432211170773447489729961904724677636231252993783 : Int) * 18036090587303545220055757297683839516908890876118743362113327020244271269286461650911038285837028836764584652429773092617548682822961365) * (91799974343220462170426559442480159974838646173346839416446968430974182541584031675074091318967096780328663013345329661068063487510097910544631666934399966904320 : Int) = (-32520549185602175028947856927232181798591564860411540615562026332866182338995995240439789377513465758681563649297973750849865126159450886820542099144742344171281 : Int) * 18036090587303545220055757297683839516908890876118743362113327020244271269286461650911038285837028836764584652429773092617548682822961365 * 1669090442604008403098664717136002908633429930424487989389944880563166955301527848637710751253947214187793872969915084746692063409274507464447848489716363034624 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G037082F01LogY * q11EdgeS004G037082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G037082F01LogY) * q11EdgeS004G037082F01LogP6) / ((1 : Rat) - (q11EdgeS004G037082F01LogY ^ 2))))) = N3.frac (-32520549185602175028947856927232181798591564860411540615562026332866182338995995240439789377513465758681563649297973750849865126159450886820542099144742344171281) (91799974343220462170426559442480159974838646173346839416446968430974182541584031675074091318967096780328663013345329661068063487510097910544631666934399966904320) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G037082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (91799974343220462170426559442480159974838646173346839416446968430974182541584031675074091318967096780328663013345329661068063487510097910544631666934399966904320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (8754727777788206307451873726127639768108238808951076451916405528161447767408755462176713115593633344681612302145512548548513745070466795973265806859436032000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-32520549185602175028947856927232181798591564860411540615562026332866182338995995240439789377513465758681563649297973750849865126159450886820542099144742344171281 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 91799974343220462170426559442480159974838646173346839416446968430974182541584031675074091318967096780328663013345329661068063487510097910544631666934399966904320) * (8754727777788206307451873726127639768108238808951076451916405528161447767408755462176713115593633344681612302145512548548513745070466795973265806859436032000000000000000000000 : Int) = (21171858251601423932105303912778737204267381105791073766981748283296067487185926486390779659283389311371096029681946515269772312251034322633213069427479538627197862673596962751 : Int) * 91799974343220462170426559442480159974838646173346839416446968430974182541584031675074091318967096780328663013345329661068063487510097910544631666934399966904320 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G037082F01LogY * q11EdgeS004G037082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G037082F01LogY) * q11EdgeS004G037082F01LogP6) / ((1 : Rat) - (q11EdgeS004G037082F01LogY ^ 2))))) + ((q11EdgeS004G037082F01LogK : Rat) * L2.lo)) = N3.frac (21171858251601423932105303912778737204267381105791073766981748283296067487185926486390779659283389311371096029681946515269772312251034322633213069427479538627197862673596962751) (8754727777788206307451873726127639768108238808951076451916405528161447767408755462176713115593633344681612302145512548548513745070466795973265806859436032000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (18036090587303545220055757297683839516908890876118743362113327020244271269286461650911038285837028836764584652429773092617548682822961365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1669090442604008403098664717136002908633429930424487989389944880563166955301527848637710751253947214187793872969915084746692063409274507464447848489716363034624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (91799974343220462170426559442480159974838646173346839416446968430974182541584031675074091318967096780328663013345329661068063487510097910544631666934399966904320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-6389365299418824325503508037065501271337760930346593583317055869887812042957544869702971849500036559271459776836495159026544938642363912 : Int) * 1669090442604008403098664717136002908633429930424487989389944880563166955301527848637710751253947214187793872969915084746692063409274507464447848489716363034624 + (508344553585027203653846663684658619954861762260534488091937806741910351976613148671920918254608293761432211170773447489729961904724677636231252993783 : Int) * 18036090587303545220055757297683839516908890876118743362113327020244271269286461650911038285837028836764584652429773092617548682822961365) * (91799974343220462170426559442480159974838646173346839416446968430974182541584031675074091318967096780328663013345329661068063487510097910544631666934399966904320 : Int) = (-32520549129684274134594864525309048793279116665376746766903232642753023597385856523012343023602164750674651335540430522064785902289155077300827559159304514855151 : Int) * 18036090587303545220055757297683839516908890876118743362113327020244271269286461650911038285837028836764584652429773092617548682822961365 * 1669090442604008403098664717136002908633429930424487989389944880563166955301527848637710751253947214187793872969915084746692063409274507464447848489716363034624 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G037082F01LogY * q11EdgeS004G037082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G037082F01LogY) * q11EdgeS004G037082F01LogP6) / ((1 : Rat) - (q11EdgeS004G037082F01LogY ^ 2))))) = N3.frac (-32520549129684274134594864525309048793279116665376746766903232642753023597385856523012343023602164750674651335540430522064785902289155077300827559159304514855151) (91799974343220462170426559442480159974838646173346839416446968430974182541584031675074091318967096780328663013345329661068063487510097910544631666934399966904320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (91799974343220462170426559442480159974838646173346839416446968430974182541584031675074091318967096780328663013345329661068063487510097910544631666934399966904320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (771523350953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (91799974343220462170426559442480159974838646173346839416446968430974182541584031675074091318967096780328663013345329661068063487510097910544631666934399966904320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-32520549129684274134594864525309048793279116665376746766903232642753023597385856523012343023602164750674651335540430522064785902289155077300827559159304514855151 : Int) * 771523350953 + (1 : Int) * 91799974343220462170426559442480159974838646173346839416446968430974182541584031675074091318967096780328663013345329661068063487510097910544631666934399966904320) * (91799974343220462170426559442480159974838646173346839416446968430974182541584031675074091318967096780328663013345329661068063487510097910544631666934399966904320 : Int) = (-32520549129565288786672695448247934014311976169085670478404704197078178682189385828561750621099169174800489765482631640477776260249613597935585965271745061609711 : Int) * 91799974343220462170426559442480159974838646173346839416446968430974182541584031675074091318967096780328663013345329661068063487510097910544631666934399966904320 * 771523350953 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G037082F01LogY * q11EdgeS004G037082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G037082F01LogY) * q11EdgeS004G037082F01LogP6) / ((1 : Rat) - (q11EdgeS004G037082F01LogY ^ 2))))) + ((q11EdgeS004G037082F01LogUp - q11EdgeS004G037082F01LogDown) / q11EdgeS004G037082F01LogDown)) = N3.frac (-32520549129565288786672695448247934014311976169085670478404704197078178682189385828561750621099169174800489765482631640477776260249613597935585965271745061609711) (91799974343220462170426559442480159974838646173346839416446968430974182541584031675074091318967096780328663013345329661068063487510097910544631666934399966904320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G037082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (91799974343220462170426559442480159974838646173346839416446968430974182541584031675074091318967096780328663013345329661068063487510097910544631666934399966904320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (8754727777788206307451873726127639768108238808951076451916405528161447767408755462176713115593633344681612302145512548548513745070466795973265806859436032000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-32520549129565288786672695448247934014311976169085670478404704197078178682189385828561750621099169174800489765482631640477776260249613597935585965271745061609711 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 91799974343220462170426559442480159974838646173346839416446968430974182541584031675074091318967096780328663013345329661068063487510097910544631666934399966904320) * (8754727777788206307451873726127639768108238808951076451916405528161447767408755462176713115593633344681612302145512548548513745070466795973265806859436032000000000000000000000 : Int) = (21171858256945517850203978818208303552625658896728096050255128250077816355601033954576389046355059148424525657013795660920006870162260462419859758634846260181357840268710488129 : Int) * 91799974343220462170426559442480159974838646173346839416446968430974182541584031675074091318967096780328663013345329661068063487510097910544631666934399966904320 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G037082F01LogY * q11EdgeS004G037082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G037082F01LogY) * q11EdgeS004G037082F01LogP6) / ((1 : Rat) - (q11EdgeS004G037082F01LogY ^ 2))))) + ((q11EdgeS004G037082F01LogUp - q11EdgeS004G037082F01LogDown) / q11EdgeS004G037082F01LogDown)) + ((q11EdgeS004G037082F01LogK : Rat) * L2.hi)) = N3.frac (21171858256945517850203978818208303552625658896728096050255128250077816355601033954576389046355059148424525657013795660920006870162260462419859758634846260181357840268710488129) (8754727777788206307451873726127639768108238808951076451916405528161447767408755462176713115593633344681612302145512548548513745070466795973265806859436032000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (8754727777788206307451873726127639768108238808951076451916405528161447767408755462176713115593633344681612302145512548548513745070466795973265806859436032000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2658986654995 : Int) * 8754727777788206307451873726127639768108238808951076451916405528161447767408755462176713115593633344681612302145512548548513745070466795973265806859436032000000000000000000000 ≤ (21171858251601423932105303912778737204267381105791073766981748283296067487185926486390779659283389311371096029681946515269772312251034322633213069427479538627197862673596962751 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8146637336126950801271669369296223455424738219278084759218481996730587361004805600370150530499333427470151349628089328329418429920477340063787021068010573874707891321648971776 rfl
  have hInt115 : (21171858251601423932105303912778737204267381105791073766981748283296067487185926486390779659283389311371096029681946515269772312251034322633213069427479538627197862673596962751 : Int) * 1099511627776 < ((2658986654995 : Int)+1) * 8754727777788206307451873726127639768108238808951076451916405528161447767408755462176713115593633344681612302145512548548513745070466795973265806859436032000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 608090441661255506180204356831416312683500589672991692697923531430860406403949861806562585094299917211460952517423220219095315149989455909478785791425458125292108678351028223 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G037082F01LogY * q11EdgeS004G037082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G037082F01LogY) * q11EdgeS004G037082F01LogP6) / ((1 : Rat) - (q11EdgeS004G037082F01LogY ^ 2))))) + ((q11EdgeS004G037082F01LogK : Rat) * L2.lo))) = N3.frac (2658986654995) 1099511627776 := root129_rdn_cert (2658986654995 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (8754727777788206307451873726127639768108238808951076451916405528161447767408755462176713115593633344681612302145512548548513745070466795973265806859436032000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2658986655668 : Int)-1) * 8754727777788206307451873726127639768108238808951076451916405528161447767408755462176713115593633344681612302145512548548513745070466795973265806859436032000000000000000000000 < (21171858256945517850203978818208303552625658896728096050255128250077816355601033954576389046355059148424525657013795660920006870162260462419859758634846260181357840268710488129 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 862973538947984451117881612724578443843049588452893956943473511378533277054645495296289364634814832533198169807965428908173203423609045022120038113978579789670043200314671103 rfl
  have hInt119 : (21171858256945517850203978818208303552625658896728096050255128250077816355601033954576389046355059148424525657013795660920006870162260462419859758634846260181357840268710488129 : Int) * 1099511627776 ≤ (2658986655668 : Int) * 8754727777788206307451873726127639768108238808951076451916405528161447767408755462176713115593633344681612302145512548548513745070466795973265806859436032000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7891754238840221856333992113403061324265189220498182494972932016782914490354109966880423750958818512148414132337547119640340541646857750951145768745457452210329956799685328896 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G037082F01LogY * q11EdgeS004G037082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G037082F01LogY) * q11EdgeS004G037082F01LogP6) / ((1 : Rat) - (q11EdgeS004G037082F01LogY ^ 2))))) + ((q11EdgeS004G037082F01LogUp - q11EdgeS004G037082F01LogDown) / q11EdgeS004G037082F01LogDown)) + ((q11EdgeS004G037082F01LogK : Rat) * L2.hi))) = N3.frac (2658986655668) 1099511627776 := root129_rup_cert (2658986655668 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G037082F01LogPositive.lo = N3.frac (2658986654995) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G037082F01LogPositive.hi = N3.frac (664746663917) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2658986654995 : Int) * 1099511627776 = (2658986654995 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G037082F01LogY * q11EdgeS004G037082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G037082F01LogY) * q11EdgeS004G037082F01LogP6) / ((1 : Rat) - (q11EdgeS004G037082F01LogY ^ 2))))) + ((q11EdgeS004G037082F01LogK : Rat) * L2.lo))) = q11EdgeS004G037082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2658986655668 : Int) * 274877906944 = (664746663917 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G037082F01LogY * q11EdgeS004G037082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G037082F01LogY) * q11EdgeS004G037082F01LogP6) / ((1 : Rat) - (q11EdgeS004G037082F01LogY ^ 2))))) + ((q11EdgeS004G037082F01LogUp - q11EdgeS004G037082F01LogDown) / q11EdgeS004G037082F01LogDown)) + ((q11EdgeS004G037082F01LogK : Rat) * L2.hi))) = q11EdgeS004G037082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G037082F01LogValue : QI := ⟨((2658986654995 : Rat) / 1099511627776), ((664746663917 : Rat) / 274877906944)⟩
theorem q11EdgeS004G037082F01LogValue_exact : logI q11EdgeS004G037082F01LogArgument = q11EdgeS004G037082F01LogValue := by
  refine q11LogI082_exact q11EdgeS004G037082F01LogArgument q11EdgeS004G037082F01LogK q11EdgeS004G037082F01LogPositive q11EdgeS004G037082F01LogValue q11EdgeS004G037082F01LogK_exact q11EdgeS004G037082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G037082F01LogArgument = N3.frac (542474482999485681376287645966968979201186841) (48318126169862809623498142125536946025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (48318126169862809623498142125536946025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48318126169862809623498142125536946024999999 rfl
  have hInt7 : (0 : Int) * 48318126169862809623498142125536946025000000 < (542474482999485681376287645966968979201186841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 542474482999485681376287645966968979201186840 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G037082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G037082F01LogPositive.lo = N3.frac (2658986654995) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G037082F01LogPositive.hi = N3.frac (664746663917) (274877906944) := rfl
  have hBridge11 : q11EdgeS004G037082F01LogValue.lo = N3.frac (2658986654995) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G037082F01LogValue.hi = N3.frac (664746663917) (274877906944) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2658986654995 : Int) * 1099511627776 = (2658986654995 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G037082F01LogPositive.lo = q11EdgeS004G037082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (664746663917 : Int) * 274877906944 = (664746663917 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS004G037082F01LogPositive.hi = q11EdgeS004G037082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G037082F01AtanMagnitude : Rat := ((22165627302049692489221 : Rat) / 7152583400850000000000)
def q11EdgeS004G037082F01AtanReduced : Rat := ((7152583400850000000000 : Rat) / 22165627302049692489221)
def q11EdgeS004G037082F01AtanRatio : Rat := ((6444706301350307510779 : Rat) / 95815092609048769956884)
def q11EdgeS004G037082F01AtanDown : Rat := ((18488813513 : Rat) / 274877906944)
def q11EdgeS004G037082F01AtanUp : Rat := ((73955254053 : Rat) / 1099511627776)
def q11EdgeS004G037082F01AtanIndex : Nat := 1
theorem q11EdgeS004G037082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G037082F01AtanArgument = q11EdgeS004G037082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS004G037082F01AtanArgument = N3.frac (22165627302049692489221) (7152583400850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (7152583400850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7152583400849999999999 rfl
  have hInt5 : (0 : Int) * 7152583400850000000000 ≤ (22165627302049692489221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22165627302049692489221 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G037082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G037082F01AtanMagnitude = N3.frac (22165627302049692489221) (7152583400850000000000) := rfl
  have hInt8 : (7152583400850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7152583400850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (22165627302049692489221 : Int) * 7152583400850000000000 = (22165627302049692489221 : Int) * 7152583400850000000000 := rfl
  have hBridge11 : q11EdgeS004G037082F01AtanArgument = q11EdgeS004G037082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G037082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS004G037082F01AtanMagnitude = q11EdgeS004G037082F01AtanReduced := by
  have hBridge1 : q11EdgeS004G037082F01AtanMagnitude = N3.frac (22165627302049692489221) (7152583400850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (7152583400850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7152583400849999999999 rfl
  have hInt5 : (1 : Int) * 7152583400850000000000 < (22165627302049692489221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15013043901199692489220 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G037082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (7152583400850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (22165627302049692489221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (22165627302049692489221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 7152583400850000000000 * (22165627302049692489221 : Int) = (7152583400850000000000 : Int) * 1 * (22165627302049692489221 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G037082F01AtanMagnitude) = N3.frac (7152583400850000000000) (22165627302049692489221) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G037082F01AtanReduced = N3.frac (7152583400850000000000) (22165627302049692489221) := rfl
  have hInt14 : (22165627302049692489221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (22165627302049692489221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7152583400850000000000 : Int) * 22165627302049692489221 = (7152583400850000000000 : Int) * 22165627302049692489221 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G037082F01AtanMagnitude) = q11EdgeS004G037082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G037082F01AtanIndex_exact : atIdx q11EdgeS004G037082F01AtanReduced = q11EdgeS004G037082F01AtanIndex := by
  have hBridge1 : q11EdgeS004G037082F01AtanReduced = N3.frac (7152583400850000000000) (22165627302049692489221) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (22165627302049692489221 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22165627302049692489220 rfl
  have hInt12 : (1 : Int) * 22165627302049692489221 ≤ (7152583400850000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35055039904750307510779 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G037082F01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (22165627302049692489221 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22165627302049692489220 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (7152583400850000000000 : Int) * 8 < (3 : Int) * 22165627302049692489221 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9276214699349077467662 rfl
  have hBridge25 : q11EdgeS004G037082F01AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G037082F01AtanIndex]
theorem q11EdgeS004G037082F01AtanRatio_exact : (q11EdgeS004G037082F01AtanReduced - (q11EdgeS004G037082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS004G037082F01AtanReduced * ((q11EdgeS004G037082F01AtanIndex : Rat) / 4)) = q11EdgeS004G037082F01AtanRatio := by
  have hBridge1 : q11EdgeS004G037082F01AtanReduced = N3.frac (7152583400850000000000) (22165627302049692489221) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G037082F01AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G037082F01AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G037082F01AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G037082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (22165627302049692489221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (88662509208198769956884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((7152583400850000000000 : Int) * 4 - (1 : Int) * 22165627302049692489221) * (88662509208198769956884 : Int) = (6444706301350307510779 : Int) * 22165627302049692489221 * 4 := rfl
  have hBridge16 : (q11EdgeS004G037082F01AtanReduced - ((q11EdgeS004G037082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (6444706301350307510779) (88662509208198769956884) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (22165627302049692489221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22165627302049692489221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7152583400850000000000 : Int) * (1 : Int) * (22165627302049692489221 : Int) = (1788145850212500000000 : Int) * 22165627302049692489221 * 4 := rfl
  have hBridge22 : (q11EdgeS004G037082F01AtanReduced * ((q11EdgeS004G037082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (1788145850212500000000) (22165627302049692489221) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (22165627302049692489221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (22165627302049692489221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 22165627302049692489221 + (1788145850212500000000 : Int) * 1) * (22165627302049692489221 : Int) = (23953773152262192489221 : Int) * 1 * 22165627302049692489221 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G037082F01AtanReduced * ((q11EdgeS004G037082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (23953773152262192489221) (22165627302049692489221) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (88662509208198769956884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (22165627302049692489221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (95815092609048769956884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (23953773152262192489221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (6444706301350307510779 : Int) * 22165627302049692489221 * (95815092609048769956884 : Int) = (6444706301350307510779 : Int) * 88662509208198769956884 * (23953773152262192489221 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G037082F01AtanReduced - ((q11EdgeS004G037082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G037082F01AtanReduced * ((q11EdgeS004G037082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (6444706301350307510779) (95815092609048769956884) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G037082F01AtanRatio = N3.frac (6444706301350307510779) (95815092609048769956884) := rfl
  have hInt35 : (95815092609048769956884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (95815092609048769956884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (6444706301350307510779 : Int) * 95815092609048769956884 = (6444706301350307510779 : Int) * 95815092609048769956884 := rfl
  have hBridge38 : ((q11EdgeS004G037082F01AtanReduced - ((q11EdgeS004G037082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G037082F01AtanReduced * ((q11EdgeS004G037082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G037082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G037082F01AtanDown_exact : rdn q11EdgeS004G037082F01AtanRatio = q11EdgeS004G037082F01AtanDown := by
  have hBridge1 : q11EdgeS004G037082F01AtanRatio = N3.frac (6444706301350307510779) (95815092609048769956884) := rfl
  have hInt2 : 0 < (95815092609048769956884 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (73955254052 : Int) * 95815092609048769956884 ≤ (6444706301350307510779 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17811701755315649503536 rfl
  have hInt4 : (6444706301350307510779 : Int) * 1099511627776 < ((73955254052 : Int)+1) * 95815092609048769956884 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78003390853733120453347 rfl
  have hBridge5 : (rdn q11EdgeS004G037082F01AtanRatio) = N3.frac (73955254052) 1099511627776 := root129_rdn_cert (73955254052 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G037082F01AtanDown = N3.frac (18488813513) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (73955254052 : Int) * 274877906944 = (18488813513 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G037082F01AtanRatio) = q11EdgeS004G037082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G037082F01AtanUp_exact : rup q11EdgeS004G037082F01AtanRatio = q11EdgeS004G037082F01AtanUp := by
  have hBridge1 : q11EdgeS004G037082F01AtanRatio = N3.frac (6444706301350307510779) (95815092609048769956884) := rfl
  have hInt2 : 0 < (95815092609048769956884 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((73955254053 : Int)-1) * 95815092609048769956884 < (6444706301350307510779 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17811701755315649503535 rfl
  have hInt4 : (6444706301350307510779 : Int) * 1099511627776 ≤ (73955254053 : Int) * 95815092609048769956884 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 78003390853733120453348 rfl
  have hBridge5 : (rup q11EdgeS004G037082F01AtanRatio) = N3.frac (73955254053) 1099511627776 := root129_rup_cert (73955254053 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G037082F01AtanUp = N3.frac (73955254053) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (73955254053 : Int) * 1099511627776 = (73955254053 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G037082F01AtanRatio) = q11EdgeS004G037082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G037082F01AtanH0 : Rat := ((8520163557127462561068547597142733860248970357297637719367598731903756113571081239132319134756139003810765143089349653 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS004G037082F01AtanH1 : Rat := ((37542568154584470491717582140646310075336944627384818976582615386983380337450058143435206825723 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS004G037082F01AtanH2 : Rat := ((297969263033856599139304785036065026445695152349448852833379493903723253 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS004G037082F01AtanH3 : Rat := ((563208660039478254576509240708033872285857867679 : Rat) / (693 * 2 ^ 152))
def q11EdgeS004G037082F01AtanH4 : Rat := ((828059974958991134999975 : Rat) / (99 * 2 ^ 76))
def q11EdgeS004G037082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G037082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G037082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G037082F01AtanP1 : Rat := ((341836225118491401169 : Rat) / (1 * 2 ^ 76))
def q11EdgeS004G037082F01AtanP2 : Rat := ((116852004803259931555183306200992894566561 : Rat) / (1 * 2 ^ 152))
def q11EdgeS004G037082F01AtanP3 : Rat := ((39944248219474200475127228043655209526849837888429899823709809 : Rat) / (1 * 2 ^ 228))
def q11EdgeS004G037082F01AtanP4 : Rat := ((13654391026541082115478529475901062810678081202805562950925689727576706356059366721 : Rat) / (1 * 2 ^ 304))
def q11EdgeS004G037082F01AtanP5 : Rat := ((4667565484804606242614467671997785405225269119864036264861090039919119060107153630852810801118099096849 : Rat) / (1 * 2 ^ 380))
def q11EdgeS004G037082F01AtanP6 : Rat := ((1595542965818967834929324331252973803608372368673515262141012236426270722811264053529999339893532114669312508856431442816481 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS004G037082F01AtanH6_exact : hsum (-q11EdgeS004G037082F01AtanDown ^ 2) 6 0 = q11EdgeS004G037082F01AtanH6 := by
  have hBridge1 : q11EdgeS004G037082F01AtanDown = N3.frac (18488813513) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18488813513 : Int) * (18488813513 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (341836225118491401169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G037082F01AtanDown * q11EdgeS004G037082F01AtanDown) = N3.frac (341836225118491401169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082F01AtanDown ^ 2) = (q11EdgeS004G037082F01AtanDown * q11EdgeS004G037082F01AtanDown) := pow_two q11EdgeS004G037082F01AtanDown
  have hBridge8 : (q11EdgeS004G037082F01AtanDown ^ 2) = N3.frac (341836225118491401169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G037082F01AtanDown ^ 2)) = N3.frac (-341836225118491401169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (341836225118491401169) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G037082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G037082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G037082F01AtanH5_exact : hsum (-q11EdgeS004G037082F01AtanDown ^ 2) 5 1 = q11EdgeS004G037082F01AtanH5 := by
  have hBridge1 : q11EdgeS004G037082F01AtanDown = N3.frac (18488813513) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18488813513 : Int) * (18488813513 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (341836225118491401169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G037082F01AtanDown * q11EdgeS004G037082F01AtanDown) = N3.frac (341836225118491401169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082F01AtanDown ^ 2) = (q11EdgeS004G037082F01AtanDown * q11EdgeS004G037082F01AtanDown) := pow_two q11EdgeS004G037082F01AtanDown
  have hBridge8 : (q11EdgeS004G037082F01AtanDown ^ 2) = N3.frac (341836225118491401169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G037082F01AtanDown ^ 2)) = N3.frac (-341836225118491401169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (341836225118491401169) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G037082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G037082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-341836225118491401169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G037082F01AtanDown ^ 2)) * q11EdgeS004G037082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G037082F01AtanDown ^ 2)) * q11EdgeS004G037082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G037082F01AtanDown ^ 2)) * q11EdgeS004G037082F01AtanH6)) = q11EdgeS004G037082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G037082F01AtanDown ^ 2) 5 0 q11EdgeS004G037082F01AtanH6 q11EdgeS004G037082F01AtanH5 q11EdgeS004G037082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_807d6ed17c091ae9 : q11EdgeS004G037082F01AtanH4 = N3.frac (828059974958991134999975) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G037082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082F01AtanH4_exact : hsum (-q11EdgeS004G037082F01AtanDown ^ 2) 4 2 = q11EdgeS004G037082F01AtanH4 := by
  have hBridge1 : q11EdgeS004G037082F01AtanDown = N3.frac (18488813513) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18488813513 : Int) * (18488813513 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (341836225118491401169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G037082F01AtanDown * q11EdgeS004G037082F01AtanDown) = N3.frac (341836225118491401169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082F01AtanDown ^ 2) = (q11EdgeS004G037082F01AtanDown * q11EdgeS004G037082F01AtanDown) := pow_two q11EdgeS004G037082F01AtanDown
  have hBridge8 : (q11EdgeS004G037082F01AtanDown ^ 2) = N3.frac (341836225118491401169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G037082F01AtanDown ^ 2)) = N3.frac (-341836225118491401169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (341836225118491401169) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G037082F01AtanH4 = N3.frac (828059974958991134999975) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_807d6ed17c091ae9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G037082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-341836225118491401169 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-341836225118491401169 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G037082F01AtanDown ^ 2)) * q11EdgeS004G037082F01AtanH5) = N3.frac (-341836225118491401169) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-341836225118491401169 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (828059974958991134999975 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G037082F01AtanDown ^ 2)) * q11EdgeS004G037082F01AtanH5)) = N3.frac (828059974958991134999975) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (828059974958991134999975 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (828059974958991134999975 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G037082F01AtanDown ^ 2)) * q11EdgeS004G037082F01AtanH5)) = q11EdgeS004G037082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G037082F01AtanDown ^ 2) 4 1 q11EdgeS004G037082F01AtanH5 q11EdgeS004G037082F01AtanH4 q11EdgeS004G037082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_671e6573a66f00a7 : q11EdgeS004G037082F01AtanH3 = N3.frac (563208660039478254576509240708033872285857867679) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G037082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082F01AtanH3_exact : hsum (-q11EdgeS004G037082F01AtanDown ^ 2) 3 3 = q11EdgeS004G037082F01AtanH3 := by
  have hBridge1 : q11EdgeS004G037082F01AtanDown = N3.frac (18488813513) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18488813513 : Int) * (18488813513 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (341836225118491401169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G037082F01AtanDown * q11EdgeS004G037082F01AtanDown) = N3.frac (341836225118491401169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082F01AtanDown ^ 2) = (q11EdgeS004G037082F01AtanDown * q11EdgeS004G037082F01AtanDown) := pow_two q11EdgeS004G037082F01AtanDown
  have hBridge8 : (q11EdgeS004G037082F01AtanDown ^ 2) = N3.frac (341836225118491401169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G037082F01AtanDown ^ 2)) = N3.frac (-341836225118491401169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (341836225118491401169) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G037082F01AtanH3 = N3.frac (563208660039478254576509240708033872285857867679) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_671e6573a66f00a7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G037082F01AtanH4 = N3.frac (828059974958991134999975) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_807d6ed17c091ae9
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-341836225118491401169 : Int) * (828059974958991134999975 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-283060896011694046081714741995171674529970775 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G037082F01AtanDown ^ 2)) * q11EdgeS004G037082F01AtanH4) = N3.frac (-283060896011694046081714741995171674529970775) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-283060896011694046081714741995171674529970775 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (563208660039478254576509240708033872285857867679 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G037082F01AtanDown ^ 2)) * q11EdgeS004G037082F01AtanH4)) = N3.frac (563208660039478254576509240708033872285857867679) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (563208660039478254576509240708033872285857867679 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (563208660039478254576509240708033872285857867679 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G037082F01AtanDown ^ 2)) * q11EdgeS004G037082F01AtanH4)) = q11EdgeS004G037082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G037082F01AtanDown ^ 2) 3 2 q11EdgeS004G037082F01AtanH4 q11EdgeS004G037082F01AtanH3 q11EdgeS004G037082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_64a73fad280d61ec : q11EdgeS004G037082F01AtanH2 = N3.frac (297969263033856599139304785036065026445695152349448852833379493903723253) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G037082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082F01AtanH2_exact : hsum (-q11EdgeS004G037082F01AtanDown ^ 2) 2 4 = q11EdgeS004G037082F01AtanH2 := by
  have hBridge1 : q11EdgeS004G037082F01AtanDown = N3.frac (18488813513) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18488813513 : Int) * (18488813513 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (341836225118491401169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G037082F01AtanDown * q11EdgeS004G037082F01AtanDown) = N3.frac (341836225118491401169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082F01AtanDown ^ 2) = (q11EdgeS004G037082F01AtanDown * q11EdgeS004G037082F01AtanDown) := pow_two q11EdgeS004G037082F01AtanDown
  have hBridge8 : (q11EdgeS004G037082F01AtanDown ^ 2) = N3.frac (341836225118491401169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G037082F01AtanDown ^ 2)) = N3.frac (-341836225118491401169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (341836225118491401169) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G037082F01AtanH2 = N3.frac (297969263033856599139304785036065026445695152349448852833379493903723253) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_64a73fad280d61ec
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G037082F01AtanH3 = N3.frac (563208660039478254576509240708033872285857867679) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_671e6573a66f00a7
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-341836225118491401169 : Int) * (563208660039478254576509240708033872285857867679 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-192525122301938980792615649761727692718701001536202967419467307916751 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G037082F01AtanDown ^ 2)) * q11EdgeS004G037082F01AtanH3) = N3.frac (-192525122301938980792615649761727692718701001536202967419467307916751) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-192525122301938980792615649761727692718701001536202967419467307916751 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (297969263033856599139304785036065026445695152349448852833379493903723253 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G037082F01AtanDown ^ 2)) * q11EdgeS004G037082F01AtanH3)) = N3.frac (297969263033856599139304785036065026445695152349448852833379493903723253) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (297969263033856599139304785036065026445695152349448852833379493903723253 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (297969263033856599139304785036065026445695152349448852833379493903723253 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G037082F01AtanDown ^ 2)) * q11EdgeS004G037082F01AtanH3)) = q11EdgeS004G037082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G037082F01AtanDown ^ 2) 2 3 q11EdgeS004G037082F01AtanH3 q11EdgeS004G037082F01AtanH2 q11EdgeS004G037082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_6590057a23bad579 : q11EdgeS004G037082F01AtanH1 = N3.frac (37542568154584470491717582140646310075336944627384818976582615386983380337450058143435206825723) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G037082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082F01AtanH1_exact : hsum (-q11EdgeS004G037082F01AtanDown ^ 2) 1 5 = q11EdgeS004G037082F01AtanH1 := by
  have hBridge1 : q11EdgeS004G037082F01AtanDown = N3.frac (18488813513) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18488813513 : Int) * (18488813513 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (341836225118491401169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G037082F01AtanDown * q11EdgeS004G037082F01AtanDown) = N3.frac (341836225118491401169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082F01AtanDown ^ 2) = (q11EdgeS004G037082F01AtanDown * q11EdgeS004G037082F01AtanDown) := pow_two q11EdgeS004G037082F01AtanDown
  have hBridge8 : (q11EdgeS004G037082F01AtanDown ^ 2) = N3.frac (341836225118491401169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G037082F01AtanDown ^ 2)) = N3.frac (-341836225118491401169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (341836225118491401169) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G037082F01AtanH1 = N3.frac (37542568154584470491717582140646310075336944627384818976582615386983380337450058143435206825723) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_6590057a23bad579
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G037082F01AtanH2 = N3.frac (297969263033856599139304785036065026445695152349448852833379493903723253) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_64a73fad280d61ec
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-341836225118491401169 : Int) * (297969263033856599139304785036065026445695152349448852833379493903723253 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-101856688076832382523294181158998340894191287561682935173260117085586082176404186833976682757 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G037082F01AtanDown ^ 2)) * q11EdgeS004G037082F01AtanH2) = N3.frac (-101856688076832382523294181158998340894191287561682935173260117085586082176404186833976682757) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-101856688076832382523294181158998340894191287561682935173260117085586082176404186833976682757 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37542568154584470491717582140646310075336944627384818976582615386983380337450058143435206825723 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G037082F01AtanDown ^ 2)) * q11EdgeS004G037082F01AtanH2)) = N3.frac (37542568154584470491717582140646310075336944627384818976582615386983380337450058143435206825723) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37542568154584470491717582140646310075336944627384818976582615386983380337450058143435206825723 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37542568154584470491717582140646310075336944627384818976582615386983380337450058143435206825723 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G037082F01AtanDown ^ 2)) * q11EdgeS004G037082F01AtanH2)) = q11EdgeS004G037082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G037082F01AtanDown ^ 2) 1 4 q11EdgeS004G037082F01AtanH2 q11EdgeS004G037082F01AtanH1 q11EdgeS004G037082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_1d2144d364fccc2c : q11EdgeS004G037082F01AtanH0 = N3.frac (8520163557127462561068547597142733860248970357297637719367598731903756113571081239132319134756139003810765143089349653) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G037082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082F01AtanH0_exact : hsum (-q11EdgeS004G037082F01AtanDown ^ 2) 0 6 = q11EdgeS004G037082F01AtanH0 := by
  have hBridge1 : q11EdgeS004G037082F01AtanDown = N3.frac (18488813513) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18488813513 : Int) * (18488813513 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (341836225118491401169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G037082F01AtanDown * q11EdgeS004G037082F01AtanDown) = N3.frac (341836225118491401169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082F01AtanDown ^ 2) = (q11EdgeS004G037082F01AtanDown * q11EdgeS004G037082F01AtanDown) := pow_two q11EdgeS004G037082F01AtanDown
  have hBridge8 : (q11EdgeS004G037082F01AtanDown ^ 2) = N3.frac (341836225118491401169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G037082F01AtanDown ^ 2)) = N3.frac (-341836225118491401169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (341836225118491401169) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G037082F01AtanH0 = N3.frac (8520163557127462561068547597142733860248970357297637719367598731903756113571081239132319134756139003810765143089349653) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_1d2144d364fccc2c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G037082F01AtanH1 = N3.frac (37542568154584470491717582140646310075336944627384818976582615386983380337450058143435206825723) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_6590057a23bad579
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-341836225118491401169 : Int) * (37542568154584470491717582140646310075336944627384818976582615386983380337450058143435206825723 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-12833409779216843340632024544617504413610678462535574659953558453208007568783433902082901067375539651420231061470187 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G037082F01AtanDown ^ 2)) * q11EdgeS004G037082F01AtanH1) = N3.frac (-12833409779216843340632024544617504413610678462535574659953558453208007568783433902082901067375539651420231061470187) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-12833409779216843340632024544617504413610678462535574659953558453208007568783433902082901067375539651420231061470187 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8520163557127462561068547597142733860248970357297637719367598731903756113571081239132319134756139003810765143089349653 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G037082F01AtanDown ^ 2)) * q11EdgeS004G037082F01AtanH1)) = N3.frac (8520163557127462561068547597142733860248970357297637719367598731903756113571081239132319134756139003810765143089349653) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8520163557127462561068547597142733860248970357297637719367598731903756113571081239132319134756139003810765143089349653 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8520163557127462561068547597142733860248970357297637719367598731903756113571081239132319134756139003810765143089349653 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G037082F01AtanDown ^ 2)) * q11EdgeS004G037082F01AtanH1)) = q11EdgeS004G037082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G037082F01AtanDown ^ 2) 0 5 q11EdgeS004G037082F01AtanH1 q11EdgeS004G037082F01AtanH0 q11EdgeS004G037082F01AtanH1_exact hBridge33
theorem q11EdgeS004G037082F01AtanP0_exact : (q11EdgeS004G037082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G037082F01AtanP0 := by
  have hBridge1 : q11EdgeS004G037082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G037082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_0120871ed043dd0e : q11EdgeS004G037082F01AtanP1 = N3.frac (341836225118491401169) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G037082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082F01AtanP1_exact : (q11EdgeS004G037082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G037082F01AtanP1 := by
  have hBridge1 : q11EdgeS004G037082F01AtanP1 = N3.frac (341836225118491401169) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_0120871ed043dd0e
  have hBridge2 : q11EdgeS004G037082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G037082F01AtanDown = N3.frac (18488813513) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18488813513 : Int) * (18488813513 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (341836225118491401169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G037082F01AtanDown * q11EdgeS004G037082F01AtanDown) = N3.frac (341836225118491401169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082F01AtanDown ^ 2) = (q11EdgeS004G037082F01AtanDown * q11EdgeS004G037082F01AtanDown) := pow_two q11EdgeS004G037082F01AtanDown
  have hBridge10 : (q11EdgeS004G037082F01AtanDown ^ 2) = N3.frac (341836225118491401169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (341836225118491401169 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (341836225118491401169 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G037082F01AtanP0 * (q11EdgeS004G037082F01AtanDown ^ 2)) = N3.frac (341836225118491401169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (341836225118491401169 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (341836225118491401169 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G037082F01AtanP0 * (q11EdgeS004G037082F01AtanDown ^ 2)) = q11EdgeS004G037082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082F01AtanDown ^ 2) 0 q11EdgeS004G037082F01AtanP0 q11EdgeS004G037082F01AtanP1 q11EdgeS004G037082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_01e9a50439557307 : q11EdgeS004G037082F01AtanP2 = N3.frac (116852004803259931555183306200992894566561) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G037082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082F01AtanP2_exact : (q11EdgeS004G037082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G037082F01AtanP2 := by
  have hBridge1 : q11EdgeS004G037082F01AtanP2 = N3.frac (116852004803259931555183306200992894566561) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_01e9a50439557307
  have hBridge2 : q11EdgeS004G037082F01AtanP1 = N3.frac (341836225118491401169) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_0120871ed043dd0e
  have hBridge3 : q11EdgeS004G037082F01AtanDown = N3.frac (18488813513) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18488813513 : Int) * (18488813513 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (341836225118491401169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G037082F01AtanDown * q11EdgeS004G037082F01AtanDown) = N3.frac (341836225118491401169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082F01AtanDown ^ 2) = (q11EdgeS004G037082F01AtanDown * q11EdgeS004G037082F01AtanDown) := pow_two q11EdgeS004G037082F01AtanDown
  have hBridge10 : (q11EdgeS004G037082F01AtanDown ^ 2) = N3.frac (341836225118491401169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (341836225118491401169 : Int) * (341836225118491401169 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (116852004803259931555183306200992894566561 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G037082F01AtanP1 * (q11EdgeS004G037082F01AtanDown ^ 2)) = N3.frac (116852004803259931555183306200992894566561) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (116852004803259931555183306200992894566561 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (116852004803259931555183306200992894566561 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G037082F01AtanP1 * (q11EdgeS004G037082F01AtanDown ^ 2)) = q11EdgeS004G037082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082F01AtanDown ^ 2) 1 q11EdgeS004G037082F01AtanP1 q11EdgeS004G037082F01AtanP2 q11EdgeS004G037082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_b1c3d5e10ee6e89c : q11EdgeS004G037082F01AtanP3 = N3.frac (39944248219474200475127228043655209526849837888429899823709809) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G037082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082F01AtanP3_exact : (q11EdgeS004G037082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G037082F01AtanP3 := by
  have hBridge1 : q11EdgeS004G037082F01AtanP3 = N3.frac (39944248219474200475127228043655209526849837888429899823709809) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_b1c3d5e10ee6e89c
  have hBridge2 : q11EdgeS004G037082F01AtanP2 = N3.frac (116852004803259931555183306200992894566561) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_01e9a50439557307
  have hBridge3 : q11EdgeS004G037082F01AtanDown = N3.frac (18488813513) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18488813513 : Int) * (18488813513 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (341836225118491401169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G037082F01AtanDown * q11EdgeS004G037082F01AtanDown) = N3.frac (341836225118491401169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082F01AtanDown ^ 2) = (q11EdgeS004G037082F01AtanDown * q11EdgeS004G037082F01AtanDown) := pow_two q11EdgeS004G037082F01AtanDown
  have hBridge10 : (q11EdgeS004G037082F01AtanDown ^ 2) = N3.frac (341836225118491401169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (116852004803259931555183306200992894566561 : Int) * (341836225118491401169 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (39944248219474200475127228043655209526849837888429899823709809 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G037082F01AtanP2 * (q11EdgeS004G037082F01AtanDown ^ 2)) = N3.frac (39944248219474200475127228043655209526849837888429899823709809) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (39944248219474200475127228043655209526849837888429899823709809 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (39944248219474200475127228043655209526849837888429899823709809 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G037082F01AtanP2 * (q11EdgeS004G037082F01AtanDown ^ 2)) = q11EdgeS004G037082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082F01AtanDown ^ 2) 2 q11EdgeS004G037082F01AtanP2 q11EdgeS004G037082F01AtanP3 q11EdgeS004G037082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_9a79e26755daa847 : q11EdgeS004G037082F01AtanP4 = N3.frac (13654391026541082115478529475901062810678081202805562950925689727576706356059366721) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G037082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082F01AtanP4_exact : (q11EdgeS004G037082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G037082F01AtanP4 := by
  have hBridge1 : q11EdgeS004G037082F01AtanP4 = N3.frac (13654391026541082115478529475901062810678081202805562950925689727576706356059366721) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_9a79e26755daa847
  have hBridge2 : q11EdgeS004G037082F01AtanP3 = N3.frac (39944248219474200475127228043655209526849837888429899823709809) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_b1c3d5e10ee6e89c
  have hBridge3 : q11EdgeS004G037082F01AtanDown = N3.frac (18488813513) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18488813513 : Int) * (18488813513 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (341836225118491401169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G037082F01AtanDown * q11EdgeS004G037082F01AtanDown) = N3.frac (341836225118491401169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082F01AtanDown ^ 2) = (q11EdgeS004G037082F01AtanDown * q11EdgeS004G037082F01AtanDown) := pow_two q11EdgeS004G037082F01AtanDown
  have hBridge10 : (q11EdgeS004G037082F01AtanDown ^ 2) = N3.frac (341836225118491401169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (39944248219474200475127228043655209526849837888429899823709809 : Int) * (341836225118491401169 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (13654391026541082115478529475901062810678081202805562950925689727576706356059366721 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G037082F01AtanP3 * (q11EdgeS004G037082F01AtanDown ^ 2)) = N3.frac (13654391026541082115478529475901062810678081202805562950925689727576706356059366721) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13654391026541082115478529475901062810678081202805562950925689727576706356059366721 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (13654391026541082115478529475901062810678081202805562950925689727576706356059366721 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G037082F01AtanP3 * (q11EdgeS004G037082F01AtanDown ^ 2)) = q11EdgeS004G037082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082F01AtanDown ^ 2) 3 q11EdgeS004G037082F01AtanP3 q11EdgeS004G037082F01AtanP4 q11EdgeS004G037082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_0180ab2587762a89 : q11EdgeS004G037082F01AtanP5 = N3.frac (4667565484804606242614467671997785405225269119864036264861090039919119060107153630852810801118099096849) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G037082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082F01AtanP5_exact : (q11EdgeS004G037082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G037082F01AtanP5 := by
  have hBridge1 : q11EdgeS004G037082F01AtanP5 = N3.frac (4667565484804606242614467671997785405225269119864036264861090039919119060107153630852810801118099096849) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_0180ab2587762a89
  have hBridge2 : q11EdgeS004G037082F01AtanP4 = N3.frac (13654391026541082115478529475901062810678081202805562950925689727576706356059366721) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_9a79e26755daa847
  have hBridge3 : q11EdgeS004G037082F01AtanDown = N3.frac (18488813513) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18488813513 : Int) * (18488813513 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (341836225118491401169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G037082F01AtanDown * q11EdgeS004G037082F01AtanDown) = N3.frac (341836225118491401169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082F01AtanDown ^ 2) = (q11EdgeS004G037082F01AtanDown * q11EdgeS004G037082F01AtanDown) := pow_two q11EdgeS004G037082F01AtanDown
  have hBridge10 : (q11EdgeS004G037082F01AtanDown ^ 2) = N3.frac (341836225118491401169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13654391026541082115478529475901062810678081202805562950925689727576706356059366721 : Int) * (341836225118491401169 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (4667565484804606242614467671997785405225269119864036264861090039919119060107153630852810801118099096849 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G037082F01AtanP4 * (q11EdgeS004G037082F01AtanDown ^ 2)) = N3.frac (4667565484804606242614467671997785405225269119864036264861090039919119060107153630852810801118099096849) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4667565484804606242614467671997785405225269119864036264861090039919119060107153630852810801118099096849 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (4667565484804606242614467671997785405225269119864036264861090039919119060107153630852810801118099096849 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G037082F01AtanP4 * (q11EdgeS004G037082F01AtanDown ^ 2)) = q11EdgeS004G037082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082F01AtanDown ^ 2) 4 q11EdgeS004G037082F01AtanP4 q11EdgeS004G037082F01AtanP5 q11EdgeS004G037082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_2ddb1200f9e16da2 : q11EdgeS004G037082F01AtanP6 = N3.frac (1595542965818967834929324331252973803608372368673515262141012236426270722811264053529999339893532114669312508856431442816481) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS004G037082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082F01AtanP6_exact : (q11EdgeS004G037082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G037082F01AtanP6 := by
  have hBridge1 : q11EdgeS004G037082F01AtanP6 = N3.frac (1595542965818967834929324331252973803608372368673515262141012236426270722811264053529999339893532114669312508856431442816481) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_2ddb1200f9e16da2
  have hBridge2 : q11EdgeS004G037082F01AtanP5 = N3.frac (4667565484804606242614467671997785405225269119864036264861090039919119060107153630852810801118099096849) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_0180ab2587762a89
  have hBridge3 : q11EdgeS004G037082F01AtanDown = N3.frac (18488813513) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18488813513 : Int) * (18488813513 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (341836225118491401169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G037082F01AtanDown * q11EdgeS004G037082F01AtanDown) = N3.frac (341836225118491401169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082F01AtanDown ^ 2) = (q11EdgeS004G037082F01AtanDown * q11EdgeS004G037082F01AtanDown) := pow_two q11EdgeS004G037082F01AtanDown
  have hBridge10 : (q11EdgeS004G037082F01AtanDown ^ 2) = N3.frac (341836225118491401169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4667565484804606242614467671997785405225269119864036264861090039919119060107153630852810801118099096849 : Int) * (341836225118491401169 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (1595542965818967834929324331252973803608372368673515262141012236426270722811264053529999339893532114669312508856431442816481 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G037082F01AtanP5 * (q11EdgeS004G037082F01AtanDown ^ 2)) = N3.frac (1595542965818967834929324331252973803608372368673515262141012236426270722811264053529999339893532114669312508856431442816481) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1595542965818967834929324331252973803608372368673515262141012236426270722811264053529999339893532114669312508856431442816481 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (1595542965818967834929324331252973803608372368673515262141012236426270722811264053529999339893532114669312508856431442816481 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G037082F01AtanP5 * (q11EdgeS004G037082F01AtanDown ^ 2)) = q11EdgeS004G037082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082F01AtanDown ^ 2) 5 q11EdgeS004G037082F01AtanP5 q11EdgeS004G037082F01AtanP6 q11EdgeS004G037082F01AtanP5_exact hBridge19
def q11EdgeS004G037082F01AtanSeries : QI := ⟨((154731949205392427496749216776331140018631684463528548523504568961632669388816749732830022781238973394723776936223501126766315922394127734986509243147407 : Rat) / (45045 * 2 ^ 494)), ((154731949207488020751142220719357228442676367689141025544521468827535538573707165094894204383028520961092995535099955157387524902957485708173604783364977 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS004G037082F01AtanShifted : QI := ⟨((68582474013075404035403137458565703073465719982947546466682189652151769473168340151773872880231369485278299340716953377721084286945819066127638995636488425269771684191 : Rat) / (4295825958251953125 * 2 ^ 494)), ((68582474013275255382277452023358564237392363095586730668888740001962195909112087169342056296706171047851410089463547811919047697754124206088277425183058152720640718497 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS004G037082F01AtanPositive : QI := ⟨((276548878209592008917904542233993168864950612251633072632919234674417621132414672285394145879207391599948392124411702623108867771947942206585669372346027485556367214943 : Rat) / (4295825958251953125 * 2 ^ 494)), ((276548878209791860265877444013231216513741193233147516024519891300293232142502565593949242342362945837195871532630914212313818714884089231923850411771296750598031881889 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS004G037082F01AtanValue : QI := ⟨((345976977569 : Rat) / 274877906944), ((691953955139 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_5876398ecc943b8e : q11EdgeS004G037082F01AtanSeries.lo = N3.frac (154731949205392427496749216776331140018631684463528548523504568961632669388816749732830022781238973394723776936223501126766315922394127734986509243147407) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G037082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1fdab14416c80a30 : q11EdgeS004G037082F01AtanSeries.hi = N3.frac (154731949207488020751142220719357228442676367689141025544521468827535538573707165094894204383028520961092995535099955157387524902957485708173604783364977) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G037082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082F01AtanSeries_exact : atser q11EdgeS004G037082F01AtanRatio = q11EdgeS004G037082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G037082F01AtanRatio q11EdgeS004G037082F01AtanDown q11EdgeS004G037082F01AtanUp q11EdgeS004G037082F01AtanH0 q11EdgeS004G037082F01AtanP6 q11EdgeS004G037082F01AtanSeries
    q11EdgeS004G037082F01AtanDown_exact q11EdgeS004G037082F01AtanUp_exact q11EdgeS004G037082F01AtanH0_exact q11EdgeS004G037082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G037082F01AtanDown = N3.frac (18488813513) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G037082F01AtanUp = N3.frac (73955254053) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G037082F01AtanH0 = N3.frac (8520163557127462561068547597142733860248970357297637719367598731903756113571081239132319134756139003810765143089349653) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_1d2144d364fccc2c
  have hBridge7 : q11EdgeS004G037082F01AtanP6 = N3.frac (1595542965818967834929324331252973803608372368673515262141012236426270722811264053529999339893532114669312508856431442816481) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_2ddb1200f9e16da2
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (18488813513 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18488813513 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G037082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (18488813513 : Int) * (8520163557127462561068547597142733860248970357297637719367598731903756113571081239132319134756139003810765143089349653 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (157527715107988377262485750533336257985133816686341002428822161248783830248049369500090406413707770773362833072419746430768260989 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G037082F01AtanDown * q11EdgeS004G037082F01AtanH0) = N3.frac (157527715107988377262485750533336257985133816686341002428822161248783830248049369500090406413707770773362833072419746430768260989) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (18488813513 : Int) * (1595542965818967834929324331252973803608372368673515262141012236426270722811264053529999339893532114669312508856431442816481 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (29499696347005829618153645095629670281589483209866706863884484348336384968109176181516607146304616542997450640164721836903440691907753 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G037082F01AtanDown * q11EdgeS004G037082F01AtanP6) = N3.frac (29499696347005829618153645095629670281589483209866706863884484348336384968109176181516607146304616542997450640164721836903440691907753) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (29499696347005829618153645095629670281589483209866706863884484348336384968109176181516607146304616542997450640164721836903440691907753 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (29499696347005829618153645095629670281589483209866706863884484348336384968109176181516607146304616542997450640164721836903440691907753 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G037082F01AtanDown * q11EdgeS004G037082F01AtanP6) / (13 : Rat)) = N3.frac (29499696347005829618153645095629670281589483209866706863884484348336384968109176181516607146304616542997450640164721836903440691907753) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((157527715107988377262485750533336257985133816686341002428822161248783830248049369500090406413707770773362833072419746430768260989 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (29499696347005829618153645095629670281589483209866706863884484348336384968109176181516607146304616542997450640164721836903440691907753 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (154731949205392427496749216776331140018631684463528548523504568961632669388816749732830022781238973394723776936223501126766315922394127734986509243147407 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G037082F01AtanDown * q11EdgeS004G037082F01AtanH0) - ((q11EdgeS004G037082F01AtanDown * q11EdgeS004G037082F01AtanP6) / (13 : Rat))) = N3.frac (154731949205392427496749216776331140018631684463528548523504568961632669388816749732830022781238973394723776936223501126766315922394127734986509243147407) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((157527715107988377262485750533336257985133816686341002428822161248783830248049369500090406413707770773362833072419746430768260989 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (29499696347005829618153645095629670281589483209866706863884484348336384968109176181516607146304616542997450640164721836903440691907753 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (154731949205392631929644901526730393823392197177143599938623213337911236108293283703977851777829911304811300827216144099099252263916457475830504163875697 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G037082F01AtanDown * q11EdgeS004G037082F01AtanH0) + ((q11EdgeS004G037082F01AtanDown * q11EdgeS004G037082F01AtanP6) / (13 : Rat))) = N3.frac (154731949205392631929644901526730393823392197177143599938623213337911236108293283703977851777829911304811300827216144099099252263916457475830504163875697) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((73955254053 : Int) * 274877906944 - (18488813513 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS004G037082F01AtanUp - q11EdgeS004G037082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((154731949205392631929644901526730393823392197177143599938623213337911236108293283703977851777829911304811300827216144099099252263916457475830504163875697 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (154731949207488020751142220719357228442676367689141025544521468827535538573707165094894204383028520961092995535099955157387524902957485708173604783364977 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G037082F01AtanDown * q11EdgeS004G037082F01AtanH0) + ((q11EdgeS004G037082F01AtanDown * q11EdgeS004G037082F01AtanP6) / (13 : Rat))) + (q11EdgeS004G037082F01AtanUp - q11EdgeS004G037082F01AtanDown)) = N3.frac (154731949207488020751142220719357228442676367689141025544521468827535538573707165094894204383028520961092995535099955157387524902957485708173604783364977) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G037082F01AtanSeries.lo = N3.frac (154731949205392427496749216776331140018631684463528548523504568961632669388816749732830022781238973394723776936223501126766315922394127734986509243147407) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5876398ecc943b8e
  have hBridge52 : q11EdgeS004G037082F01AtanSeries.hi = N3.frac (154731949207488020751142220719357228442676367689141025544521468827535538573707165094894204383028520961092995535099955157387524902957485708173604783364977) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1fdab14416c80a30
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (154731949205392427496749216776331140018631684463528548523504568961632669388816749732830022781238973394723776936223501126766315922394127734986509243147407 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (154731949205392427496749216776331140018631684463528548523504568961632669388816749732830022781238973394723776936223501126766315922394127734986509243147407 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G037082F01AtanDown * q11EdgeS004G037082F01AtanH0) - ((q11EdgeS004G037082F01AtanDown * q11EdgeS004G037082F01AtanP6) / (13 : Rat))) = q11EdgeS004G037082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (154731949207488020751142220719357228442676367689141025544521468827535538573707165094894204383028520961092995535099955157387524902957485708173604783364977 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (154731949207488020751142220719357228442676367689141025544521468827535538573707165094894204383028520961092995535099955157387524902957485708173604783364977 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G037082F01AtanDown * q11EdgeS004G037082F01AtanH0) + ((q11EdgeS004G037082F01AtanDown * q11EdgeS004G037082F01AtanP6) / (13 : Rat))) + (q11EdgeS004G037082F01AtanUp - q11EdgeS004G037082F01AtanDown)) = q11EdgeS004G037082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_5ec1f0a4a71318ae : q11EdgeS004G037082F01AtanShifted.lo = N3.frac (68582474013075404035403137458565703073465719982947546466682189652151769473168340151773872880231369485278299340716953377721084286945819066127638995636488425269771684191) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G037082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e5267cfbc0e8841e : q11EdgeS004G037082F01AtanShifted.hi = N3.frac (68582474013275255382277452023358564237392363095586730668888740001962195909112087169342056296706171047851410089463547811919047697754124206088277425183058152720640718497) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G037082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082F01AtanShifted_exact : atanS q11EdgeS004G037082F01AtanReduced = q11EdgeS004G037082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G037082F01AtanReduced q11EdgeS004G037082F01AtanRatio q11EdgeS004G037082F01AtanIndex q11EdgeS004G037082F01AtanSeries q11EdgeS004G037082F01AtanShifted
    q11EdgeS004G037082F01AtanIndex_exact q11EdgeS004G037082F01AtanRatio_exact q11EdgeS004G037082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G037082F01AtanSeries.lo = N3.frac (154731949205392427496749216776331140018631684463528548523504568961632669388816749732830022781238973394723776936223501126766315922394127734986509243147407) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5876398ecc943b8e
  have hBridge9 : q11EdgeS004G037082F01AtanSeries.hi = N3.frac (154731949207488020751142220719357228442676367689141025544521468827535538573707165094894204383028520961092995535099955157387524902957485708173604783364977) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1fdab14416c80a30
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (154731949205392427496749216776331140018631684463528548523504568961632669388816749732830022781238973394723776936223501126766315922394127734986509243147407 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (68582474013075404035403137458565703073465719982947546466682189652151769473168340151773872880231369485278299340716953377721084286945819066127638995636488425269771684191 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G037082F01AtanSeries.lo) = N3.frac (68582474013075404035403137458565703073465719982947546466682189652151769473168340151773872880231369485278299340716953377721084286945819066127638995636488425269771684191) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (154731949207488020751142220719357228442676367689141025544521468827535538573707165094894204383028520961092995535099955157387524902957485708173604783364977 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (68582474013275255382277452023358564237392363095586730668888740001962195909112087169342056296706171047851410089463547811919047697754124206088277425183058152720640718497 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G037082F01AtanSeries.hi) = N3.frac (68582474013275255382277452023358564237392363095586730668888740001962195909112087169342056296706171047851410089463547811919047697754124206088277425183058152720640718497) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G037082F01AtanShifted.lo = N3.frac (68582474013075404035403137458565703073465719982947546466682189652151769473168340151773872880231369485278299340716953377721084286945819066127638995636488425269771684191) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5ec1f0a4a71318ae
  have hBridge21 : q11EdgeS004G037082F01AtanShifted.hi = N3.frac (68582474013275255382277452023358564237392363095586730668888740001962195909112087169342056296706171047851410089463547811919047697754124206088277425183058152720640718497) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e5267cfbc0e8841e
  have hInt22 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (68582474013075404035403137458565703073465719982947546466682189652151769473168340151773872880231369485278299340716953377721084286945819066127638995636488425269771684191 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (68582474013075404035403137458565703073465719982947546466682189652151769473168340151773872880231369485278299340716953377721084286945819066127638995636488425269771684191 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G037082F01AtanSeries.lo) = q11EdgeS004G037082F01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (68582474013275255382277452023358564237392363095586730668888740001962195909112087169342056296706171047851410089463547811919047697754124206088277425183058152720640718497 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (68582474013275255382277452023358564237392363095586730668888740001962195909112087169342056296706171047851410089463547811919047697754124206088277425183058152720640718497 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G037082F01AtanSeries.hi) = q11EdgeS004G037082F01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G037082F01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_147a9f3ee6452415 : q11EdgeS004G037082F01AtanPositive.lo = N3.frac (276548878209592008917904542233993168864950612251633072632919234674417621132414672285394145879207391599948392124411702623108867771947942206585669372346027485556367214943) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G037082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_19877cd0a4700893 : q11EdgeS004G037082F01AtanPositive.hi = N3.frac (276548878209791860265877444013231216513741193233147516024519891300293232142502565593949242342362945837195871532630914212313818714884089231923850411771296750598031881889) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G037082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082F01AtanPositive_exact : atanP q11EdgeS004G037082F01AtanMagnitude = q11EdgeS004G037082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G037082F01AtanMagnitude q11EdgeS004G037082F01AtanReduced q11EdgeS004G037082F01AtanShifted q11EdgeS004G037082F01AtanPositive
    q11EdgeS004G037082F01AtanReduced_exact q11EdgeS004G037082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G037082F01AtanMagnitude = N3.frac (22165627302049692489221) (7152583400850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7152583400850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7152583400849999999999 rfl
  have hInt7 : (1 : Int) * 7152583400850000000000 < (22165627302049692489221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15013043901199692489220 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G037082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G037082F01AtanShifted.lo = N3.frac (68582474013075404035403137458565703073465719982947546466682189652151769473168340151773872880231369485278299340716953377721084286945819066127638995636488425269771684191) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5ec1f0a4a71318ae
  have hBridge24 : q11EdgeS004G037082F01AtanShifted.hi = N3.frac (68582474013275255382277452023358564237392363095586730668888740001962195909112087169342056296706171047851410089463547811919047697754124206088277425183058152720640718497) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e5267cfbc0e8841e
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (68582474013275255382277452023358564237392363095586730668888740001962195909112087169342056296706171047851410089463547811919047697754124206088277425183058152720640718497 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (276548878209592008917904542233993168864950612251633072632919234674417621132414672285394145879207391599948392124411702623108867771947942206585669372346027485556367214943 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G037082F01AtanShifted.hi) = N3.frac (276548878209592008917904542233993168864950612251633072632919234674417621132414672285394145879207391599948392124411702623108867771947942206585669372346027485556367214943) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (68582474013075404035403137458565703073465719982947546466682189652151769473168340151773872880231369485278299340716953377721084286945819066127638995636488425269771684191 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (276548878209791860265877444013231216513741193233147516024519891300293232142502565593949242342362945837195871532630914212313818714884089231923850411771296750598031881889 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G037082F01AtanShifted.lo) = N3.frac (276548878209791860265877444013231216513741193233147516024519891300293232142502565593949242342362945837195871532630914212313818714884089231923850411771296750598031881889) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G037082F01AtanPositive.lo = N3.frac (276548878209592008917904542233993168864950612251633072632919234674417621132414672285394145879207391599948392124411702623108867771947942206585669372346027485556367214943) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_147a9f3ee6452415
  have hBridge46 : q11EdgeS004G037082F01AtanPositive.hi = N3.frac (276548878209791860265877444013231216513741193233147516024519891300293232142502565593949242342362945837195871532630914212313818714884089231923850411771296750598031881889) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_19877cd0a4700893
  have hInt47 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (276548878209592008917904542233993168864950612251633072632919234674417621132414672285394145879207391599948392124411702623108867771947942206585669372346027485556367214943 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (276548878209592008917904542233993168864950612251633072632919234674417621132414672285394145879207391599948392124411702623108867771947942206585669372346027485556367214943 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G037082F01AtanShifted.hi) = q11EdgeS004G037082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (276548878209791860265877444013231216513741193233147516024519891300293232142502565593949242342362945837195871532630914212313818714884089231923850411771296750598031881889 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (276548878209791860265877444013231216513741193233147516024519891300293232142502565593949242342362945837195871532630914212313818714884089231923850411771296750598031881889 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G037082F01AtanShifted.lo) = q11EdgeS004G037082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G037082F01AtanValue_exact : atanI q11EdgeS004G037082F01AtanArgument = q11EdgeS004G037082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G037082F01AtanArgument q11EdgeS004G037082F01AtanMagnitude q11EdgeS004G037082F01AtanPositive q11EdgeS004G037082F01AtanValue
    q11EdgeS004G037082F01AtanMagnitude_exact q11EdgeS004G037082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G037082F01AtanArgument = N3.frac (22165627302049692489221) (7152583400850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7152583400850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7152583400849999999999 rfl
  have hInt7 : (0 : Int) * 7152583400850000000000 ≤ (22165627302049692489221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22165627302049692489221 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G037082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G037082F01AtanPositive.lo = N3.frac (276548878209592008917904542233993168864950612251633072632919234674417621132414672285394145879207391599948392124411702623108867771947942206585669372346027485556367214943) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_147a9f3ee6452415
  have hBridge10 : q11EdgeS004G037082F01AtanPositive.hi = N3.frac (276548878209791860265877444013231216513741193233147516024519891300293232142502565593949242342362945837195871532630914212313818714884089231923850411771296750598031881889) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_19877cd0a4700893
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1383907910276 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) ≤ (276548878209592008917904542233993168864950612251633072632919234674417621132414672285394145879207391599948392124411702623108867771947942206585669372346027485556367214943 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 101304419133059521189799116713626170635700212486170888062050376902738338058671303313109964688628469300234803402297330119190103543484282980773518843317645503177601056768 rfl
  have hInt13 : (276548878209592008917904542233993168864950612251633072632919234674417621132414672285394145879207391599948392124411702623108867771947942206585669372346027485556367214943 : Int) * 1099511627776 < ((1383907910276 : Int)+1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 118413023755977775782988457061425667243121042726866026766778881294644271277479231621763767205894961701162703023271046956318418432255624537385607684682354496822398943231 rfl
  have hBridge14 : (rdn q11EdgeS004G037082F01AtanPositive.lo) = N3.frac (1383907910276) 1099511627776 := root129_rdn_cert (1383907910276 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1383907910278 : Int)-1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) < (276548878209791860265877444013231216513741193233147516024519891300293232142502565593949242342362945837195871532630914212313818714884089231923850411771296750598031881889 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 101325857166935257445203914252555585478572376426578146100154021705682857242553107163100081685535212182983824858828393989630686226988127004071833428381535917718963748863 rfl
  have hInt17 : (276548878209791860265877444013231216513741193233147516024519891300293232142502565593949242342362945837195871532630914212313818714884089231923850411771296750598031881889 : Int) * 1099511627776 ≤ (1383907910278 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 118391585722102039527583659522496252400248878786458768728675236491699752093597427771773650208988218818413681566739983085877835748751780514087293099618464082281036251136 rfl
  have hBridge18 : (rup q11EdgeS004G037082F01AtanPositive.hi) = N3.frac (1383907910278) 1099511627776 := root129_rup_cert (1383907910278 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G037082F01AtanValue.lo = N3.frac (345976977569) (274877906944) := rfl
  have hBridge20 : q11EdgeS004G037082F01AtanValue.hi = N3.frac (691953955139) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1383907910276 : Int) * 274877906944 = (345976977569 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G037082F01AtanPositive.lo) = q11EdgeS004G037082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1383907910278 : Int) * 549755813888 = (691953955139 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G037082F01AtanPositive.hi) = q11EdgeS004G037082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G037082F01 : EV := ⟨⟨((2157378459501 : Rat) / 1099511627776), ((2157378460577 : Rat) / 1099511627776)⟩, ⟨((2658986654995 : Rat) / 2199023255552), ((664746663917 : Rat) / 549755813888)⟩, ⟨((345976977569 : Rat) / 274877906944), ((691953955139 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G037082F01AtU_exact : edge q11EdgeS004G037082F01U q11EdgeS004G037082Y = q11EdgeS004G037082F01 := by
  refine q11Edge082_exact q11EdgeS004G037082F01U q11EdgeS004G037082Y q11EdgeS004G037082F01LogArgument q11EdgeS004G037082F01AtanArgument q11EdgeS004G037082F01LogValue q11EdgeS004G037082F01AtanValue q11EdgeS004G037082F01
    q11EdgeS004G037082F01LogArgument_exact q11EdgeS004G037082F01AtanArgument_exact q11EdgeS004G037082F01LogValue_exact q11EdgeS004G037082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G037082F01U = N3.frac (22165627302049692489221) (6951124093976657645000) := rfl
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
  have hInt18 : (0 : Int) * 6951124093976657645000 ≤ (22165627302049692489221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22165627302049692489221 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G037082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1390224818795331529 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1390224818795331528 rfl
  have hInt22 : (0 : Int) * 1390224818795331529 ≤ (1430516680170000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1430516680170000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G037082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G037082F01LogValue.lo = N3.frac (2658986654995) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G037082F01LogValue.hi = N3.frac (664746663917) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2658986654995 : Int) * (2199023255552 : Int) = (2658986654995 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082F01LogValue.lo) = N3.frac (2658986654995) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (664746663917 : Int) * (549755813888 : Int) = (664746663917 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082F01LogValue.hi) = N3.frac (664746663917) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G037082F01AtanValue.lo = N3.frac (345976977569) (274877906944) := rfl
  have hBridge37 : q11EdgeS004G037082F01AtanValue.hi = N3.frac (691953955139) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2658986654995 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (459963399443 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082F01LogValue.lo) - (1 : Rat)) = N3.frac (459963399443) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (6951124093976657645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (15285683534882496088403649495040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (22165627302049692489221 : Int) * (459963399443 : Int) * (15285683534882496088403649495040000 : Int) = (10195377284637349119054875794903903 : Int) * 6951124093976657645000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G037082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082F01LogValue.lo) - (1 : Rat))) = N3.frac (10195377284637349119054875794903903) (15285683534882496088403649495040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1390224818795331529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2985485065406737517266337792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1430516680170000000 : Int) * (345976977569 : Int) * (2985485065406737517266337792 : Int) = (3866608104431690914896328125 : Int) * 1390224818795331529 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS004G037082Y * q11EdgeS004G037082F01AtanValue.lo) = N3.frac (3866608104431690914896328125) (2985485065406737517266337792) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (15285683534882496088403649495040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2985485065406737517266337792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (15285683534882496088403649495040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((10195377284637349119054875794903903 : Int) * 2985485065406737517266337792 + (3866608104431690914896328125 : Int) * 15285683534882496088403649495040000) * (15285683534882496088403649495040000 : Int) = (29992410779327606603324075794903903 : Int) * 15285683534882496088403649495040000 * 2985485065406737517266337792 := rfl
  have hBridge57 : ((q11EdgeS004G037082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G037082Y * q11EdgeS004G037082F01AtanValue.lo)) = N3.frac (29992410779327606603324075794903903) (15285683534882496088403649495040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((664746663917 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (114990850029 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082F01LogValue.hi) - (1 : Rat)) = N3.frac (114990850029) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (6951124093976657645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (3821420883720624022100912373760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (22165627302049692489221 : Int) * (114990850029 : Int) * (3821420883720624022100912373760000 : Int) = (2548844324888704073333579710037409 : Int) * 6951124093976657645000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS004G037082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082F01LogValue.hi) - (1 : Rat))) = N3.frac (2548844324888704073333579710037409) (3821420883720624022100912373760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1390224818795331529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (5970970130813475034532675584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1430516680170000000 : Int) * (691953955139 : Int) * (5970970130813475034532675584 : Int) = (7733216208874557741356484375 : Int) * 1390224818795331529 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G037082Y * q11EdgeS004G037082F01AtanValue.hi) = N3.frac (7733216208874557741356484375) (5970970130813475034532675584) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (3821420883720624022100912373760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (5970970130813475034532675584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (3821420883720624022100912373760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((2548844324888704073333579710037409 : Int) * 5970970130813475034532675584 + (7733216208874557741356484375 : Int) * 3821420883720624022100912373760000) * (3821420883720624022100912373760000 : Int) = (7498102698568421027801729710037409 : Int) * 3821420883720624022100912373760000 * 5970970130813475034532675584 := rfl
  have hBridge77 : ((q11EdgeS004G037082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G037082Y * q11EdgeS004G037082F01AtanValue.hi)) = N3.frac (7498102698568421027801729710037409) (3821420883720624022100912373760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (15285683534882496088403649495040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (2157378459501 : Int) * 15285683534882496088403649495040000 ≤ (29992410779327606603324075794903903 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 345858945097251829839772650569728 rfl
  have hInt80 : (29992410779327606603324075794903903 : Int) * 1099511627776 < ((2157378459501 : Int)+1) * 15285683534882496088403649495040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14939824589785244258563876844470271 rfl
  have hBridge81 : (rdn ((q11EdgeS004G037082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G037082Y * q11EdgeS004G037082F01AtanValue.lo))) = N3.frac (2157378459501) 1099511627776 := root129_rdn_cert (2157378459501 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (3821420883720624022100912373760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((2157378460577 : Int)-1) * 3821420883720624022100912373760000 < (7498102698568421027801729710037409 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 405517126235046244193318557712383 rfl
  have hInt84 : (7498102698568421027801729710037409 : Int) * 1099511627776 ≤ (2157378460577 : Int) * 3821420883720624022100912373760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3415903757485577777907593816047616 rfl
  have hBridge85 : (rup ((q11EdgeS004G037082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G037082Y * q11EdgeS004G037082F01AtanValue.hi))) = N3.frac (2157378460577) 1099511627776 := root129_rup_cert (2157378460577 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G037082F01.g.lo = N3.frac (2157378459501) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (2157378459501 : Int) * 1099511627776 = (2157378459501 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G037082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G037082Y * q11EdgeS004G037082F01AtanValue.lo))) = q11EdgeS004G037082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G037082F01.g.hi = N3.frac (2157378460577) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2157378460577 : Int) * 1099511627776 = (2157378460577 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G037082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G037082Y * q11EdgeS004G037082F01AtanValue.hi))) = q11EdgeS004G037082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G037082F01.l.lo = N3.frac (2658986654995) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2658986654995 : Int) * 2199023255552 = (2658986654995 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082F01LogValue.lo) = q11EdgeS004G037082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G037082F01.l.hi = N3.frac (664746663917) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (664746663917 : Int) * 549755813888 = (664746663917 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082F01LogValue.hi) = q11EdgeS004G037082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G037082F01.a.lo = N3.frac (345976977569) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (345976977569 : Int) * 274877906944 = (345976977569 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS004G037082F01AtanValue.lo = q11EdgeS004G037082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G037082F01.a.hi = N3.frac (691953955139) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (691953955139 : Int) * 549755813888 = (691953955139 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G037082F01AtanValue.hi = q11EdgeS004G037082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G037082F01_exact : edge (q11EdgeS004G037082X + frequencyEdge 1) q11EdgeS004G037082Y = q11EdgeS004G037082F01 := by
  rw [q11EdgeS004G037082F01U_exact]
  exact q11EdgeS004G037082F01AtU_exact

end Li2Lean.P0.Q11Data
end
