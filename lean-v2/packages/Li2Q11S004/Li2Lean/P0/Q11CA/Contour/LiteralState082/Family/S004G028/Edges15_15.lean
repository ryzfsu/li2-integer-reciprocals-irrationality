/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G028.Coordinates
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
def q11EdgeS004G028082E2U : Rat := ((-450144254738321218279 : Rat) / 6154378315848907645000)
def q11EdgeS004G028082E2LogArgument : Rat := ((30471006480790201530296761459092986763721841 : Rat) / 37876372454591236829372080539739446025000000)
def q11EdgeS004G028082E2AtanArgument : Rat := ((-450144254738321218279 : Rat) / 5501670349150000000000)
theorem q11EdgeS004G028082E2U_exact : q11EdgeS004G028082X - 2 = q11EdgeS004G028082E2U := by
  have hBridge1 : q11EdgeS004G028082X = N3.frac (11858612376959494071721) (6154378315848907645000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (6154378315848907645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6154378315848907645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11858612376959494071721 : Int) * 1 - (2 : Int) * 6154378315848907645000) * (6154378315848907645000 : Int) = (-450144254738321218279 : Int) * 6154378315848907645000 * 1 := rfl
  have hBridge7 : (q11EdgeS004G028082X - (2 : Rat)) = N3.frac (-450144254738321218279) (6154378315848907645000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G028082E2U = N3.frac (-450144254738321218279) (6154378315848907645000) := rfl
  have hInt9 : (6154378315848907645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6154378315848907645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (-450144254738321218279 : Int) * 6154378315848907645000 = (-450144254738321218279 : Int) * 6154378315848907645000 := rfl
  have hBridge12 : (q11EdgeS004G028082X - (2 : Rat)) = q11EdgeS004G028082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G028082E2LogArgument_exact : q11EdgeS004G028082E2U ^ 2 + q11EdgeS004G028082Y ^ 2 = q11EdgeS004G028082E2LogArgument := by
  have hBridge1 : q11EdgeS004G028082E2U = N3.frac (-450144254738321218279) (6154378315848907645000) := rfl
  have hInt2 : (6154378315848907645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (6154378315848907645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (37876372454591236829372080539739446025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-450144254738321218279 : Int) * (-450144254738321218279 : Int) * (37876372454591236829372080539739446025000000 : Int) = (202629850073918624574261459092986763721841 : Int) * 6154378315848907645000 * 6154378315848907645000 := rfl
  have hBridge6 : (q11EdgeS004G028082E2U * q11EdgeS004G028082E2U) = N3.frac (202629850073918624574261459092986763721841) (37876372454591236829372080539739446025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082E2U ^ 2) = (q11EdgeS004G028082E2U * q11EdgeS004G028082E2U) := pow_two q11EdgeS004G028082E2U
  have hBridge8 : (q11EdgeS004G028082E2U ^ 2) = N3.frac (202629850073918624574261459092986763721841) (37876372454591236829372080539739446025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082Y = N3.frac (1100334069830000000) (1230875663169781529) := rfl
  have hInt10 : (1230875663169781529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1230875663169781529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1515054898183649473174883221589577841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1100334069830000000 : Int) * (1100334069830000000 : Int) * (1515054898183649473174883221589577841 : Int) = (1210735065228651316228900000000000000 : Int) * 1230875663169781529 * 1230875663169781529 := rfl
  have hBridge14 : (q11EdgeS004G028082Y * q11EdgeS004G028082Y) = N3.frac (1210735065228651316228900000000000000) (1515054898183649473174883221589577841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G028082Y ^ 2) = (q11EdgeS004G028082Y * q11EdgeS004G028082Y) := pow_two q11EdgeS004G028082Y
  have hBridge16 : (q11EdgeS004G028082Y ^ 2) = N3.frac (1210735065228651316228900000000000000) (1515054898183649473174883221589577841) := hBridge15.trans hBridge14
  have hInt17 : (37876372454591236829372080539739446025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1515054898183649473174883221589577841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (37876372454591236829372080539739446025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((202629850073918624574261459092986763721841 : Int) * 1515054898183649473174883221589577841 + (1210735065228651316228900000000000000 : Int) * 37876372454591236829372080539739446025000000) * (37876372454591236829372080539739446025000000 : Int) = (30471006480790201530296761459092986763721841 : Int) * 37876372454591236829372080539739446025000000 * 1515054898183649473174883221589577841 := rfl
  have hBridge21 : ((q11EdgeS004G028082E2U ^ 2) + (q11EdgeS004G028082Y ^ 2)) = N3.frac (30471006480790201530296761459092986763721841) (37876372454591236829372080539739446025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G028082E2LogArgument = N3.frac (30471006480790201530296761459092986763721841) (37876372454591236829372080539739446025000000) := rfl
  have hInt23 : (37876372454591236829372080539739446025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (37876372454591236829372080539739446025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (30471006480790201530296761459092986763721841 : Int) * 37876372454591236829372080539739446025000000 = (30471006480790201530296761459092986763721841 : Int) * 37876372454591236829372080539739446025000000 := rfl
  have hBridge26 : ((q11EdgeS004G028082E2U ^ 2) + (q11EdgeS004G028082Y ^ 2)) = q11EdgeS004G028082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G028082E2AtanArgument_exact : q11EdgeS004G028082E2U / q11EdgeS004G028082Y = q11EdgeS004G028082E2AtanArgument := by
  have hBridge1 : q11EdgeS004G028082E2U = N3.frac (-450144254738321218279) (6154378315848907645000) := rfl
  have hBridge2 : q11EdgeS004G028082Y = N3.frac (1100334069830000000) (1230875663169781529) := rfl
  have hInt3 : (6154378315848907645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1230875663169781529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5501670349150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1100334069830000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-450144254738321218279 : Int) * 1230875663169781529 * (5501670349150000000000 : Int) = (-450144254738321218279 : Int) * 6154378315848907645000 * (1100334069830000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G028082E2U / q11EdgeS004G028082Y) = N3.frac (-450144254738321218279) (5501670349150000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G028082E2AtanArgument = N3.frac (-450144254738321218279) (5501670349150000000000) := rfl
  have hInt10 : (5501670349150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5501670349150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (-450144254738321218279 : Int) * 5501670349150000000000 = (-450144254738321218279 : Int) * 5501670349150000000000 := rfl
  have hBridge13 : (q11EdgeS004G028082E2U / q11EdgeS004G028082Y) = q11EdgeS004G028082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G028082E2LogK : Int := 0
def q11EdgeS004G028082E2LogDown : Rat := ((884541569439 : Rat) / 1099511627776)
def q11EdgeS004G028082E2LogUp : Rat := ((27641924045 : Rat) / 34359738368)
def q11EdgeS004G028082E2LogY : Rat := ((-214970058337 : Rat) / 1984053197215)
theorem q11EdgeS004G028082E2LogK_exact : logRed q11EdgeS004G028082E2LogArgument = q11EdgeS004G028082E2LogK := by
  have hBridge1 : q11EdgeS004G028082E2LogArgument = N3.frac (30471006480790201530296761459092986763721841) (37876372454591236829372080539739446025000000) := rfl
  have hInt2 : (37876372454591236829372080539739446025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (18793723140750274121102353602859556994719761 : Int) * 30471006480790201530296761459092986763721841 + (-15119284728402288343029460463678209042798126 : Int) * 37876372454591236829372080539739446025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G028082E2LogArgument.num = (30471006480790201530296761459092986763721841 : Int) ∧ q11EdgeS004G028082E2LogArgument.den = (37876372454591236829372080539739446025000000 : Nat) := N3.canonical hInt2 (18793723140750274121102353602859556994719761) (-15119284728402288343029460463678209042798126) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 30471006480790201530296761459092986763721841 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (30471006480790201530296761459092986763721841 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 30471006480790201530296761459092986763721841 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 37876372454591236829372080539739446025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (37876372454591236829372080539739446025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 37876372454591236829372080539739446025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (37876372454591236829372080539739446025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (37876372454591236829372080539739446025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (30471006480790201530296761459092986763721841 : Int) * 1 * (37876372454591236829372080539739446025000000 : Int) = (30471006480790201530296761459092986763721841 : Int) * 37876372454591236829372080539739446025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS004G028082E2LogArgument / pow2z (0 : Int)) = N3.frac (30471006480790201530296761459092986763721841) (37876372454591236829372080539739446025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (37876372454591236829372080539739446025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37876372454591236829372080539739446024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (30471006480790201530296761459092986763721841 : Int) * 3 ≤ (4 : Int) * 37876372454591236829372080539739446025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 60092470375994342726598037781678823808834477 rfl
  have hBridge42 : (q11EdgeS004G028082E2LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (37876372454591236829372080539739446025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37876372454591236829372080539739446024999999 rfl
  have hInt45 : (2 : Int) * 37876372454591236829372080539739446025000000 ≤ (30471006480790201530296761459092986763721841 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15660274533188130932146123297800068241165523 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G028082E2LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 144 = 0 := rfl
  have he : (Nat.log2 q11EdgeS004G028082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G028082E2LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 30471006480790201530296761459092986763721841 : Int) - (Nat.log2 37876372454591236829372080539739446025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G028082E2LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS004G028082E2LogDown_exact : rdn (q11EdgeS004G028082E2LogArgument / pow2z q11EdgeS004G028082E2LogK) = q11EdgeS004G028082E2LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G028082E2LogK = pow2z (0 : Int) := by simp only [q11EdgeS004G028082E2LogK]
  have hBridge8 : pow2z q11EdgeS004G028082E2LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082E2LogArgument = N3.frac (30471006480790201530296761459092986763721841) (37876372454591236829372080539739446025000000) := rfl
  have hInt10 : (37876372454591236829372080539739446025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (37876372454591236829372080539739446025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30471006480790201530296761459092986763721841 : Int) * 1 * (37876372454591236829372080539739446025000000 : Int) = (30471006480790201530296761459092986763721841 : Int) * 37876372454591236829372080539739446025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS004G028082E2LogArgument / pow2z q11EdgeS004G028082E2LogK) = N3.frac (30471006480790201530296761459092986763721841) (37876372454591236829372080539739446025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (37876372454591236829372080539739446025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (884541569439 : Int) * 37876372454591236829372080539739446025000000 ≤ (30471006480790201530296761459092986763721841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26438373058759998718670918035493672018455616 rfl
  have hInt18 : (30471006480790201530296761459092986763721841 : Int) * 1099511627776 < ((884541569439 : Int)+1) * 37876372454591236829372080539739446025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11437999395831238110701162504245774006544383 rfl
  have hBridge19 : (rdn (q11EdgeS004G028082E2LogArgument / pow2z q11EdgeS004G028082E2LogK)) = N3.frac (884541569439) 1099511627776 := root129_rdn_cert (884541569439 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G028082E2LogDown = N3.frac (884541569439) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (884541569439 : Int) * 1099511627776 = (884541569439 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G028082E2LogArgument / pow2z q11EdgeS004G028082E2LogK)) = q11EdgeS004G028082E2LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G028082E2LogUp_exact : rup (q11EdgeS004G028082E2LogArgument / pow2z q11EdgeS004G028082E2LogK) = q11EdgeS004G028082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G028082E2LogK = pow2z (0 : Int) := by simp only [q11EdgeS004G028082E2LogK]
  have hBridge8 : pow2z q11EdgeS004G028082E2LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082E2LogArgument = N3.frac (30471006480790201530296761459092986763721841) (37876372454591236829372080539739446025000000) := rfl
  have hInt10 : (37876372454591236829372080539739446025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (37876372454591236829372080539739446025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30471006480790201530296761459092986763721841 : Int) * 1 * (37876372454591236829372080539739446025000000 : Int) = (30471006480790201530296761459092986763721841 : Int) * 37876372454591236829372080539739446025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS004G028082E2LogArgument / pow2z q11EdgeS004G028082E2LogK) = N3.frac (30471006480790201530296761459092986763721841) (37876372454591236829372080539739446025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (37876372454591236829372080539739446025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((884541569440 : Int)-1) * 37876372454591236829372080539739446025000000 < (30471006480790201530296761459092986763721841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26438373058759998718670918035493672018455615 rfl
  have hInt18 : (30471006480790201530296761459092986763721841 : Int) * 1099511627776 ≤ (884541569440 : Int) * 37876372454591236829372080539739446025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11437999395831238110701162504245774006544384 rfl
  have hBridge19 : (rup (q11EdgeS004G028082E2LogArgument / pow2z q11EdgeS004G028082E2LogK)) = N3.frac (884541569440) 1099511627776 := root129_rup_cert (884541569440 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G028082E2LogUp = N3.frac (27641924045) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (884541569440 : Int) * 34359738368 = (27641924045 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G028082E2LogArgument / pow2z q11EdgeS004G028082E2LogK)) = q11EdgeS004G028082E2LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G028082E2LogY_exact : logCoordinate q11EdgeS004G028082E2LogDown = q11EdgeS004G028082E2LogY := by
  have hBridge1 : q11EdgeS004G028082E2LogDown = N3.frac (884541569439) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((884541569439 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-214970058337 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G028082E2LogDown - (1 : Rat)) = N3.frac (-214970058337) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((884541569439 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1984053197215 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G028082E2LogDown + (1 : Rat)) = N3.frac (1984053197215) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1984053197215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1984053197215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-214970058337 : Int) * 1099511627776 * (1984053197215 : Int) = (-214970058337 : Int) * 1099511627776 * (1984053197215 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G028082E2LogDown - (1 : Rat)) / (q11EdgeS004G028082E2LogDown + (1 : Rat))) = N3.frac (-214970058337) (1984053197215) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G028082E2LogDown = ((q11EdgeS004G028082E2LogDown - (1 : Rat)) / (q11EdgeS004G028082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G028082E2LogDown = N3.frac (-214970058337) (1984053197215) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G028082E2LogY = N3.frac (-214970058337) (1984053197215) := rfl
  have hInt23 : (1984053197215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1984053197215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-214970058337 : Int) * 1984053197215 = (-214970058337 : Int) * 1984053197215 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G028082E2LogDown = q11EdgeS004G028082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G028082E2LogH0 : Rat := ((657619273189949422073604275486033371898038100851085086503322258776644142001196123026634488767444143520558354041872129263090812 : Rat) / 655037795067667198651595461613728404539806262809981812740092825147170313275766798242380552553586335568440354326884673408203125)
def q11EdgeS004G028082E2LogH1 : Rat := ((55861488028499503915029460095252682430633274389487533073781836990687174640153962083435567437987028423 : Rat) / 166402456871801899717008881796528076713918547840631487068080579289353553348483661499722997551833203125)
def q11EdgeS004G028082E2LogH2 : Rat := ((8525952792650302763567395620477366050800607638480774224854419331486470119392 : Rat) / 42272030501860524538763170832210953039210411162174869954546029131864946203125)
def q11EdgeS004G028082E2LogH3 : Rat := ((1548223345253027300450114896344006701609351591589743 : Rat) / 10738570790014782805370272953876916324349181791683125)
def q11EdgeS004G028082E2LogH4 : Rat := ((43717047117002419170168596 : Rat) / 389710241848527304691866275)
def q11EdgeS004G028082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G028082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G028082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G028082E2LogP1 : Rat := ((46212125981413183205569 : Rat) / 3936467089379063683756225)
def q11EdgeS004G028082E2LogP2 : Rat := ((2135560587722003361059146817937742274512613761 : Rat) / 15495773145764477352626656499100889356925226250625)
def q11EdgeS004G028082E2LogP3 : Rat := ((98688794920749998896292517315071226993730114879779911461894761235009 : Rat) / 60998601012785749695184950695831101066681689988708326052735972773253890625)
def q11EdgeS004G028082E2LogP4 : Rat := ((4560619023831548412640177893849318766116253532662819389960584676035187738110437895966565121 : Rat) / 240118985384995526287170103602493617191801656335687571526811802726339903821765745309845595312890625)
def q11EdgeS004G028082E2LogP5 : Rat := ((210755900882533127754874156430623446111534854879601329458646449833321370775551669182556672332286269813340968358849 : Rat) / 945220483503127270781523032631642719393659830894634650418604365291732053788985278849033986368811451036710468004162587890625)
def q11EdgeS004G028082E2LogP6 : Rat := ((9739478242909850780933439677619666686096813041590222723643883168290321249505378680766339863778987590103933796803706664743972830927230081 : Rat) / 3720829325517026688448392252667269454345040886483394965873403958428025864486888708795857023793173109415089879424477620003063147703704366699462890625)
theorem q11EdgeS004G028082E2LogH6_exact : hsum (q11EdgeS004G028082E2LogY ^ 2) 6 0 = q11EdgeS004G028082E2LogH6 := by
  have hBridge1 : q11EdgeS004G028082E2LogY = N3.frac (-214970058337) (1984053197215) := rfl
  have hInt2 : (1984053197215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1984053197215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3936467089379063683756225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-214970058337 : Int) * (-214970058337 : Int) * (3936467089379063683756225 : Int) = (46212125981413183205569 : Int) * 1984053197215 * 1984053197215 := rfl
  have hBridge6 : (q11EdgeS004G028082E2LogY * q11EdgeS004G028082E2LogY) = N3.frac (46212125981413183205569) (3936467089379063683756225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082E2LogY ^ 2) = (q11EdgeS004G028082E2LogY * q11EdgeS004G028082E2LogY) := pow_two q11EdgeS004G028082E2LogY
  have hBridge8 : (q11EdgeS004G028082E2LogY ^ 2) = N3.frac (46212125981413183205569) (3936467089379063683756225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G028082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G028082E2LogH5_exact : hsum (q11EdgeS004G028082E2LogY ^ 2) 5 1 = q11EdgeS004G028082E2LogH5 := by
  have hBridge1 : q11EdgeS004G028082E2LogY = N3.frac (-214970058337) (1984053197215) := rfl
  have hInt2 : (1984053197215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1984053197215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3936467089379063683756225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-214970058337 : Int) * (-214970058337 : Int) * (3936467089379063683756225 : Int) = (46212125981413183205569 : Int) * 1984053197215 * 1984053197215 := rfl
  have hBridge6 : (q11EdgeS004G028082E2LogY * q11EdgeS004G028082E2LogY) = N3.frac (46212125981413183205569) (3936467089379063683756225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082E2LogY ^ 2) = (q11EdgeS004G028082E2LogY * q11EdgeS004G028082E2LogY) := pow_two q11EdgeS004G028082E2LogY
  have hBridge8 : (q11EdgeS004G028082E2LogY ^ 2) = N3.frac (46212125981413183205569) (3936467089379063683756225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G028082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3936467089379063683756225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (46212125981413183205569 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3936467089379063683756225 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G028082E2LogY ^ 2) * q11EdgeS004G028082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G028082E2LogY ^ 2) * q11EdgeS004G028082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G028082E2LogY ^ 2) * q11EdgeS004G028082E2LogH6)) = q11EdgeS004G028082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G028082E2LogY ^ 2) 5 0 q11EdgeS004G028082E2LogH6 q11EdgeS004G028082E2LogH5 q11EdgeS004G028082E2LogH6_exact hBridge32
theorem q11EdgeS004G028082E2LogH4_exact : hsum (q11EdgeS004G028082E2LogY ^ 2) 4 2 = q11EdgeS004G028082E2LogH4 := by
  have hBridge1 : q11EdgeS004G028082E2LogY = N3.frac (-214970058337) (1984053197215) := rfl
  have hInt2 : (1984053197215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1984053197215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3936467089379063683756225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-214970058337 : Int) * (-214970058337 : Int) * (3936467089379063683756225 : Int) = (46212125981413183205569 : Int) * 1984053197215 * 1984053197215 := rfl
  have hBridge6 : (q11EdgeS004G028082E2LogY * q11EdgeS004G028082E2LogY) = N3.frac (46212125981413183205569) (3936467089379063683756225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082E2LogY ^ 2) = (q11EdgeS004G028082E2LogY * q11EdgeS004G028082E2LogY) := pow_two q11EdgeS004G028082E2LogY
  have hBridge8 : (q11EdgeS004G028082E2LogY ^ 2) = N3.frac (46212125981413183205569) (3936467089379063683756225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082E2LogH4 = N3.frac (43717047117002419170168596) (389710241848527304691866275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G028082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3936467089379063683756225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (43301137983169700521318475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (46212125981413183205569 : Int) * (1 : Int) * (43301137983169700521318475 : Int) = (46212125981413183205569 : Int) * 3936467089379063683756225 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G028082E2LogY ^ 2) * q11EdgeS004G028082E2LogH5) = N3.frac (46212125981413183205569) (43301137983169700521318475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (43301137983169700521318475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (389710241848527304691866275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 43301137983169700521318475 + (46212125981413183205569 : Int) * 9) * (389710241848527304691866275 : Int) = (43717047117002419170168596 : Int) * 9 * 43301137983169700521318475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G028082E2LogY ^ 2) * q11EdgeS004G028082E2LogH5)) = N3.frac (43717047117002419170168596) (389710241848527304691866275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (389710241848527304691866275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (389710241848527304691866275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (43717047117002419170168596 : Int) * 389710241848527304691866275 = (43717047117002419170168596 : Int) * 389710241848527304691866275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G028082E2LogY ^ 2) * q11EdgeS004G028082E2LogH5)) = q11EdgeS004G028082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G028082E2LogY ^ 2) 4 1 q11EdgeS004G028082E2LogH5 q11EdgeS004G028082E2LogH4 q11EdgeS004G028082E2LogH5_exact hBridge32
theorem q11EdgeS004G028082E2LogH3_exact : hsum (q11EdgeS004G028082E2LogY ^ 2) 3 3 = q11EdgeS004G028082E2LogH3 := by
  have hBridge1 : q11EdgeS004G028082E2LogY = N3.frac (-214970058337) (1984053197215) := rfl
  have hInt2 : (1984053197215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1984053197215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3936467089379063683756225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-214970058337 : Int) * (-214970058337 : Int) * (3936467089379063683756225 : Int) = (46212125981413183205569 : Int) * 1984053197215 * 1984053197215 := rfl
  have hBridge6 : (q11EdgeS004G028082E2LogY * q11EdgeS004G028082E2LogY) = N3.frac (46212125981413183205569) (3936467089379063683756225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082E2LogY ^ 2) = (q11EdgeS004G028082E2LogY * q11EdgeS004G028082E2LogY) := pow_two q11EdgeS004G028082E2LogY
  have hBridge8 : (q11EdgeS004G028082E2LogY ^ 2) = N3.frac (46212125981413183205569) (3936467089379063683756225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082E2LogH3 = N3.frac (1548223345253027300450114896344006701609351591589743) (10738570790014782805370272953876916324349181791683125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G028082E2LogH4 = N3.frac (43717047117002419170168596) (389710241848527304691866275) := rfl
  have hInt19 : (3936467089379063683756225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (389710241848527304691866275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1534081541430683257910038993410988046335597398811875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (46212125981413183205569 : Int) * (43717047117002419170168596 : Int) * (1534081541430683257910038993410988046335597398811875 : Int) = (2020257688906291791439414704716950753393456111124 : Int) * 3936467089379063683756225 * 389710241848527304691866275 := rfl
  have hBridge23 : ((q11EdgeS004G028082E2LogY ^ 2) * q11EdgeS004G028082E2LogH4) = N3.frac (2020257688906291791439414704716950753393456111124) (1534081541430683257910038993410988046335597398811875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1534081541430683257910038993410988046335597398811875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10738570790014782805370272953876916324349181791683125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1534081541430683257910038993410988046335597398811875 + (2020257688906291791439414704716950753393456111124 : Int) * 7) * (10738570790014782805370272953876916324349181791683125 : Int) = (1548223345253027300450114896344006701609351591589743 : Int) * 7 * 1534081541430683257910038993410988046335597398811875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G028082E2LogY ^ 2) * q11EdgeS004G028082E2LogH4)) = N3.frac (1548223345253027300450114896344006701609351591589743) (10738570790014782805370272953876916324349181791683125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10738570790014782805370272953876916324349181791683125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10738570790014782805370272953876916324349181791683125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1548223345253027300450114896344006701609351591589743 : Int) * 10738570790014782805370272953876916324349181791683125 = (1548223345253027300450114896344006701609351591589743 : Int) * 10738570790014782805370272953876916324349181791683125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G028082E2LogY ^ 2) * q11EdgeS004G028082E2LogH4)) = q11EdgeS004G028082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G028082E2LogY ^ 2) 3 2 q11EdgeS004G028082E2LogH4 q11EdgeS004G028082E2LogH3 q11EdgeS004G028082E2LogH4_exact hBridge32
theorem q11EdgeS004G028082E2LogH2_exact : hsum (q11EdgeS004G028082E2LogY ^ 2) 2 4 = q11EdgeS004G028082E2LogH2 := by
  have hBridge1 : q11EdgeS004G028082E2LogY = N3.frac (-214970058337) (1984053197215) := rfl
  have hInt2 : (1984053197215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1984053197215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3936467089379063683756225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-214970058337 : Int) * (-214970058337 : Int) * (3936467089379063683756225 : Int) = (46212125981413183205569 : Int) * 1984053197215 * 1984053197215 := rfl
  have hBridge6 : (q11EdgeS004G028082E2LogY * q11EdgeS004G028082E2LogY) = N3.frac (46212125981413183205569) (3936467089379063683756225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082E2LogY ^ 2) = (q11EdgeS004G028082E2LogY * q11EdgeS004G028082E2LogY) := pow_two q11EdgeS004G028082E2LogY
  have hBridge8 : (q11EdgeS004G028082E2LogY ^ 2) = N3.frac (46212125981413183205569) (3936467089379063683756225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082E2LogH2 = N3.frac (8525952792650302763567395620477366050800607638480774224854419331486470119392) (42272030501860524538763170832210953039210411162174869954546029131864946203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G028082E2LogH3 = N3.frac (1548223345253027300450114896344006701609351591589743) (10738570790014782805370272953876916324349181791683125) := rfl
  have hInt19 : (3936467089379063683756225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10738570790014782805370272953876916324349181791683125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (42272030501860524538763170832210953039210411162174869954546029131864946203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (46212125981413183205569 : Int) * (1548223345253027300450114896344006701609351591589743 : Int) * (42272030501860524538763170832210953039210411162174869954546029131864946203125 : Int) = (71546692278197855814761454035175442958525406045800233945213505113480878767 : Int) * 3936467089379063683756225 * 10738570790014782805370272953876916324349181791683125 := rfl
  have hBridge23 : ((q11EdgeS004G028082E2LogY ^ 2) * q11EdgeS004G028082E2LogH3) = N3.frac (71546692278197855814761454035175442958525406045800233945213505113480878767) (42272030501860524538763170832210953039210411162174869954546029131864946203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42272030501860524538763170832210953039210411162174869954546029131864946203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (42272030501860524538763170832210953039210411162174869954546029131864946203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 42272030501860524538763170832210953039210411162174869954546029131864946203125 + (71546692278197855814761454035175442958525406045800233945213505113480878767 : Int) * 5) * (42272030501860524538763170832210953039210411162174869954546029131864946203125 : Int) = (8525952792650302763567395620477366050800607638480774224854419331486470119392 : Int) * 5 * 42272030501860524538763170832210953039210411162174869954546029131864946203125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G028082E2LogY ^ 2) * q11EdgeS004G028082E2LogH3)) = N3.frac (8525952792650302763567395620477366050800607638480774224854419331486470119392) (42272030501860524538763170832210953039210411162174869954546029131864946203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (42272030501860524538763170832210953039210411162174869954546029131864946203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (42272030501860524538763170832210953039210411162174869954546029131864946203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8525952792650302763567395620477366050800607638480774224854419331486470119392 : Int) * 42272030501860524538763170832210953039210411162174869954546029131864946203125 = (8525952792650302763567395620477366050800607638480774224854419331486470119392 : Int) * 42272030501860524538763170832210953039210411162174869954546029131864946203125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G028082E2LogY ^ 2) * q11EdgeS004G028082E2LogH3)) = q11EdgeS004G028082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G028082E2LogY ^ 2) 2 3 q11EdgeS004G028082E2LogH3 q11EdgeS004G028082E2LogH2 q11EdgeS004G028082E2LogH3_exact hBridge32
theorem q11EdgeS004G028082E2LogH1_exact : hsum (q11EdgeS004G028082E2LogY ^ 2) 1 5 = q11EdgeS004G028082E2LogH1 := by
  have hBridge1 : q11EdgeS004G028082E2LogY = N3.frac (-214970058337) (1984053197215) := rfl
  have hInt2 : (1984053197215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1984053197215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3936467089379063683756225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-214970058337 : Int) * (-214970058337 : Int) * (3936467089379063683756225 : Int) = (46212125981413183205569 : Int) * 1984053197215 * 1984053197215 := rfl
  have hBridge6 : (q11EdgeS004G028082E2LogY * q11EdgeS004G028082E2LogY) = N3.frac (46212125981413183205569) (3936467089379063683756225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082E2LogY ^ 2) = (q11EdgeS004G028082E2LogY * q11EdgeS004G028082E2LogY) := pow_two q11EdgeS004G028082E2LogY
  have hBridge8 : (q11EdgeS004G028082E2LogY ^ 2) = N3.frac (46212125981413183205569) (3936467089379063683756225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082E2LogH1 = N3.frac (55861488028499503915029460095252682430633274389487533073781836990687174640153962083435567437987028423) (166402456871801899717008881796528076713918547840631487068080579289353553348483661499722997551833203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G028082E2LogH2 = N3.frac (8525952792650302763567395620477366050800607638480774224854419331486470119392) (42272030501860524538763170832210953039210411162174869954546029131864946203125) := rfl
  have hInt19 : (3936467089379063683756225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (42272030501860524538763170832210953039210411162174869954546029131864946203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (166402456871801899717008881796528076713918547840631487068080579289353553348483661499722997551833203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (46212125981413183205569 : Int) * (8525952792650302763567395620477366050800607638480774224854419331486470119392 : Int) * (166402456871801899717008881796528076713918547840631487068080579289353553348483661499722997551833203125 : Int) = (394002404565537342693166163076656859327091775943704051088310560902656857326074916861234920709294048 : Int) * 3936467089379063683756225 * 42272030501860524538763170832210953039210411162174869954546029131864946203125 := rfl
  have hBridge23 : ((q11EdgeS004G028082E2LogY ^ 2) * q11EdgeS004G028082E2LogH2) = N3.frac (394002404565537342693166163076656859327091775943704051088310560902656857326074916861234920709294048) (166402456871801899717008881796528076713918547840631487068080579289353553348483661499722997551833203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (166402456871801899717008881796528076713918547840631487068080579289353553348483661499722997551833203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (166402456871801899717008881796528076713918547840631487068080579289353553348483661499722997551833203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 166402456871801899717008881796528076713918547840631487068080579289353553348483661499722997551833203125 + (394002404565537342693166163076656859327091775943704051088310560902656857326074916861234920709294048 : Int) * 3) * (166402456871801899717008881796528076713918547840631487068080579289353553348483661499722997551833203125 : Int) = (55861488028499503915029460095252682430633274389487533073781836990687174640153962083435567437987028423 : Int) * 3 * 166402456871801899717008881796528076713918547840631487068080579289353553348483661499722997551833203125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G028082E2LogY ^ 2) * q11EdgeS004G028082E2LogH2)) = N3.frac (55861488028499503915029460095252682430633274389487533073781836990687174640153962083435567437987028423) (166402456871801899717008881796528076713918547840631487068080579289353553348483661499722997551833203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (166402456871801899717008881796528076713918547840631487068080579289353553348483661499722997551833203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (166402456871801899717008881796528076713918547840631487068080579289353553348483661499722997551833203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (55861488028499503915029460095252682430633274389487533073781836990687174640153962083435567437987028423 : Int) * 166402456871801899717008881796528076713918547840631487068080579289353553348483661499722997551833203125 = (55861488028499503915029460095252682430633274389487533073781836990687174640153962083435567437987028423 : Int) * 166402456871801899717008881796528076713918547840631487068080579289353553348483661499722997551833203125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G028082E2LogY ^ 2) * q11EdgeS004G028082E2LogH2)) = q11EdgeS004G028082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G028082E2LogY ^ 2) 1 4 q11EdgeS004G028082E2LogH2 q11EdgeS004G028082E2LogH1 q11EdgeS004G028082E2LogH2_exact hBridge32
theorem q11EdgeS004G028082E2LogH0_exact : hsum (q11EdgeS004G028082E2LogY ^ 2) 0 6 = q11EdgeS004G028082E2LogH0 := by
  have hBridge1 : q11EdgeS004G028082E2LogY = N3.frac (-214970058337) (1984053197215) := rfl
  have hInt2 : (1984053197215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1984053197215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3936467089379063683756225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-214970058337 : Int) * (-214970058337 : Int) * (3936467089379063683756225 : Int) = (46212125981413183205569 : Int) * 1984053197215 * 1984053197215 := rfl
  have hBridge6 : (q11EdgeS004G028082E2LogY * q11EdgeS004G028082E2LogY) = N3.frac (46212125981413183205569) (3936467089379063683756225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082E2LogY ^ 2) = (q11EdgeS004G028082E2LogY * q11EdgeS004G028082E2LogY) := pow_two q11EdgeS004G028082E2LogY
  have hBridge8 : (q11EdgeS004G028082E2LogY ^ 2) = N3.frac (46212125981413183205569) (3936467089379063683756225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082E2LogH0 = N3.frac (657619273189949422073604275486033371898038100851085086503322258776644142001196123026634488767444143520558354041872129263090812) (655037795067667198651595461613728404539806262809981812740092825147170313275766798242380552553586335568440354326884673408203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G028082E2LogH1 = N3.frac (55861488028499503915029460095252682430633274389487533073781836990687174640153962083435567437987028423) (166402456871801899717008881796528076713918547840631487068080579289353553348483661499722997551833203125) := rfl
  have hInt19 : (3936467089379063683756225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (166402456871801899717008881796528076713918547840631487068080579289353553348483661499722997551833203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (655037795067667198651595461613728404539806262809981812740092825147170313275766798242380552553586335568440354326884673408203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (46212125981413183205569 : Int) * (55861488028499503915029460095252682430633274389487533073781836990687174640153962083435567437987028423 : Int) * (655037795067667198651595461613728404539806262809981812740092825147170313275766798242380552553586335568440354326884673408203125 : Int) = (2581478122282223422008813872304967358231838041103273763229433629473828725429324784253936213857807952117999714987455854887687 : Int) * 3936467089379063683756225 * 166402456871801899717008881796528076713918547840631487068080579289353553348483661499722997551833203125 := rfl
  have hBridge23 : ((q11EdgeS004G028082E2LogY ^ 2) * q11EdgeS004G028082E2LogH1) = N3.frac (2581478122282223422008813872304967358231838041103273763229433629473828725429324784253936213857807952117999714987455854887687) (655037795067667198651595461613728404539806262809981812740092825147170313275766798242380552553586335568440354326884673408203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (655037795067667198651595461613728404539806262809981812740092825147170313275766798242380552553586335568440354326884673408203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (655037795067667198651595461613728404539806262809981812740092825147170313275766798242380552553586335568440354326884673408203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 655037795067667198651595461613728404539806262809981812740092825147170313275766798242380552553586335568440354326884673408203125 + (2581478122282223422008813872304967358231838041103273763229433629473828725429324784253936213857807952117999714987455854887687 : Int) * 1) * (655037795067667198651595461613728404539806262809981812740092825147170313275766798242380552553586335568440354326884673408203125 : Int) = (657619273189949422073604275486033371898038100851085086503322258776644142001196123026634488767444143520558354041872129263090812 : Int) * 1 * 655037795067667198651595461613728404539806262809981812740092825147170313275766798242380552553586335568440354326884673408203125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G028082E2LogY ^ 2) * q11EdgeS004G028082E2LogH1)) = N3.frac (657619273189949422073604275486033371898038100851085086503322258776644142001196123026634488767444143520558354041872129263090812) (655037795067667198651595461613728404539806262809981812740092825147170313275766798242380552553586335568440354326884673408203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (655037795067667198651595461613728404539806262809981812740092825147170313275766798242380552553586335568440354326884673408203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (655037795067667198651595461613728404539806262809981812740092825147170313275766798242380552553586335568440354326884673408203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (657619273189949422073604275486033371898038100851085086503322258776644142001196123026634488767444143520558354041872129263090812 : Int) * 655037795067667198651595461613728404539806262809981812740092825147170313275766798242380552553586335568440354326884673408203125 = (657619273189949422073604275486033371898038100851085086503322258776644142001196123026634488767444143520558354041872129263090812 : Int) * 655037795067667198651595461613728404539806262809981812740092825147170313275766798242380552553586335568440354326884673408203125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G028082E2LogY ^ 2) * q11EdgeS004G028082E2LogH1)) = q11EdgeS004G028082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G028082E2LogY ^ 2) 0 5 q11EdgeS004G028082E2LogH1 q11EdgeS004G028082E2LogH0 q11EdgeS004G028082E2LogH1_exact hBridge32
theorem q11EdgeS004G028082E2LogP0_exact : (q11EdgeS004G028082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G028082E2LogP0 := by
  have hBridge1 : q11EdgeS004G028082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G028082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G028082E2LogP1_exact : (q11EdgeS004G028082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G028082E2LogP1 := by
  have hBridge1 : q11EdgeS004G028082E2LogP1 = N3.frac (46212125981413183205569) (3936467089379063683756225) := rfl
  have hBridge2 : q11EdgeS004G028082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G028082E2LogY = N3.frac (-214970058337) (1984053197215) := rfl
  have hInt4 : (1984053197215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1984053197215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3936467089379063683756225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-214970058337 : Int) * (-214970058337 : Int) * (3936467089379063683756225 : Int) = (46212125981413183205569 : Int) * 1984053197215 * 1984053197215 := rfl
  have hBridge8 : (q11EdgeS004G028082E2LogY * q11EdgeS004G028082E2LogY) = N3.frac (46212125981413183205569) (3936467089379063683756225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082E2LogY ^ 2) = (q11EdgeS004G028082E2LogY * q11EdgeS004G028082E2LogY) := pow_two q11EdgeS004G028082E2LogY
  have hBridge10 : (q11EdgeS004G028082E2LogY ^ 2) = N3.frac (46212125981413183205569) (3936467089379063683756225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3936467089379063683756225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3936467089379063683756225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (46212125981413183205569 : Int) * (3936467089379063683756225 : Int) = (46212125981413183205569 : Int) * 1 * 3936467089379063683756225 := rfl
  have hBridge15 : (q11EdgeS004G028082E2LogP0 * (q11EdgeS004G028082E2LogY ^ 2)) = N3.frac (46212125981413183205569) (3936467089379063683756225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3936467089379063683756225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3936467089379063683756225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (46212125981413183205569 : Int) * 3936467089379063683756225 = (46212125981413183205569 : Int) * 3936467089379063683756225 := rfl
  have hBridge19 : (q11EdgeS004G028082E2LogP0 * (q11EdgeS004G028082E2LogY ^ 2)) = q11EdgeS004G028082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082E2LogY ^ 2) 0 q11EdgeS004G028082E2LogP0 q11EdgeS004G028082E2LogP1 q11EdgeS004G028082E2LogP0_exact hBridge19
theorem q11EdgeS004G028082E2LogP2_exact : (q11EdgeS004G028082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G028082E2LogP2 := by
  have hBridge1 : q11EdgeS004G028082E2LogP2 = N3.frac (2135560587722003361059146817937742274512613761) (15495773145764477352626656499100889356925226250625) := rfl
  have hBridge2 : q11EdgeS004G028082E2LogP1 = N3.frac (46212125981413183205569) (3936467089379063683756225) := rfl
  have hBridge3 : q11EdgeS004G028082E2LogY = N3.frac (-214970058337) (1984053197215) := rfl
  have hInt4 : (1984053197215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1984053197215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3936467089379063683756225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-214970058337 : Int) * (-214970058337 : Int) * (3936467089379063683756225 : Int) = (46212125981413183205569 : Int) * 1984053197215 * 1984053197215 := rfl
  have hBridge8 : (q11EdgeS004G028082E2LogY * q11EdgeS004G028082E2LogY) = N3.frac (46212125981413183205569) (3936467089379063683756225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082E2LogY ^ 2) = (q11EdgeS004G028082E2LogY * q11EdgeS004G028082E2LogY) := pow_two q11EdgeS004G028082E2LogY
  have hBridge10 : (q11EdgeS004G028082E2LogY ^ 2) = N3.frac (46212125981413183205569) (3936467089379063683756225) := hBridge9.trans hBridge8
  have hInt11 : (3936467089379063683756225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3936467089379063683756225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15495773145764477352626656499100889356925226250625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (46212125981413183205569 : Int) * (46212125981413183205569 : Int) * (15495773145764477352626656499100889356925226250625 : Int) = (2135560587722003361059146817937742274512613761 : Int) * 3936467089379063683756225 * 3936467089379063683756225 := rfl
  have hBridge15 : (q11EdgeS004G028082E2LogP1 * (q11EdgeS004G028082E2LogY ^ 2)) = N3.frac (2135560587722003361059146817937742274512613761) (15495773145764477352626656499100889356925226250625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15495773145764477352626656499100889356925226250625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15495773145764477352626656499100889356925226250625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2135560587722003361059146817937742274512613761 : Int) * 15495773145764477352626656499100889356925226250625 = (2135560587722003361059146817937742274512613761 : Int) * 15495773145764477352626656499100889356925226250625 := rfl
  have hBridge19 : (q11EdgeS004G028082E2LogP1 * (q11EdgeS004G028082E2LogY ^ 2)) = q11EdgeS004G028082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082E2LogY ^ 2) 1 q11EdgeS004G028082E2LogP1 q11EdgeS004G028082E2LogP2 q11EdgeS004G028082E2LogP1_exact hBridge19
theorem q11EdgeS004G028082E2LogP3_exact : (q11EdgeS004G028082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G028082E2LogP3 := by
  have hBridge1 : q11EdgeS004G028082E2LogP3 = N3.frac (98688794920749998896292517315071226993730114879779911461894761235009) (60998601012785749695184950695831101066681689988708326052735972773253890625) := rfl
  have hBridge2 : q11EdgeS004G028082E2LogP2 = N3.frac (2135560587722003361059146817937742274512613761) (15495773145764477352626656499100889356925226250625) := rfl
  have hBridge3 : q11EdgeS004G028082E2LogY = N3.frac (-214970058337) (1984053197215) := rfl
  have hInt4 : (1984053197215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1984053197215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3936467089379063683756225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-214970058337 : Int) * (-214970058337 : Int) * (3936467089379063683756225 : Int) = (46212125981413183205569 : Int) * 1984053197215 * 1984053197215 := rfl
  have hBridge8 : (q11EdgeS004G028082E2LogY * q11EdgeS004G028082E2LogY) = N3.frac (46212125981413183205569) (3936467089379063683756225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082E2LogY ^ 2) = (q11EdgeS004G028082E2LogY * q11EdgeS004G028082E2LogY) := pow_two q11EdgeS004G028082E2LogY
  have hBridge10 : (q11EdgeS004G028082E2LogY ^ 2) = N3.frac (46212125981413183205569) (3936467089379063683756225) := hBridge9.trans hBridge8
  have hInt11 : (15495773145764477352626656499100889356925226250625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3936467089379063683756225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (60998601012785749695184950695831101066681689988708326052735972773253890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2135560587722003361059146817937742274512613761 : Int) * (46212125981413183205569 : Int) * (60998601012785749695184950695831101066681689988708326052735972773253890625 : Int) = (98688794920749998896292517315071226993730114879779911461894761235009 : Int) * 15495773145764477352626656499100889356925226250625 * 3936467089379063683756225 := rfl
  have hBridge15 : (q11EdgeS004G028082E2LogP2 * (q11EdgeS004G028082E2LogY ^ 2)) = N3.frac (98688794920749998896292517315071226993730114879779911461894761235009) (60998601012785749695184950695831101066681689988708326052735972773253890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (60998601012785749695184950695831101066681689988708326052735972773253890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (60998601012785749695184950695831101066681689988708326052735972773253890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (98688794920749998896292517315071226993730114879779911461894761235009 : Int) * 60998601012785749695184950695831101066681689988708326052735972773253890625 = (98688794920749998896292517315071226993730114879779911461894761235009 : Int) * 60998601012785749695184950695831101066681689988708326052735972773253890625 := rfl
  have hBridge19 : (q11EdgeS004G028082E2LogP2 * (q11EdgeS004G028082E2LogY ^ 2)) = q11EdgeS004G028082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082E2LogY ^ 2) 2 q11EdgeS004G028082E2LogP2 q11EdgeS004G028082E2LogP3 q11EdgeS004G028082E2LogP2_exact hBridge19
theorem q11EdgeS004G028082E2LogP4_exact : (q11EdgeS004G028082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G028082E2LogP4 := by
  have hBridge1 : q11EdgeS004G028082E2LogP4 = N3.frac (4560619023831548412640177893849318766116253532662819389960584676035187738110437895966565121) (240118985384995526287170103602493617191801656335687571526811802726339903821765745309845595312890625) := rfl
  have hBridge2 : q11EdgeS004G028082E2LogP3 = N3.frac (98688794920749998896292517315071226993730114879779911461894761235009) (60998601012785749695184950695831101066681689988708326052735972773253890625) := rfl
  have hBridge3 : q11EdgeS004G028082E2LogY = N3.frac (-214970058337) (1984053197215) := rfl
  have hInt4 : (1984053197215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1984053197215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3936467089379063683756225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-214970058337 : Int) * (-214970058337 : Int) * (3936467089379063683756225 : Int) = (46212125981413183205569 : Int) * 1984053197215 * 1984053197215 := rfl
  have hBridge8 : (q11EdgeS004G028082E2LogY * q11EdgeS004G028082E2LogY) = N3.frac (46212125981413183205569) (3936467089379063683756225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082E2LogY ^ 2) = (q11EdgeS004G028082E2LogY * q11EdgeS004G028082E2LogY) := pow_two q11EdgeS004G028082E2LogY
  have hBridge10 : (q11EdgeS004G028082E2LogY ^ 2) = N3.frac (46212125981413183205569) (3936467089379063683756225) := hBridge9.trans hBridge8
  have hInt11 : (60998601012785749695184950695831101066681689988708326052735972773253890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3936467089379063683756225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (240118985384995526287170103602493617191801656335687571526811802726339903821765745309845595312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (98688794920749998896292517315071226993730114879779911461894761235009 : Int) * (46212125981413183205569 : Int) * (240118985384995526287170103602493617191801656335687571526811802726339903821765745309845595312890625 : Int) = (4560619023831548412640177893849318766116253532662819389960584676035187738110437895966565121 : Int) * 60998601012785749695184950695831101066681689988708326052735972773253890625 * 3936467089379063683756225 := rfl
  have hBridge15 : (q11EdgeS004G028082E2LogP3 * (q11EdgeS004G028082E2LogY ^ 2)) = N3.frac (4560619023831548412640177893849318766116253532662819389960584676035187738110437895966565121) (240118985384995526287170103602493617191801656335687571526811802726339903821765745309845595312890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (240118985384995526287170103602493617191801656335687571526811802726339903821765745309845595312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (240118985384995526287170103602493617191801656335687571526811802726339903821765745309845595312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4560619023831548412640177893849318766116253532662819389960584676035187738110437895966565121 : Int) * 240118985384995526287170103602493617191801656335687571526811802726339903821765745309845595312890625 = (4560619023831548412640177893849318766116253532662819389960584676035187738110437895966565121 : Int) * 240118985384995526287170103602493617191801656335687571526811802726339903821765745309845595312890625 := rfl
  have hBridge19 : (q11EdgeS004G028082E2LogP3 * (q11EdgeS004G028082E2LogY ^ 2)) = q11EdgeS004G028082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082E2LogY ^ 2) 3 q11EdgeS004G028082E2LogP3 q11EdgeS004G028082E2LogP4 q11EdgeS004G028082E2LogP3_exact hBridge19
theorem q11EdgeS004G028082E2LogP5_exact : (q11EdgeS004G028082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G028082E2LogP5 := by
  have hBridge1 : q11EdgeS004G028082E2LogP5 = N3.frac (210755900882533127754874156430623446111534854879601329458646449833321370775551669182556672332286269813340968358849) (945220483503127270781523032631642719393659830894634650418604365291732053788985278849033986368811451036710468004162587890625) := rfl
  have hBridge2 : q11EdgeS004G028082E2LogP4 = N3.frac (4560619023831548412640177893849318766116253532662819389960584676035187738110437895966565121) (240118985384995526287170103602493617191801656335687571526811802726339903821765745309845595312890625) := rfl
  have hBridge3 : q11EdgeS004G028082E2LogY = N3.frac (-214970058337) (1984053197215) := rfl
  have hInt4 : (1984053197215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1984053197215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3936467089379063683756225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-214970058337 : Int) * (-214970058337 : Int) * (3936467089379063683756225 : Int) = (46212125981413183205569 : Int) * 1984053197215 * 1984053197215 := rfl
  have hBridge8 : (q11EdgeS004G028082E2LogY * q11EdgeS004G028082E2LogY) = N3.frac (46212125981413183205569) (3936467089379063683756225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082E2LogY ^ 2) = (q11EdgeS004G028082E2LogY * q11EdgeS004G028082E2LogY) := pow_two q11EdgeS004G028082E2LogY
  have hBridge10 : (q11EdgeS004G028082E2LogY ^ 2) = N3.frac (46212125981413183205569) (3936467089379063683756225) := hBridge9.trans hBridge8
  have hInt11 : (240118985384995526287170103602493617191801656335687571526811802726339903821765745309845595312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3936467089379063683756225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (945220483503127270781523032631642719393659830894634650418604365291732053788985278849033986368811451036710468004162587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4560619023831548412640177893849318766116253532662819389960584676035187738110437895966565121 : Int) * (46212125981413183205569 : Int) * (945220483503127270781523032631642719393659830894634650418604365291732053788985278849033986368811451036710468004162587890625 : Int) = (210755900882533127754874156430623446111534854879601329458646449833321370775551669182556672332286269813340968358849 : Int) * 240118985384995526287170103602493617191801656335687571526811802726339903821765745309845595312890625 * 3936467089379063683756225 := rfl
  have hBridge15 : (q11EdgeS004G028082E2LogP4 * (q11EdgeS004G028082E2LogY ^ 2)) = N3.frac (210755900882533127754874156430623446111534854879601329458646449833321370775551669182556672332286269813340968358849) (945220483503127270781523032631642719393659830894634650418604365291732053788985278849033986368811451036710468004162587890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (945220483503127270781523032631642719393659830894634650418604365291732053788985278849033986368811451036710468004162587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (945220483503127270781523032631642719393659830894634650418604365291732053788985278849033986368811451036710468004162587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (210755900882533127754874156430623446111534854879601329458646449833321370775551669182556672332286269813340968358849 : Int) * 945220483503127270781523032631642719393659830894634650418604365291732053788985278849033986368811451036710468004162587890625 = (210755900882533127754874156430623446111534854879601329458646449833321370775551669182556672332286269813340968358849 : Int) * 945220483503127270781523032631642719393659830894634650418604365291732053788985278849033986368811451036710468004162587890625 := rfl
  have hBridge19 : (q11EdgeS004G028082E2LogP4 * (q11EdgeS004G028082E2LogY ^ 2)) = q11EdgeS004G028082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082E2LogY ^ 2) 4 q11EdgeS004G028082E2LogP4 q11EdgeS004G028082E2LogP5 q11EdgeS004G028082E2LogP4_exact hBridge19
theorem q11EdgeS004G028082E2LogP6_exact : (q11EdgeS004G028082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G028082E2LogP6 := by
  have hBridge1 : q11EdgeS004G028082E2LogP6 = N3.frac (9739478242909850780933439677619666686096813041590222723643883168290321249505378680766339863778987590103933796803706664743972830927230081) (3720829325517026688448392252667269454345040886483394965873403958428025864486888708795857023793173109415089879424477620003063147703704366699462890625) := rfl
  have hBridge2 : q11EdgeS004G028082E2LogP5 = N3.frac (210755900882533127754874156430623446111534854879601329458646449833321370775551669182556672332286269813340968358849) (945220483503127270781523032631642719393659830894634650418604365291732053788985278849033986368811451036710468004162587890625) := rfl
  have hBridge3 : q11EdgeS004G028082E2LogY = N3.frac (-214970058337) (1984053197215) := rfl
  have hInt4 : (1984053197215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1984053197215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3936467089379063683756225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-214970058337 : Int) * (-214970058337 : Int) * (3936467089379063683756225 : Int) = (46212125981413183205569 : Int) * 1984053197215 * 1984053197215 := rfl
  have hBridge8 : (q11EdgeS004G028082E2LogY * q11EdgeS004G028082E2LogY) = N3.frac (46212125981413183205569) (3936467089379063683756225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082E2LogY ^ 2) = (q11EdgeS004G028082E2LogY * q11EdgeS004G028082E2LogY) := pow_two q11EdgeS004G028082E2LogY
  have hBridge10 : (q11EdgeS004G028082E2LogY ^ 2) = N3.frac (46212125981413183205569) (3936467089379063683756225) := hBridge9.trans hBridge8
  have hInt11 : (945220483503127270781523032631642719393659830894634650418604365291732053788985278849033986368811451036710468004162587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3936467089379063683756225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3720829325517026688448392252667269454345040886483394965873403958428025864486888708795857023793173109415089879424477620003063147703704366699462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (210755900882533127754874156430623446111534854879601329458646449833321370775551669182556672332286269813340968358849 : Int) * (46212125981413183205569 : Int) * (3720829325517026688448392252667269454345040886483394965873403958428025864486888708795857023793173109415089879424477620003063147703704366699462890625 : Int) = (9739478242909850780933439677619666686096813041590222723643883168290321249505378680766339863778987590103933796803706664743972830927230081 : Int) * 945220483503127270781523032631642719393659830894634650418604365291732053788985278849033986368811451036710468004162587890625 * 3936467089379063683756225 := rfl
  have hBridge15 : (q11EdgeS004G028082E2LogP5 * (q11EdgeS004G028082E2LogY ^ 2)) = N3.frac (9739478242909850780933439677619666686096813041590222723643883168290321249505378680766339863778987590103933796803706664743972830927230081) (3720829325517026688448392252667269454345040886483394965873403958428025864486888708795857023793173109415089879424477620003063147703704366699462890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3720829325517026688448392252667269454345040886483394965873403958428025864486888708795857023793173109415089879424477620003063147703704366699462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3720829325517026688448392252667269454345040886483394965873403958428025864486888708795857023793173109415089879424477620003063147703704366699462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9739478242909850780933439677619666686096813041590222723643883168290321249505378680766339863778987590103933796803706664743972830927230081 : Int) * 3720829325517026688448392252667269454345040886483394965873403958428025864486888708795857023793173109415089879424477620003063147703704366699462890625 = (9739478242909850780933439677619666686096813041590222723643883168290321249505378680766339863778987590103933796803706664743972830927230081 : Int) * 3720829325517026688448392252667269454345040886483394965873403958428025864486888708795857023793173109415089879424477620003063147703704366699462890625 := rfl
  have hBridge19 : (q11EdgeS004G028082E2LogP5 * (q11EdgeS004G028082E2LogY ^ 2)) = q11EdgeS004G028082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082E2LogY ^ 2) 5 q11EdgeS004G028082E2LogP5 q11EdgeS004G028082E2LogP6 q11EdgeS004G028082E2LogP5_exact hBridge19
def q11EdgeS004G028082E2LogPositive : QI := ⟨((-239200816523 : Rat) / 1099511627776), ((-239200816519 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G028082E2LogPositive_exact : logPos q11EdgeS004G028082E2LogArgument q11EdgeS004G028082E2LogK = q11EdgeS004G028082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G028082E2LogArgument q11EdgeS004G028082E2LogK q11EdgeS004G028082E2LogDown q11EdgeS004G028082E2LogUp q11EdgeS004G028082E2LogY q11EdgeS004G028082E2LogH0 q11EdgeS004G028082E2LogP6 q11EdgeS004G028082E2LogPositive
    q11EdgeS004G028082E2LogDown_exact q11EdgeS004G028082E2LogUp_exact q11EdgeS004G028082E2LogY_exact q11EdgeS004G028082E2LogH0_exact q11EdgeS004G028082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G028082E2LogDown = N3.frac (884541569439) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G028082E2LogUp = N3.frac (27641924045) (34359738368) := rfl
  have hBridge6 : q11EdgeS004G028082E2LogY = N3.frac (-214970058337) (1984053197215) := rfl
  have hBridge7 : q11EdgeS004G028082E2LogH0 = N3.frac (657619273189949422073604275486033371898038100851085086503322258776644142001196123026634488767444143520558354041872129263090812) (655037795067667198651595461613728404539806262809981812740092825147170313275766798242380552553586335568440354326884673408203125) := rfl
  have hBridge8 : q11EdgeS004G028082E2LogP6 = N3.frac (9739478242909850780933439677619666686096813041590222723643883168290321249505378680766339863778987590103933796803706664743972830927230081) (3720829325517026688448392252667269454345040886483394965873403958428025864486888708795857023793173109415089879424477620003063147703704366699462890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (884541569439 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 884541569438 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G028082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1984053197215 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1984053197214 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-214970058337 : Int) * 1 < (0 : Int) * 1984053197215 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 214970058336 rfl
  have hBridge16 : q11EdgeS004G028082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G028082E2LogY) = N3.frac (214970058337) (1984053197215) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-214970058337) (1984053197215))
  have hInt18 : (1984053197215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (655037795067667198651595461613728404539806262809981812740092825147170313275766798242380552553586335568440354326884673408203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1299629831600669062756280512475501644363863536464824965582982589549125212964918276033538977806681301699099959453282995506126500964404296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-214970058337 : Int) * (657619273189949422073604275486033371898038100851085086503322258776644142001196123026634488767444143520558354041872129263090812 : Int) * (1299629831600669062756280512475501644363863536464824965582982589549125212964918276033538977806681301699099959453282995506126500964404296875 : Int) = (-141368453521178967345242146609085212985650066955806450395369877313525801459086442490813845055113638759003429927193951368381036676568699644 : Int) * 1984053197215 * 655037795067667198651595461613728404539806262809981812740092825147170313275766798242380552553586335568440354326884673408203125 := rfl
  have hBridge22 : (q11EdgeS004G028082E2LogY * q11EdgeS004G028082E2LogH0) = N3.frac (-141368453521178967345242146609085212985650066955806450395369877313525801459086442490813845055113638759003429927193951368381036676568699644) (1299629831600669062756280512475501644363863536464824965582982589549125212964918276033538977806681301699099959453282995506126500964404296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1299629831600669062756280512475501644363863536464824965582982589549125212964918276033538977806681301699099959453282995506126500964404296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1299629831600669062756280512475501644363863536464824965582982589549125212964918276033538977806681301699099959453282995506126500964404296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-141368453521178967345242146609085212985650066955806450395369877313525801459086442490813845055113638759003429927193951368381036676568699644 : Int) * (1299629831600669062756280512475501644363863536464824965582982589549125212964918276033538977806681301699099959453282995506126500964404296875 : Int) = (-282736907042357934690484293218170425971300133911612900790739754627051602918172884981627690110227277518006859854387902736762073353137399288 : Int) * 1 * 1299629831600669062756280512475501644363863536464824965582982589549125212964918276033538977806681301699099959453282995506126500964404296875 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G028082E2LogY * q11EdgeS004G028082E2LogH0)) = N3.frac (-282736907042357934690484293218170425971300133911612900790739754627051602918172884981627690110227277518006859854387902736762073353137399288) (1299629831600669062756280512475501644363863536464824965582982589549125212964918276033538977806681301699099959453282995506126500964404296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1984053197215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3720829325517026688448392252667269454345040886483394965873403958428025864486888708795857023793173109415089879424477620003063147703704366699462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7382323319583388784136516356430932072477186844607277660048762938654361661895925868134303220802859434624972093838723666098291276295076434249226125167777099609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (214970058337 : Int) * (9739478242909850780933439677619666686096813041590222723643883168290321249505378680766339863778987590103933796803706664743972830927230081 : Int) * (7382323319583388784136516356430932072477186844607277660048762938654361661895925868134303220802859434624972093838723666098291276295076434249226125167777099609375 : Int) = (2093696206050272879009226534811970220808727366380432586150548593900582747558641987399616180382537595519441692192078725857847540633569688314391235297 : Int) * 1984053197215 * 3720829325517026688448392252667269454345040886483394965873403958428025864486888708795857023793173109415089879424477620003063147703704366699462890625 := rfl
  have hBridge32 : ((-q11EdgeS004G028082E2LogY) * q11EdgeS004G028082E2LogP6) = N3.frac (2093696206050272879009226534811970220808727366380432586150548593900582747558641987399616180382537595519441692192078725857847540633569688314391235297) (7382323319583388784136516356430932072477186844607277660048762938654361661895925868134303220802859434624972093838723666098291276295076434249226125167777099609375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1984053197215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1984053197215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3936467089379063683756225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-214970058337 : Int) * (-214970058337 : Int) * (3936467089379063683756225 : Int) = (46212125981413183205569 : Int) * 1984053197215 * 1984053197215 := rfl
  have hBridge37 : (q11EdgeS004G028082E2LogY * q11EdgeS004G028082E2LogY) = N3.frac (46212125981413183205569) (3936467089379063683756225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G028082E2LogY ^ 2) = (q11EdgeS004G028082E2LogY * q11EdgeS004G028082E2LogY) := pow_two q11EdgeS004G028082E2LogY
  have hBridge39 : (q11EdgeS004G028082E2LogY ^ 2) = N3.frac (46212125981413183205569) (3936467089379063683756225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3936467089379063683756225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3936467089379063683756225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3936467089379063683756225 - (46212125981413183205569 : Int) * 1) * (3936467089379063683756225 : Int) = (3890254963397650500550656 : Int) * 1 * 3936467089379063683756225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G028082E2LogY ^ 2)) = N3.frac (3890254963397650500550656) (3936467089379063683756225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (7382323319583388784136516356430932072477186844607277660048762938654361661895925868134303220802859434624972093838723666098291276295076434249226125167777099609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3936467089379063683756225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (7295658590135866534739898327225783600647103851510590401113038566880529244615833397630228414228966259734580248514641828580393382914594602599800268390400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3890254963397650500550656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (2093696206050272879009226534811970220808727366380432586150548593900582747558641987399616180382537595519441692192078725857847540633569688314391235297 : Int) * 3936467089379063683756225 * (7295658590135866534739898327225783600647103851510590401113038566880529244615833397630228414228966259734580248514641828580393382914594602599800268390400000000000 : Int) = (2093696206050272879009226534811970220808727366380432586150548593900582747558641987399616180382537595519441692192078725857847540633569688314391235297 : Int) * 7382323319583388784136516356430932072477186844607277660048762938654361661895925868134303220802859434624972093838723666098291276295076434249226125167777099609375 * (3890254963397650500550656 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G028082E2LogY) * q11EdgeS004G028082E2LogP6) / ((1 : Rat) - (q11EdgeS004G028082E2LogY ^ 2))) = N3.frac (2093696206050272879009226534811970220808727366380432586150548593900582747558641987399616180382537595519441692192078725857847540633569688314391235297) (7295658590135866534739898327225783600647103851510590401113038566880529244615833397630228414228966259734580248514641828580393382914594602599800268390400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (7295658590135866534739898327225783600647103851510590401113038566880529244615833397630228414228966259734580248514641828580393382914594602599800268390400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (3647829295067933267369949163612891800323551925755295200556519283440264622307916698815114207114483129867290124257320914290196691457297301299900134195200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (2093696206050272879009226534811970220808727366380432586150548593900582747558641987399616180382537595519441692192078725857847540633569688314391235297 : Int) * (3647829295067933267369949163612891800323551925755295200556519283440264622307916698815114207114483129867290124257320914290196691457297301299900134195200000000000 : Int) = (2093696206050272879009226534811970220808727366380432586150548593900582747558641987399616180382537595519441692192078725857847540633569688314391235297 : Int) * 1 * 7295658590135866534739898327225783600647103851510590401113038566880529244615833397630228414228966259734580248514641828580393382914594602599800268390400000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G028082E2LogY) * q11EdgeS004G028082E2LogP6) / ((1 : Rat) - (q11EdgeS004G028082E2LogY ^ 2)))) = N3.frac (2093696206050272879009226534811970220808727366380432586150548593900582747558641987399616180382537595519441692192078725857847540633569688314391235297) (3647829295067933267369949163612891800323551925755295200556519283440264622307916698815114207114483129867290124257320914290196691457297301299900134195200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge61 : (q11EdgeS004G028082E2LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS004G028082E2LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge62 : (q11EdgeS004G028082E2LogK : Rat) = N3.frac (0) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G028082E2LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((27641924045 : Int) * 1099511627776 - (884541569439 : Int) * 34359738368) * (1099511627776 : Int) = (1 : Int) * 34359738368 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G028082E2LogUp - q11EdgeS004G028082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (884541569439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (884541569439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (884541569439 : Int) = (1 : Int) * 1099511627776 * (884541569439 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G028082E2LogUp - q11EdgeS004G028082E2LogDown) / q11EdgeS004G028082E2LogDown) = N3.frac (1) (884541569439) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1299629831600669062756280512475501644363863536464824965582982589549125212964918276033538977806681301699099959453282995506126500964404296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3647829295067933267369949163612891800323551925755295200556519283440264622307916698815114207114483129867290124257320914290196691457297301299900134195200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (15320883039285319722953786487174145561358918088172239842337380990449111413693250135023479669880829145442618521880747840018826104120648665459580563619840000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-282736907042357934690484293218170425971300133911612900790739754627051602918172884981627690110227277518006859854387902736762073353137399288 : Int) * 3647829295067933267369949163612891800323551925755295200556519283440264622307916698815114207114483129867290124257320914290196691457297301299900134195200000000000 - (2093696206050272879009226534811970220808727366380432586150548593900582747558641987399616180382537595519441692192078725857847540633569688314391235297 : Int) * 1299629831600669062756280512475501644363863536464824965582982589549125212964918276033538977806681301699099959453282995506126500964404296875) * (15320883039285319722953786487174145561358918088172239842337380990449111413693250135023479669880829145442618521880747840018826104120648665459580563619840000000000 : Int) = (-3333086836242833158191545445359989711264240091446372499240840323602471348350980394333479385818090004203135802630240729356700065646831599126360647248247933316529 : Int) * 1299629831600669062756280512475501644363863536464824965582982589549125212964918276033538977806681301699099959453282995506126500964404296875 * 3647829295067933267369949163612891800323551925755295200556519283440264622307916698815114207114483129867290124257320914290196691457297301299900134195200000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G028082E2LogY * q11EdgeS004G028082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS004G028082E2LogY) * q11EdgeS004G028082E2LogP6) / ((1 : Rat) - (q11EdgeS004G028082E2LogY ^ 2))))) = N3.frac (-3333086836242833158191545445359989711264240091446372499240840323602471348350980394333479385818090004203135802630240729356700065646831599126360647248247933316529) (15320883039285319722953786487174145561358918088172239842337380990449111413693250135023479669880829145442618521880747840018826104120648665459580563619840000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G028082E2LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (15320883039285319722953786487174145561358918088172239842337380990449111413693250135023479669880829145442618521880747840018826104120648665459580563619840000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (15320883039285319722953786487174145561358918088172239842337380990449111413693250135023479669880829145442618521880747840018826104120648665459580563619840000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-3333086836242833158191545445359989711264240091446372499240840323602471348350980394333479385818090004203135802630240729356700065646831599126360647248247933316529 : Int) * 1 + (0 : Int) * 15320883039285319722953786487174145561358918088172239842337380990449111413693250135023479669880829145442618521880747840018826104120648665459580563619840000000000) * (15320883039285319722953786487174145561358918088172239842337380990449111413693250135023479669880829145442618521880747840018826104120648665459580563619840000000000 : Int) = (-3333086836242833158191545445359989711264240091446372499240840323602471348350980394333479385818090004203135802630240729356700065646831599126360647248247933316529 : Int) * 15320883039285319722953786487174145561358918088172239842337380990449111413693250135023479669880829145442618521880747840018826104120648665459580563619840000000000 * 1 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G028082E2LogY * q11EdgeS004G028082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS004G028082E2LogY) * q11EdgeS004G028082E2LogP6) / ((1 : Rat) - (q11EdgeS004G028082E2LogY ^ 2))))) + ((q11EdgeS004G028082E2LogK : Rat) * L2.lo)) = N3.frac (-3333086836242833158191545445359989711264240091446372499240840323602471348350980394333479385818090004203135802630240729356700065646831599126360647248247933316529) (15320883039285319722953786487174145561358918088172239842337380990449111413693250135023479669880829145442618521880747840018826104120648665459580563619840000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1299629831600669062756280512475501644363863536464824965582982589549125212964918276033538977806681301699099959453282995506126500964404296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3647829295067933267369949163612891800323551925755295200556519283440264622307916698815114207114483129867290124257320914290196691457297301299900134195200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (76604415196426598614768932435870727806794590440861199211686904952245557068466250675117398349404145727213092609403739200094130520603243327297902818099200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-282736907042357934690484293218170425971300133911612900790739754627051602918172884981627690110227277518006859854387902736762073353137399288 : Int) * 3647829295067933267369949163612891800323551925755295200556519283440264622307916698815114207114483129867290124257320914290196691457297301299900134195200000000000 + (2093696206050272879009226534811970220808727366380432586150548593900582747558641987399616180382537595519441692192078725857847540633569688314391235297 : Int) * 1299629831600669062756280512475501644363863536464824965582982589549125212964918276033538977806681301699099959453282995506126500964404296875) * (76604415196426598614768932435870727806794590440861199211686904952245557068466250675117398349404145727213092609403739200094130520603243327297902818099200000000000 : Int) = (-16665434181126230550303615765881561041859097707957895946816223449394033700811077496269933965619666141439612434139387095711433021748128398925193309332035234700171 : Int) * 1299629831600669062756280512475501644363863536464824965582982589549125212964918276033538977806681301699099959453282995506126500964404296875 * 3647829295067933267369949163612891800323551925755295200556519283440264622307916698815114207114483129867290124257320914290196691457297301299900134195200000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G028082E2LogY * q11EdgeS004G028082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS004G028082E2LogY) * q11EdgeS004G028082E2LogP6) / ((1 : Rat) - (q11EdgeS004G028082E2LogY ^ 2))))) = N3.frac (-16665434181126230550303615765881561041859097707957895946816223449394033700811077496269933965619666141439612434139387095711433021748128398925193309332035234700171) (76604415196426598614768932435870727806794590440861199211686904952245557068466250675117398349404145727213092609403739200094130520603243327297902818099200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (76604415196426598614768932435870727806794590440861199211686904952245557068466250675117398349404145727213092609403739200094130520603243327297902818099200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (884541569439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (76604415196426598614768932435870727806794590440861199211686904952245557068466250675117398349404145727213092609403739200094130520603243327297902818099200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-16665434181126230550303615765881561041859097707957895946816223449394033700811077496269933965619666141439612434139387095711433021748128398925193309332035234700171 : Int) * 884541569439 + (1 : Int) * 76604415196426598614768932435870727806794590440861199211686904952245557068466250675117398349404145727213092609403739200094130520603243327297902818099200000000000) * (76604415196426598614768932435870727806794590440861199211686904952245557068466250675117398349404145727213092609403739200094130520603243327297902818099200000000000 : Int) = (-16665434181039627028385464226196600903468842781393248901179206986940999254517730444826061241203638982030026537395166492622183640813817947891499769799235234700171 : Int) * 76604415196426598614768932435870727806794590440861199211686904952245557068466250675117398349404145727213092609403739200094130520603243327297902818099200000000000 * 884541569439 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G028082E2LogY * q11EdgeS004G028082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS004G028082E2LogY) * q11EdgeS004G028082E2LogP6) / ((1 : Rat) - (q11EdgeS004G028082E2LogY ^ 2))))) + ((q11EdgeS004G028082E2LogUp - q11EdgeS004G028082E2LogDown) / q11EdgeS004G028082E2LogDown)) = N3.frac (-16665434181039627028385464226196600903468842781393248901179206986940999254517730444826061241203638982030026537395166492622183640813817947891499769799235234700171) (76604415196426598614768932435870727806794590440861199211686904952245557068466250675117398349404145727213092609403739200094130520603243327297902818099200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G028082E2LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (76604415196426598614768932435870727806794590440861199211686904952245557068466250675117398349404145727213092609403739200094130520603243327297902818099200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (76604415196426598614768932435870727806794590440861199211686904952245557068466250675117398349404145727213092609403739200094130520603243327297902818099200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-16665434181039627028385464226196600903468842781393248901179206986940999254517730444826061241203638982030026537395166492622183640813817947891499769799235234700171 : Int) * 1 + (0 : Int) * 76604415196426598614768932435870727806794590440861199211686904952245557068466250675117398349404145727213092609403739200094130520603243327297902818099200000000000) * (76604415196426598614768932435870727806794590440861199211686904952245557068466250675117398349404145727213092609403739200094130520603243327297902818099200000000000 : Int) = (-16665434181039627028385464226196600903468842781393248901179206986940999254517730444826061241203638982030026537395166492622183640813817947891499769799235234700171 : Int) * 76604415196426598614768932435870727806794590440861199211686904952245557068466250675117398349404145727213092609403739200094130520603243327297902818099200000000000 * 1 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G028082E2LogY * q11EdgeS004G028082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS004G028082E2LogY) * q11EdgeS004G028082E2LogP6) / ((1 : Rat) - (q11EdgeS004G028082E2LogY ^ 2))))) + ((q11EdgeS004G028082E2LogUp - q11EdgeS004G028082E2LogDown) / q11EdgeS004G028082E2LogDown)) + ((q11EdgeS004G028082E2LogK : Rat) * L2.hi)) = N3.frac (-16665434181039627028385464226196600903468842781393248901179206986940999254517730444826061241203638982030026537395166492622183640813817947891499769799235234700171) (76604415196426598614768932435870727806794590440861199211686904952245557068466250675117398349404145727213092609403739200094130520603243327297902818099200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (15320883039285319722953786487174145561358918088172239842337380990449111413693250135023479669880829145442618521880747840018826104120648665459580563619840000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-239200816523 : Int) * 15320883039285319722953786487174145561358918088172239842337380990449111413693250135023479669880829145442618521880747840018826104120648665459580563619840000000000 ≤ (-3333086836242833158191545445359989711264240091446372499240840323602471348350980394333479385818090004203135802630240729356700065646831599126360647248247933316529 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14314926320488832097818331437152538352793758098156649298514050073436288612230050737595951745466146563517978388653021286452305789964043104216256237731616963690496 rfl
  have hInt115 : (-3333086836242833158191545445359989711264240091446372499240840323602471348350980394333479385818090004203135802630240729356700065646831599126360647248247933316529 : Int) * 1099511627776 < ((-239200816523 : Int)+1) * 15320883039285319722953786487174145561358918088172239842337380990449111413693250135023479669880829145442618521880747840018826104120648665459580563619840000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1005956718796487625135455050021607208565159990015590543823330917012822801463199397427527924414682581924640133227726553566520314156605561243324325888223036309503 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G028082E2LogY * q11EdgeS004G028082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS004G028082E2LogY) * q11EdgeS004G028082E2LogP6) / ((1 : Rat) - (q11EdgeS004G028082E2LogY ^ 2))))) + ((q11EdgeS004G028082E2LogK : Rat) * L2.lo))) = N3.frac (-239200816523) 1099511627776 := root129_rdn_cert (-239200816523 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (76604415196426598614768932435870727806794590440861199211686904952245557068466250675117398349404145727213092609403739200094130520603243327297902818099200000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-239200816519 : Int)-1) * 76604415196426598614768932435870727806794590440861199211686904952245557068466250675117398349404145727213092609403739200094130520603243327297902818099200000000000 < (-16665434181039627028385464226196600903468842781393248901179206986940999254517730444826061241203638982030026537395166492622183640813817947891499769799235234700171 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33668784959002041266149707780675265904267198909214751072438393112592382307187779533095854795958845163915401746097851908949405610393100447051256733665584484450303 rfl
  have hInt119 : (-16665434181039627028385464226196600903468842781393248901179206986940999254517730444826061241203638982030026537395166492622183640813817947891499769799235234700171 : Int) * 1099511627776 ≤ (-239200816519 : Int) * 76604415196426598614768932435870727806794590440861199211686904952245557068466250675117398349404145727213092609403739200094130520603243327297902818099200000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42935630237424557348619224655195461902527391531646448139248511839653174761278471142021543553445300563297690863305887291144724910210142880246646084433615515549696 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G028082E2LogY * q11EdgeS004G028082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS004G028082E2LogY) * q11EdgeS004G028082E2LogP6) / ((1 : Rat) - (q11EdgeS004G028082E2LogY ^ 2))))) + ((q11EdgeS004G028082E2LogUp - q11EdgeS004G028082E2LogDown) / q11EdgeS004G028082E2LogDown)) + ((q11EdgeS004G028082E2LogK : Rat) * L2.hi))) = N3.frac (-239200816519) 1099511627776 := root129_rup_cert (-239200816519 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G028082E2LogPositive.lo = N3.frac (-239200816523) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G028082E2LogPositive.hi = N3.frac (-239200816519) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-239200816523 : Int) * 1099511627776 = (-239200816523 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G028082E2LogY * q11EdgeS004G028082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS004G028082E2LogY) * q11EdgeS004G028082E2LogP6) / ((1 : Rat) - (q11EdgeS004G028082E2LogY ^ 2))))) + ((q11EdgeS004G028082E2LogK : Rat) * L2.lo))) = q11EdgeS004G028082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-239200816519 : Int) * 1099511627776 = (-239200816519 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G028082E2LogY * q11EdgeS004G028082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS004G028082E2LogY) * q11EdgeS004G028082E2LogP6) / ((1 : Rat) - (q11EdgeS004G028082E2LogY ^ 2))))) + ((q11EdgeS004G028082E2LogUp - q11EdgeS004G028082E2LogDown) / q11EdgeS004G028082E2LogDown)) + ((q11EdgeS004G028082E2LogK : Rat) * L2.hi))) = q11EdgeS004G028082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G028082E2LogValue : QI := ⟨((-239200816523 : Rat) / 1099511627776), ((-239200816519 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G028082E2LogValue_exact : logI q11EdgeS004G028082E2LogArgument = q11EdgeS004G028082E2LogValue := by
  refine q11LogI082_exact q11EdgeS004G028082E2LogArgument q11EdgeS004G028082E2LogK q11EdgeS004G028082E2LogPositive q11EdgeS004G028082E2LogValue q11EdgeS004G028082E2LogK_exact q11EdgeS004G028082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G028082E2LogArgument = N3.frac (30471006480790201530296761459092986763721841) (37876372454591236829372080539739446025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (37876372454591236829372080539739446025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37876372454591236829372080539739446024999999 rfl
  have hInt7 : (0 : Int) * 37876372454591236829372080539739446025000000 < (30471006480790201530296761459092986763721841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30471006480790201530296761459092986763721840 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G028082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G028082E2LogPositive.lo = N3.frac (-239200816523) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G028082E2LogPositive.hi = N3.frac (-239200816519) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G028082E2LogValue.lo = N3.frac (-239200816523) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G028082E2LogValue.hi = N3.frac (-239200816519) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-239200816523 : Int) * 1099511627776 = (-239200816523 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G028082E2LogPositive.lo = q11EdgeS004G028082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-239200816519 : Int) * 1099511627776 = (-239200816519 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G028082E2LogPositive.hi = q11EdgeS004G028082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G028082E2AtanMagnitude : Rat := ((450144254738321218279 : Rat) / 5501670349150000000000)
def q11EdgeS004G028082E2AtanReduced : Rat := ((450144254738321218279 : Rat) / 5501670349150000000000)
def q11EdgeS004G028082E2AtanRatio : Rat := ((450144254738321218279 : Rat) / 5501670349150000000000)
def q11EdgeS004G028082E2AtanDown : Rat := ((89961559099 : Rat) / 1099511627776)
def q11EdgeS004G028082E2AtanUp : Rat := ((22490389775 : Rat) / 274877906944)
def q11EdgeS004G028082E2AtanIndex : Nat := 0
theorem q11EdgeS004G028082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G028082E2AtanArgument = q11EdgeS004G028082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS004G028082E2AtanArgument = N3.frac (-450144254738321218279) (5501670349150000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (5501670349150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5501670349149999999999 rfl
  have hInt4 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt5 : (-450144254738321218279 : Int) * 1 < (0 : Int) * 5501670349150000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 450144254738321218278 rfl
  have hBridge6 : q11EdgeS004G028082E2AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS004G028082E2AtanArgument) = N3.frac (450144254738321218279) (5501670349150000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-450144254738321218279) (5501670349150000000000))
  have hBridge8 : q11EdgeS004G028082E2AtanMagnitude = N3.frac (450144254738321218279) (5501670349150000000000) := rfl
  have hInt9 : (5501670349150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5501670349150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (450144254738321218279 : Int) * 5501670349150000000000 = (450144254738321218279 : Int) * 5501670349150000000000 := rfl
  have hBridge12 : (-q11EdgeS004G028082E2AtanArgument) = q11EdgeS004G028082E2AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS004G028082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS004G028082E2AtanMagnitude = q11EdgeS004G028082E2AtanReduced := by
  have hBridge1 : q11EdgeS004G028082E2AtanMagnitude = N3.frac (450144254738321218279) (5501670349150000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (5501670349150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5501670349149999999999 rfl
  have hInt4 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt5 : (450144254738321218279 : Int) * 1 ≤ (1 : Int) * 5501670349150000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5051526094411678781721 rfl
  have hBridge6 : q11EdgeS004G028082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G028082E2AtanReduced = N3.frac (450144254738321218279) (5501670349150000000000) := rfl
  have hInt8 : (5501670349150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5501670349150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (450144254738321218279 : Int) * 5501670349150000000000 = (450144254738321218279 : Int) * 5501670349150000000000 := rfl
  have hBridge11 : q11EdgeS004G028082E2AtanMagnitude = q11EdgeS004G028082E2AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G028082E2AtanIndex_exact : atIdx q11EdgeS004G028082E2AtanReduced = q11EdgeS004G028082E2AtanIndex := by
  have hBridge1 : q11EdgeS004G028082E2AtanReduced = N3.frac (450144254738321218279) (5501670349150000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (5501670349150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5501670349149999999999 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (450144254738321218279 : Int) * 8 < (1 : Int) * 5501670349150000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1900516311243430253767 rfl
  have hBridge13 : q11EdgeS004G028082E2AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS004G028082E2AtanIndex]
theorem q11EdgeS004G028082E2AtanRatio_exact : (q11EdgeS004G028082E2AtanReduced - (q11EdgeS004G028082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS004G028082E2AtanReduced * ((q11EdgeS004G028082E2AtanIndex : Rat) / 4)) = q11EdgeS004G028082E2AtanRatio := by
  have hBridge1 : q11EdgeS004G028082E2AtanReduced = N3.frac (450144254738321218279) (5501670349150000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS004G028082E2AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS004G028082E2AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS004G028082E2AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G028082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5501670349150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5501670349150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((450144254738321218279 : Int) * 1 - (0 : Int) * 5501670349150000000000) * (5501670349150000000000 : Int) = (450144254738321218279 : Int) * 5501670349150000000000 * 1 := rfl
  have hBridge16 : (q11EdgeS004G028082E2AtanReduced - ((q11EdgeS004G028082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (450144254738321218279) (5501670349150000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5501670349150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (450144254738321218279 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5501670349150000000000 * 1 := rfl
  have hBridge22 : (q11EdgeS004G028082E2AtanReduced * ((q11EdgeS004G028082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G028082E2AtanReduced * ((q11EdgeS004G028082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (5501670349150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5501670349150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (450144254738321218279 : Int) * 1 * (5501670349150000000000 : Int) = (450144254738321218279 : Int) * 5501670349150000000000 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G028082E2AtanReduced - ((q11EdgeS004G028082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G028082E2AtanReduced * ((q11EdgeS004G028082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (450144254738321218279) (5501670349150000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G028082E2AtanRatio = N3.frac (450144254738321218279) (5501670349150000000000) := rfl
  have hInt35 : (5501670349150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (5501670349150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (450144254738321218279 : Int) * 5501670349150000000000 = (450144254738321218279 : Int) * 5501670349150000000000 := rfl
  have hBridge38 : ((q11EdgeS004G028082E2AtanReduced - ((q11EdgeS004G028082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G028082E2AtanReduced * ((q11EdgeS004G028082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G028082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G028082E2AtanDown_exact : rdn q11EdgeS004G028082E2AtanRatio = q11EdgeS004G028082E2AtanDown := by
  have hBridge1 : q11EdgeS004G028082E2AtanRatio = N3.frac (450144254738321218279) (5501670349150000000000) := rfl
  have hInt2 : 0 < (5501670349150000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (89961559099 : Int) * 5501670349150000000000 ≤ (450144254738321218279 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3072274219652695317504 rfl
  have hInt4 : (450144254738321218279 : Int) * 1099511627776 < ((89961559099 : Int)+1) * 5501670349150000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2429396129497304682495 rfl
  have hBridge5 : (rdn q11EdgeS004G028082E2AtanRatio) = N3.frac (89961559099) 1099511627776 := root129_rdn_cert (89961559099 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G028082E2AtanDown = N3.frac (89961559099) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (89961559099 : Int) * 1099511627776 = (89961559099 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G028082E2AtanRatio) = q11EdgeS004G028082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G028082E2AtanUp_exact : rup q11EdgeS004G028082E2AtanRatio = q11EdgeS004G028082E2AtanUp := by
  have hBridge1 : q11EdgeS004G028082E2AtanRatio = N3.frac (450144254738321218279) (5501670349150000000000) := rfl
  have hInt2 : 0 < (5501670349150000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((89961559100 : Int)-1) * 5501670349150000000000 < (450144254738321218279 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3072274219652695317503 rfl
  have hInt4 : (450144254738321218279 : Int) * 1099511627776 ≤ (89961559100 : Int) * 5501670349150000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2429396129497304682496 rfl
  have hBridge5 : (rup q11EdgeS004G028082E2AtanRatio) = N3.frac (89961559100) 1099511627776 := root129_rup_cert (89961559100 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G028082E2AtanUp = N3.frac (22490389775) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (89961559100 : Int) * 274877906944 = (22490389775 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G028082E2AtanRatio) = q11EdgeS004G028082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G028082E2AtanH0 : Rat := ((8927609483592917954472989353047784741352719414333934068142589265007219790797120088871524495141231658866347204361110849671453 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS004G028082E2AtanH1 : Rat := ((2457202792997425532448518552256601931116538245396878446408882169845986738250011602499493130345229787 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G028082E2AtanH2 : Rat := ((1218600447944230883055405378569002121892591973925549163876164262697764778093 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G028082E2AtanH3 : Rat := ((143939425401793282825984177572396661877820551792335 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G028082E2AtanH4 : Rat := ((13225346276721215094541727 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G028082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G028082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G028082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G028082E2AtanP1 : Rat := ((8093082115522869691801 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G028082E2AtanP2 : Rat := ((65497978128596127927653863192834072726623601 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G028082E2AtanP3 : Rat := ((530080515395449400627235190270916574419090919028297416982202795401 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G028082E2AtanP4 : Rat := ((4289985138934056732318280764024029573111906974307119753722286433578086112248401530207201 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G028082E2AtanP5 : Rat := ((34719202003766107912145740948161317787706490378759847792152387143646715101037438204637290656564450978540859001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G028082E2AtanP6 : Rat := ((280985352801905269038232533826300454276678657903049011817780255118479554834931501719473264964119648493812786198372298925538666750801 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G028082E2AtanH6_exact : hsum (-q11EdgeS004G028082E2AtanDown ^ 2) 6 0 = q11EdgeS004G028082E2AtanH6 := by
  have hBridge1 : q11EdgeS004G028082E2AtanDown = N3.frac (89961559099) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (89961559099 : Int) * (89961559099 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8093082115522869691801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G028082E2AtanDown * q11EdgeS004G028082E2AtanDown) = N3.frac (8093082115522869691801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082E2AtanDown ^ 2) = (q11EdgeS004G028082E2AtanDown * q11EdgeS004G028082E2AtanDown) := pow_two q11EdgeS004G028082E2AtanDown
  have hBridge8 : (q11EdgeS004G028082E2AtanDown ^ 2) = N3.frac (8093082115522869691801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G028082E2AtanDown ^ 2)) = N3.frac (-8093082115522869691801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8093082115522869691801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G028082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G028082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G028082E2AtanH5_exact : hsum (-q11EdgeS004G028082E2AtanDown ^ 2) 5 1 = q11EdgeS004G028082E2AtanH5 := by
  have hBridge1 : q11EdgeS004G028082E2AtanDown = N3.frac (89961559099) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (89961559099 : Int) * (89961559099 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8093082115522869691801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G028082E2AtanDown * q11EdgeS004G028082E2AtanDown) = N3.frac (8093082115522869691801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082E2AtanDown ^ 2) = (q11EdgeS004G028082E2AtanDown * q11EdgeS004G028082E2AtanDown) := pow_two q11EdgeS004G028082E2AtanDown
  have hBridge8 : (q11EdgeS004G028082E2AtanDown ^ 2) = N3.frac (8093082115522869691801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G028082E2AtanDown ^ 2)) = N3.frac (-8093082115522869691801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8093082115522869691801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G028082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G028082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-8093082115522869691801 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G028082E2AtanDown ^ 2)) * q11EdgeS004G028082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G028082E2AtanDown ^ 2)) * q11EdgeS004G028082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G028082E2AtanDown ^ 2)) * q11EdgeS004G028082E2AtanH6)) = q11EdgeS004G028082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G028082E2AtanDown ^ 2) 5 0 q11EdgeS004G028082E2AtanH6 q11EdgeS004G028082E2AtanH5 q11EdgeS004G028082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_2f7080c0f09966f7 : q11EdgeS004G028082E2AtanH4 = N3.frac (13225346276721215094541727) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G028082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082E2AtanH4_exact : hsum (-q11EdgeS004G028082E2AtanDown ^ 2) 4 2 = q11EdgeS004G028082E2AtanH4 := by
  have hBridge1 : q11EdgeS004G028082E2AtanDown = N3.frac (89961559099) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (89961559099 : Int) * (89961559099 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8093082115522869691801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G028082E2AtanDown * q11EdgeS004G028082E2AtanDown) = N3.frac (8093082115522869691801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082E2AtanDown ^ 2) = (q11EdgeS004G028082E2AtanDown * q11EdgeS004G028082E2AtanDown) := pow_two q11EdgeS004G028082E2AtanDown
  have hBridge8 : (q11EdgeS004G028082E2AtanDown ^ 2) = N3.frac (8093082115522869691801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G028082E2AtanDown ^ 2)) = N3.frac (-8093082115522869691801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8093082115522869691801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G028082E2AtanH4 = N3.frac (13225346276721215094541727) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2f7080c0f09966f7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G028082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-8093082115522869691801 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-8093082115522869691801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G028082E2AtanDown ^ 2)) * q11EdgeS004G028082E2AtanH5) = N3.frac (-8093082115522869691801) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-8093082115522869691801 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13225346276721215094541727 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G028082E2AtanDown ^ 2)) * q11EdgeS004G028082E2AtanH5)) = N3.frac (13225346276721215094541727) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13225346276721215094541727 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13225346276721215094541727 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G028082E2AtanDown ^ 2)) * q11EdgeS004G028082E2AtanH5)) = q11EdgeS004G028082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G028082E2AtanDown ^ 2) 4 1 q11EdgeS004G028082E2AtanH5 q11EdgeS004G028082E2AtanH4 q11EdgeS004G028082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_62c3f4433be49f47 : q11EdgeS004G028082E2AtanH3 = N3.frac (143939425401793282825984177572396661877820551792335) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G028082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082E2AtanH3_exact : hsum (-q11EdgeS004G028082E2AtanDown ^ 2) 3 3 = q11EdgeS004G028082E2AtanH3 := by
  have hBridge1 : q11EdgeS004G028082E2AtanDown = N3.frac (89961559099) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (89961559099 : Int) * (89961559099 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8093082115522869691801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G028082E2AtanDown * q11EdgeS004G028082E2AtanDown) = N3.frac (8093082115522869691801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082E2AtanDown ^ 2) = (q11EdgeS004G028082E2AtanDown * q11EdgeS004G028082E2AtanDown) := pow_two q11EdgeS004G028082E2AtanDown
  have hBridge8 : (q11EdgeS004G028082E2AtanDown ^ 2) = N3.frac (8093082115522869691801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G028082E2AtanDown ^ 2)) = N3.frac (-8093082115522869691801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8093082115522869691801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G028082E2AtanH3 = N3.frac (143939425401793282825984177572396661877820551792335) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_62c3f4433be49f47
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G028082E2AtanH4 = N3.frac (13225346276721215094541727) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2f7080c0f09966f7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-8093082115522869691801 : Int) * (13225346276721215094541727 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-107033813423729439454374409502193866873824280327 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G028082E2AtanDown ^ 2)) * q11EdgeS004G028082E2AtanH4) = N3.frac (-107033813423729439454374409502193866873824280327) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-107033813423729439454374409502193866873824280327 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143939425401793282825984177572396661877820551792335 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G028082E2AtanDown ^ 2)) * q11EdgeS004G028082E2AtanH4)) = N3.frac (143939425401793282825984177572396661877820551792335) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143939425401793282825984177572396661877820551792335 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143939425401793282825984177572396661877820551792335 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G028082E2AtanDown ^ 2)) * q11EdgeS004G028082E2AtanH4)) = q11EdgeS004G028082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G028082E2AtanDown ^ 2) 3 2 q11EdgeS004G028082E2AtanH4 q11EdgeS004G028082E2AtanH3 q11EdgeS004G028082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b6a475c21265189e : q11EdgeS004G028082E2AtanH2 = N3.frac (1218600447944230883055405378569002121892591973925549163876164262697764778093) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G028082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082E2AtanH2_exact : hsum (-q11EdgeS004G028082E2AtanDown ^ 2) 2 4 = q11EdgeS004G028082E2AtanH2 := by
  have hBridge1 : q11EdgeS004G028082E2AtanDown = N3.frac (89961559099) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (89961559099 : Int) * (89961559099 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8093082115522869691801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G028082E2AtanDown * q11EdgeS004G028082E2AtanDown) = N3.frac (8093082115522869691801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082E2AtanDown ^ 2) = (q11EdgeS004G028082E2AtanDown * q11EdgeS004G028082E2AtanDown) := pow_two q11EdgeS004G028082E2AtanDown
  have hBridge8 : (q11EdgeS004G028082E2AtanDown ^ 2) = N3.frac (8093082115522869691801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G028082E2AtanDown ^ 2)) = N3.frac (-8093082115522869691801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8093082115522869691801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G028082E2AtanH2 = N3.frac (1218600447944230883055405378569002121892591973925549163876164262697764778093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b6a475c21265189e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G028082E2AtanH3 = N3.frac (143939425401793282825984177572396661877820551792335) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_62c3f4433be49f47
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-8093082115522869691801 : Int) * (143939425401793282825984177572396661877820551792335 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1164913589437891469163957889168081915170873321850954820421766959604145335 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G028082E2AtanDown ^ 2)) * q11EdgeS004G028082E2AtanH3) = N3.frac (-1164913589437891469163957889168081915170873321850954820421766959604145335) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1164913589437891469163957889168081915170873321850954820421766959604145335 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1218600447944230883055405378569002121892591973925549163876164262697764778093 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G028082E2AtanDown ^ 2)) * q11EdgeS004G028082E2AtanH3)) = N3.frac (1218600447944230883055405378569002121892591973925549163876164262697764778093) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1218600447944230883055405378569002121892591973925549163876164262697764778093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1218600447944230883055405378569002121892591973925549163876164262697764778093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G028082E2AtanDown ^ 2)) * q11EdgeS004G028082E2AtanH3)) = q11EdgeS004G028082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G028082E2AtanDown ^ 2) 2 3 q11EdgeS004G028082E2AtanH3 q11EdgeS004G028082E2AtanH2 q11EdgeS004G028082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_436ceb7dbdb45879 : q11EdgeS004G028082E2AtanH1 = N3.frac (2457202792997425532448518552256601931116538245396878446408882169845986738250011602499493130345229787) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G028082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082E2AtanH1_exact : hsum (-q11EdgeS004G028082E2AtanDown ^ 2) 1 5 = q11EdgeS004G028082E2AtanH1 := by
  have hBridge1 : q11EdgeS004G028082E2AtanDown = N3.frac (89961559099) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (89961559099 : Int) * (89961559099 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8093082115522869691801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G028082E2AtanDown * q11EdgeS004G028082E2AtanDown) = N3.frac (8093082115522869691801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082E2AtanDown ^ 2) = (q11EdgeS004G028082E2AtanDown * q11EdgeS004G028082E2AtanDown) := pow_two q11EdgeS004G028082E2AtanDown
  have hBridge8 : (q11EdgeS004G028082E2AtanDown ^ 2) = N3.frac (8093082115522869691801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G028082E2AtanDown ^ 2)) = N3.frac (-8093082115522869691801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8093082115522869691801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G028082E2AtanH1 = N3.frac (2457202792997425532448518552256601931116538245396878446408882169845986738250011602499493130345229787) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_436ceb7dbdb45879
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G028082E2AtanH2 = N3.frac (1218600447944230883055405378569002121892591973925549163876164262697764778093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b6a475c21265189e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-8093082115522869691801 : Int) * (1218600447944230883055405378569002121892591973925549163876164262697764778093 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-9862233491225612717731518369230761249585477925055502879950887188677045026628232777028080066515493 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G028082E2AtanDown ^ 2)) * q11EdgeS004G028082E2AtanH2) = N3.frac (-9862233491225612717731518369230761249585477925055502879950887188677045026628232777028080066515493) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-9862233491225612717731518369230761249585477925055502879950887188677045026628232777028080066515493 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2457202792997425532448518552256601931116538245396878446408882169845986738250011602499493130345229787 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G028082E2AtanDown ^ 2)) * q11EdgeS004G028082E2AtanH2)) = N3.frac (2457202792997425532448518552256601931116538245396878446408882169845986738250011602499493130345229787) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2457202792997425532448518552256601931116538245396878446408882169845986738250011602499493130345229787 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2457202792997425532448518552256601931116538245396878446408882169845986738250011602499493130345229787 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G028082E2AtanDown ^ 2)) * q11EdgeS004G028082E2AtanH2)) = q11EdgeS004G028082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G028082E2AtanDown ^ 2) 1 4 q11EdgeS004G028082E2AtanH2 q11EdgeS004G028082E2AtanH1 q11EdgeS004G028082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_3f820f657dd098e6 : q11EdgeS004G028082E2AtanH0 = N3.frac (8927609483592917954472989353047784741352719414333934068142589265007219790797120088871524495141231658866347204361110849671453) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G028082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082E2AtanH0_exact : hsum (-q11EdgeS004G028082E2AtanDown ^ 2) 0 6 = q11EdgeS004G028082E2AtanH0 := by
  have hBridge1 : q11EdgeS004G028082E2AtanDown = N3.frac (89961559099) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (89961559099 : Int) * (89961559099 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8093082115522869691801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G028082E2AtanDown * q11EdgeS004G028082E2AtanDown) = N3.frac (8093082115522869691801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082E2AtanDown ^ 2) = (q11EdgeS004G028082E2AtanDown * q11EdgeS004G028082E2AtanDown) := pow_two q11EdgeS004G028082E2AtanDown
  have hBridge8 : (q11EdgeS004G028082E2AtanDown ^ 2) = N3.frac (8093082115522869691801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G028082E2AtanDown ^ 2)) = N3.frac (-8093082115522869691801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8093082115522869691801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G028082E2AtanH0 = N3.frac (8927609483592917954472989353047784741352719414333934068142589265007219790797120088871524495141231658866347204361110849671453) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3f820f657dd098e6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G028082E2AtanH1 = N3.frac (2457202792997425532448518552256601931116538245396878446408882169845986738250011602499493130345229787) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_436ceb7dbdb45879
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-8093082115522869691801 : Int) * (2457202792997425532448518552256601931116538245396878446408882169845986738250011602499493130345229787 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-19886343978220308684770577942651403199711157819325403815645405406124219491234650520196653974445927059057286524459214876387 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G028082E2AtanDown ^ 2)) * q11EdgeS004G028082E2AtanH1) = N3.frac (-19886343978220308684770577942651403199711157819325403815645405406124219491234650520196653974445927059057286524459214876387) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-19886343978220308684770577942651403199711157819325403815645405406124219491234650520196653974445927059057286524459214876387 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8927609483592917954472989353047784741352719414333934068142589265007219790797120088871524495141231658866347204361110849671453 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G028082E2AtanDown ^ 2)) * q11EdgeS004G028082E2AtanH1)) = N3.frac (8927609483592917954472989353047784741352719414333934068142589265007219790797120088871524495141231658866347204361110849671453) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8927609483592917954472989353047784741352719414333934068142589265007219790797120088871524495141231658866347204361110849671453 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8927609483592917954472989353047784741352719414333934068142589265007219790797120088871524495141231658866347204361110849671453 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G028082E2AtanDown ^ 2)) * q11EdgeS004G028082E2AtanH1)) = q11EdgeS004G028082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G028082E2AtanDown ^ 2) 0 5 q11EdgeS004G028082E2AtanH1 q11EdgeS004G028082E2AtanH0 q11EdgeS004G028082E2AtanH1_exact hBridge33
theorem q11EdgeS004G028082E2AtanP0_exact : (q11EdgeS004G028082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G028082E2AtanP0 := by
  have hBridge1 : q11EdgeS004G028082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G028082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_9fe2b8c8827e399b : q11EdgeS004G028082E2AtanP1 = N3.frac (8093082115522869691801) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G028082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082E2AtanP1_exact : (q11EdgeS004G028082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G028082E2AtanP1 := by
  have hBridge1 : q11EdgeS004G028082E2AtanP1 = N3.frac (8093082115522869691801) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9fe2b8c8827e399b
  have hBridge2 : q11EdgeS004G028082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G028082E2AtanDown = N3.frac (89961559099) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (89961559099 : Int) * (89961559099 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8093082115522869691801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G028082E2AtanDown * q11EdgeS004G028082E2AtanDown) = N3.frac (8093082115522869691801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082E2AtanDown ^ 2) = (q11EdgeS004G028082E2AtanDown * q11EdgeS004G028082E2AtanDown) := pow_two q11EdgeS004G028082E2AtanDown
  have hBridge10 : (q11EdgeS004G028082E2AtanDown ^ 2) = N3.frac (8093082115522869691801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (8093082115522869691801 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8093082115522869691801 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G028082E2AtanP0 * (q11EdgeS004G028082E2AtanDown ^ 2)) = N3.frac (8093082115522869691801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8093082115522869691801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (8093082115522869691801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G028082E2AtanP0 * (q11EdgeS004G028082E2AtanDown ^ 2)) = q11EdgeS004G028082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082E2AtanDown ^ 2) 0 q11EdgeS004G028082E2AtanP0 q11EdgeS004G028082E2AtanP1 q11EdgeS004G028082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_7a413dc40e4a6a18 : q11EdgeS004G028082E2AtanP2 = N3.frac (65497978128596127927653863192834072726623601) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G028082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082E2AtanP2_exact : (q11EdgeS004G028082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G028082E2AtanP2 := by
  have hBridge1 : q11EdgeS004G028082E2AtanP2 = N3.frac (65497978128596127927653863192834072726623601) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7a413dc40e4a6a18
  have hBridge2 : q11EdgeS004G028082E2AtanP1 = N3.frac (8093082115522869691801) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9fe2b8c8827e399b
  have hBridge3 : q11EdgeS004G028082E2AtanDown = N3.frac (89961559099) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (89961559099 : Int) * (89961559099 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8093082115522869691801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G028082E2AtanDown * q11EdgeS004G028082E2AtanDown) = N3.frac (8093082115522869691801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082E2AtanDown ^ 2) = (q11EdgeS004G028082E2AtanDown * q11EdgeS004G028082E2AtanDown) := pow_two q11EdgeS004G028082E2AtanDown
  have hBridge10 : (q11EdgeS004G028082E2AtanDown ^ 2) = N3.frac (8093082115522869691801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8093082115522869691801 : Int) * (8093082115522869691801 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (65497978128596127927653863192834072726623601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G028082E2AtanP1 * (q11EdgeS004G028082E2AtanDown ^ 2)) = N3.frac (65497978128596127927653863192834072726623601) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (65497978128596127927653863192834072726623601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (65497978128596127927653863192834072726623601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G028082E2AtanP1 * (q11EdgeS004G028082E2AtanDown ^ 2)) = q11EdgeS004G028082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082E2AtanDown ^ 2) 1 q11EdgeS004G028082E2AtanP1 q11EdgeS004G028082E2AtanP2 q11EdgeS004G028082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_1b01db345142728c : q11EdgeS004G028082E2AtanP3 = N3.frac (530080515395449400627235190270916574419090919028297416982202795401) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G028082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082E2AtanP3_exact : (q11EdgeS004G028082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G028082E2AtanP3 := by
  have hBridge1 : q11EdgeS004G028082E2AtanP3 = N3.frac (530080515395449400627235190270916574419090919028297416982202795401) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1b01db345142728c
  have hBridge2 : q11EdgeS004G028082E2AtanP2 = N3.frac (65497978128596127927653863192834072726623601) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7a413dc40e4a6a18
  have hBridge3 : q11EdgeS004G028082E2AtanDown = N3.frac (89961559099) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (89961559099 : Int) * (89961559099 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8093082115522869691801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G028082E2AtanDown * q11EdgeS004G028082E2AtanDown) = N3.frac (8093082115522869691801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082E2AtanDown ^ 2) = (q11EdgeS004G028082E2AtanDown * q11EdgeS004G028082E2AtanDown) := pow_two q11EdgeS004G028082E2AtanDown
  have hBridge10 : (q11EdgeS004G028082E2AtanDown ^ 2) = N3.frac (8093082115522869691801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (65497978128596127927653863192834072726623601 : Int) * (8093082115522869691801 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (530080515395449400627235190270916574419090919028297416982202795401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G028082E2AtanP2 * (q11EdgeS004G028082E2AtanDown ^ 2)) = N3.frac (530080515395449400627235190270916574419090919028297416982202795401) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (530080515395449400627235190270916574419090919028297416982202795401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (530080515395449400627235190270916574419090919028297416982202795401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G028082E2AtanP2 * (q11EdgeS004G028082E2AtanDown ^ 2)) = q11EdgeS004G028082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082E2AtanDown ^ 2) 2 q11EdgeS004G028082E2AtanP2 q11EdgeS004G028082E2AtanP3 q11EdgeS004G028082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_9ecae6a476a3f360 : q11EdgeS004G028082E2AtanP4 = N3.frac (4289985138934056732318280764024029573111906974307119753722286433578086112248401530207201) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G028082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082E2AtanP4_exact : (q11EdgeS004G028082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G028082E2AtanP4 := by
  have hBridge1 : q11EdgeS004G028082E2AtanP4 = N3.frac (4289985138934056732318280764024029573111906974307119753722286433578086112248401530207201) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9ecae6a476a3f360
  have hBridge2 : q11EdgeS004G028082E2AtanP3 = N3.frac (530080515395449400627235190270916574419090919028297416982202795401) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1b01db345142728c
  have hBridge3 : q11EdgeS004G028082E2AtanDown = N3.frac (89961559099) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (89961559099 : Int) * (89961559099 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8093082115522869691801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G028082E2AtanDown * q11EdgeS004G028082E2AtanDown) = N3.frac (8093082115522869691801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082E2AtanDown ^ 2) = (q11EdgeS004G028082E2AtanDown * q11EdgeS004G028082E2AtanDown) := pow_two q11EdgeS004G028082E2AtanDown
  have hBridge10 : (q11EdgeS004G028082E2AtanDown ^ 2) = N3.frac (8093082115522869691801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (530080515395449400627235190270916574419090919028297416982202795401 : Int) * (8093082115522869691801 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (4289985138934056732318280764024029573111906974307119753722286433578086112248401530207201 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G028082E2AtanP3 * (q11EdgeS004G028082E2AtanDown ^ 2)) = N3.frac (4289985138934056732318280764024029573111906974307119753722286433578086112248401530207201) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4289985138934056732318280764024029573111906974307119753722286433578086112248401530207201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (4289985138934056732318280764024029573111906974307119753722286433578086112248401530207201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G028082E2AtanP3 * (q11EdgeS004G028082E2AtanDown ^ 2)) = q11EdgeS004G028082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082E2AtanDown ^ 2) 3 q11EdgeS004G028082E2AtanP3 q11EdgeS004G028082E2AtanP4 q11EdgeS004G028082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d83fd53b344570eb : q11EdgeS004G028082E2AtanP5 = N3.frac (34719202003766107912145740948161317787706490378759847792152387143646715101037438204637290656564450978540859001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G028082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082E2AtanP5_exact : (q11EdgeS004G028082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G028082E2AtanP5 := by
  have hBridge1 : q11EdgeS004G028082E2AtanP5 = N3.frac (34719202003766107912145740948161317787706490378759847792152387143646715101037438204637290656564450978540859001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d83fd53b344570eb
  have hBridge2 : q11EdgeS004G028082E2AtanP4 = N3.frac (4289985138934056732318280764024029573111906974307119753722286433578086112248401530207201) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9ecae6a476a3f360
  have hBridge3 : q11EdgeS004G028082E2AtanDown = N3.frac (89961559099) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (89961559099 : Int) * (89961559099 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8093082115522869691801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G028082E2AtanDown * q11EdgeS004G028082E2AtanDown) = N3.frac (8093082115522869691801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082E2AtanDown ^ 2) = (q11EdgeS004G028082E2AtanDown * q11EdgeS004G028082E2AtanDown) := pow_two q11EdgeS004G028082E2AtanDown
  have hBridge10 : (q11EdgeS004G028082E2AtanDown ^ 2) = N3.frac (8093082115522869691801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4289985138934056732318280764024029573111906974307119753722286433578086112248401530207201 : Int) * (8093082115522869691801 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (34719202003766107912145740948161317787706490378759847792152387143646715101037438204637290656564450978540859001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G028082E2AtanP4 * (q11EdgeS004G028082E2AtanDown ^ 2)) = N3.frac (34719202003766107912145740948161317787706490378759847792152387143646715101037438204637290656564450978540859001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (34719202003766107912145740948161317787706490378759847792152387143646715101037438204637290656564450978540859001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (34719202003766107912145740948161317787706490378759847792152387143646715101037438204637290656564450978540859001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G028082E2AtanP4 * (q11EdgeS004G028082E2AtanDown ^ 2)) = q11EdgeS004G028082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082E2AtanDown ^ 2) 4 q11EdgeS004G028082E2AtanP4 q11EdgeS004G028082E2AtanP5 q11EdgeS004G028082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_2517a4900d3dcf32 : q11EdgeS004G028082E2AtanP6 = N3.frac (280985352801905269038232533826300454276678657903049011817780255118479554834931501719473264964119648493812786198372298925538666750801) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G028082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082E2AtanP6_exact : (q11EdgeS004G028082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G028082E2AtanP6 := by
  have hBridge1 : q11EdgeS004G028082E2AtanP6 = N3.frac (280985352801905269038232533826300454276678657903049011817780255118479554834931501719473264964119648493812786198372298925538666750801) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_2517a4900d3dcf32
  have hBridge2 : q11EdgeS004G028082E2AtanP5 = N3.frac (34719202003766107912145740948161317787706490378759847792152387143646715101037438204637290656564450978540859001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d83fd53b344570eb
  have hBridge3 : q11EdgeS004G028082E2AtanDown = N3.frac (89961559099) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (89961559099 : Int) * (89961559099 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8093082115522869691801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G028082E2AtanDown * q11EdgeS004G028082E2AtanDown) = N3.frac (8093082115522869691801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082E2AtanDown ^ 2) = (q11EdgeS004G028082E2AtanDown * q11EdgeS004G028082E2AtanDown) := pow_two q11EdgeS004G028082E2AtanDown
  have hBridge10 : (q11EdgeS004G028082E2AtanDown ^ 2) = N3.frac (8093082115522869691801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (34719202003766107912145740948161317787706490378759847792152387143646715101037438204637290656564450978540859001 : Int) * (8093082115522869691801 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (280985352801905269038232533826300454276678657903049011817780255118479554834931501719473264964119648493812786198372298925538666750801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G028082E2AtanP5 * (q11EdgeS004G028082E2AtanDown ^ 2)) = N3.frac (280985352801905269038232533826300454276678657903049011817780255118479554834931501719473264964119648493812786198372298925538666750801) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (280985352801905269038232533826300454276678657903049011817780255118479554834931501719473264964119648493812786198372298925538666750801 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (280985352801905269038232533826300454276678657903049011817780255118479554834931501719473264964119648493812786198372298925538666750801 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G028082E2AtanP5 * (q11EdgeS004G028082E2AtanDown ^ 2)) = q11EdgeS004G028082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082E2AtanDown ^ 2) 5 q11EdgeS004G028082E2AtanP5 q11EdgeS004G028082E2AtanP6 q11EdgeS004G028082E2AtanP5_exact hBridge19
def q11EdgeS004G028082E2AtanSeries : QI := ⟨((12622203092984223611379171081709629279293107294950696528457463253855993256599554440704250045680329540126072099745807691701555474965818941927805608979212526347901 : Rat) / (45045 * 2 ^ 520)), ((12622203093125017950539479702597288976894447943560423469676262892975770327645609376901721177935915892313286471128298404703858123471418638775196480914571289237891 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS004G028082E2AtanShifted : QI := ⟨((12622203092984223611379171081709629279293107294950696528457463253855993256599554440704250045680329540126072099745807691701555474965818941927805608979212526347901 : Rat) / (45045 * 2 ^ 520)), ((12622203093125017950539479702597288976894447943560423469676262892975770327645609376901721177935915892313286471128298404703858123471418638775196480914571289237891 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS004G028082E2AtanPositive : QI := ⟨((12622203092984223611379171081709629279293107294950696528457463253855993256599554440704250045680329540126072099745807691701555474965818941927805608979212526347901 : Rat) / (45045 * 2 ^ 520)), ((12622203093125017950539479702597288976894447943560423469676262892975770327645609376901721177935915892313286471128298404703858123471418638775196480914571289237891 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS004G028082E2AtanValue : QI := ⟨((-89761614161 : Rat) / 1099511627776), ((-89761614159 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_3c1e613533506304 : q11EdgeS004G028082E2AtanSeries.lo = N3.frac (12622203092984223611379171081709629279293107294950696528457463253855993256599554440704250045680329540126072099745807691701555474965818941927805608979212526347901) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G028082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e58ed8f67bb02a53 : q11EdgeS004G028082E2AtanSeries.hi = N3.frac (12622203093125017950539479702597288976894447943560423469676262892975770327645609376901721177935915892313286471128298404703858123471418638775196480914571289237891) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G028082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082E2AtanSeries_exact : atser q11EdgeS004G028082E2AtanRatio = q11EdgeS004G028082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G028082E2AtanRatio q11EdgeS004G028082E2AtanDown q11EdgeS004G028082E2AtanUp q11EdgeS004G028082E2AtanH0 q11EdgeS004G028082E2AtanP6 q11EdgeS004G028082E2AtanSeries
    q11EdgeS004G028082E2AtanDown_exact q11EdgeS004G028082E2AtanUp_exact q11EdgeS004G028082E2AtanH0_exact q11EdgeS004G028082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G028082E2AtanDown = N3.frac (89961559099) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G028082E2AtanUp = N3.frac (22490389775) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G028082E2AtanH0 = N3.frac (8927609483592917954472989353047784741352719414333934068142589265007219790797120088871524495141231658866347204361110849671453) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3f820f657dd098e6
  have hBridge7 : q11EdgeS004G028082E2AtanP6 = N3.frac (280985352801905269038232533826300454276678657903049011817780255118479554834931501719473264964119648493812786198372298925538666750801) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_2517a4900d3dcf32
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (89961559099 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 89961559099 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G028082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (89961559099 : Int) * (8927609483592917954472989353047784741352719414333934068142589265007219790797120088871524495141231658866347204361110849671453 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (803141668171037159419180023083406062780233096796966877392379037322829975871477535194015783087874050230754701367385504240008523792700847 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G028082E2AtanDown * q11EdgeS004G028082E2AtanH0) = N3.frac (803141668171037159419180023083406062780233096796966877392379037322829975871477535194015783087874050230754701367385504240008523792700847) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (89961559099 : Int) * (280985352801905269038232533826300454276678657903049011817780255118479554834931501719473264964119648493812786198372298925538666750801 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (25277880422041966100382450982319244917941974380377147088938787839836395719305901481553214245220135872483245301426721107394340969311850467088299 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G028082E2AtanDown * q11EdgeS004G028082E2AtanP6) = N3.frac (25277880422041966100382450982319244917941974380377147088938787839836395719305901481553214245220135872483245301426721107394340969311850467088299) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (25277880422041966100382450982319244917941974380377147088938787839836395719305901481553214245220135872483245301426721107394340969311850467088299 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (25277880422041966100382450982319244917941974380377147088938787839836395719305901481553214245220135872483245301426721107394340969311850467088299 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G028082E2AtanDown * q11EdgeS004G028082E2AtanP6) / (13 : Rat)) = N3.frac (25277880422041966100382450982319244917941974380377147088938787839836395719305901481553214245220135872483245301426721107394340969311850467088299) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((803141668171037159419180023083406062780233096796966877392379037322829975871477535194015783087874050230754701367385504240008523792700847 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (25277880422041966100382450982319244917941974380377147088938787839836395719305901481553214245220135872483245301426721107394340969311850467088299 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (12622203092984223611379171081709629279293107294950696528457463253855993256599554440704250045680329540126072099745807691701555474965818941927805608979212526347901 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G028082E2AtanDown * q11EdgeS004G028082E2AtanH0) - ((q11EdgeS004G028082E2AtanDown * q11EdgeS004G028082E2AtanP6) / (13 : Rat))) = N3.frac (12622203092984223611379171081709629279293107294950696528457463253855993256599554440704250045680329540126072099745807691701555474965818941927805608979212526347901) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((803141668171037159419180023083406062780233096796966877392379037322829975871477535194015783087874050230754701367385504240008523792700847 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (25277880422041966100382450982319244917941974380377147088938787839836395719305901481553214245220135872483245301426721107394340969311850467088299 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (12622203092984398787090495832534704929678414767317977866339919267485319602399284506926584835577596703900791475287404000591494362143093184710722940102949448259971 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G028082E2AtanDown * q11EdgeS004G028082E2AtanH0) + ((q11EdgeS004G028082E2AtanDown * q11EdgeS004G028082E2AtanP6) / (13 : Rat))) = N3.frac (12622203092984398787090495832534704929678414767317977866339919267485319602399284506926584835577596703900791475287404000591494362143093184710722940102949448259971) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((22490389775 : Int) * 1099511627776 - (89961559099 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G028082E2AtanUp - q11EdgeS004G028082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((12622203092984398787090495832534704929678414767317977866339919267485319602399284506926584835577596703900791475287404000591494362143093184710722940102949448259971 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (12622203093125017950539479702597288976894447943560423469676262892975770327645609376901721177935915892313286471128298404703858123471418638775196480914571289237891 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G028082E2AtanDown * q11EdgeS004G028082E2AtanH0) + ((q11EdgeS004G028082E2AtanDown * q11EdgeS004G028082E2AtanP6) / (13 : Rat))) + (q11EdgeS004G028082E2AtanUp - q11EdgeS004G028082E2AtanDown)) = N3.frac (12622203093125017950539479702597288976894447943560423469676262892975770327645609376901721177935915892313286471128298404703858123471418638775196480914571289237891) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G028082E2AtanSeries.lo = N3.frac (12622203092984223611379171081709629279293107294950696528457463253855993256599554440704250045680329540126072099745807691701555474965818941927805608979212526347901) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3c1e613533506304
  have hBridge52 : q11EdgeS004G028082E2AtanSeries.hi = N3.frac (12622203093125017950539479702597288976894447943560423469676262892975770327645609376901721177935915892313286471128298404703858123471418638775196480914571289237891) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e58ed8f67bb02a53
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (12622203092984223611379171081709629279293107294950696528457463253855993256599554440704250045680329540126072099745807691701555474965818941927805608979212526347901 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (12622203092984223611379171081709629279293107294950696528457463253855993256599554440704250045680329540126072099745807691701555474965818941927805608979212526347901 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G028082E2AtanDown * q11EdgeS004G028082E2AtanH0) - ((q11EdgeS004G028082E2AtanDown * q11EdgeS004G028082E2AtanP6) / (13 : Rat))) = q11EdgeS004G028082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (12622203093125017950539479702597288976894447943560423469676262892975770327645609376901721177935915892313286471128298404703858123471418638775196480914571289237891 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (12622203093125017950539479702597288976894447943560423469676262892975770327645609376901721177935915892313286471128298404703858123471418638775196480914571289237891 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G028082E2AtanDown * q11EdgeS004G028082E2AtanH0) + ((q11EdgeS004G028082E2AtanDown * q11EdgeS004G028082E2AtanP6) / (13 : Rat))) + (q11EdgeS004G028082E2AtanUp - q11EdgeS004G028082E2AtanDown)) = q11EdgeS004G028082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_6dd2694ed6fd7a74 : q11EdgeS004G028082E2AtanShifted.lo = N3.frac (12622203092984223611379171081709629279293107294950696528457463253855993256599554440704250045680329540126072099745807691701555474965818941927805608979212526347901) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G028082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9f2ab3b4e4afa5e3 : q11EdgeS004G028082E2AtanShifted.hi = N3.frac (12622203093125017950539479702597288976894447943560423469676262892975770327645609376901721177935915892313286471128298404703858123471418638775196480914571289237891) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G028082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082E2AtanShifted_exact : atanS q11EdgeS004G028082E2AtanReduced = q11EdgeS004G028082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G028082E2AtanReduced q11EdgeS004G028082E2AtanRatio q11EdgeS004G028082E2AtanIndex q11EdgeS004G028082E2AtanSeries q11EdgeS004G028082E2AtanShifted
    q11EdgeS004G028082E2AtanIndex_exact q11EdgeS004G028082E2AtanRatio_exact q11EdgeS004G028082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G028082E2AtanSeries.lo = N3.frac (12622203092984223611379171081709629279293107294950696528457463253855993256599554440704250045680329540126072099745807691701555474965818941927805608979212526347901) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3c1e613533506304
  have hBridge5 : q11EdgeS004G028082E2AtanSeries.hi = N3.frac (12622203093125017950539479702597288976894447943560423469676262892975770327645609376901721177935915892313286471128298404703858123471418638775196480914571289237891) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e58ed8f67bb02a53
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (12622203092984223611379171081709629279293107294950696528457463253855993256599554440704250045680329540126072099745807691701555474965818941927805608979212526347901 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (12622203092984223611379171081709629279293107294950696528457463253855993256599554440704250045680329540126072099745807691701555474965818941927805608979212526347901 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS004G028082E2AtanSeries.lo) = N3.frac (12622203092984223611379171081709629279293107294950696528457463253855993256599554440704250045680329540126072099745807691701555474965818941927805608979212526347901) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (12622203093125017950539479702597288976894447943560423469676262892975770327645609376901721177935915892313286471128298404703858123471418638775196480914571289237891 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (12622203093125017950539479702597288976894447943560423469676262892975770327645609376901721177935915892313286471128298404703858123471418638775196480914571289237891 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS004G028082E2AtanSeries.hi) = N3.frac (12622203093125017950539479702597288976894447943560423469676262892975770327645609376901721177935915892313286471128298404703858123471418638775196480914571289237891) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS004G028082E2AtanShifted.lo = N3.frac (12622203092984223611379171081709629279293107294950696528457463253855993256599554440704250045680329540126072099745807691701555474965818941927805608979212526347901) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6dd2694ed6fd7a74
  have hBridge17 : q11EdgeS004G028082E2AtanShifted.hi = N3.frac (12622203093125017950539479702597288976894447943560423469676262892975770327645609376901721177935915892313286471128298404703858123471418638775196480914571289237891) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9f2ab3b4e4afa5e3
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (12622203092984223611379171081709629279293107294950696528457463253855993256599554440704250045680329540126072099745807691701555474965818941927805608979212526347901 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (12622203092984223611379171081709629279293107294950696528457463253855993256599554440704250045680329540126072099745807691701555474965818941927805608979212526347901 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS004G028082E2AtanSeries.lo) = q11EdgeS004G028082E2AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (12622203093125017950539479702597288976894447943560423469676262892975770327645609376901721177935915892313286471128298404703858123471418638775196480914571289237891 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (12622203093125017950539479702597288976894447943560423469676262892975770327645609376901721177935915892313286471128298404703858123471418638775196480914571289237891 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS004G028082E2AtanSeries.hi) = q11EdgeS004G028082E2AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS004G028082E2AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_b10fed936bd597e2 : q11EdgeS004G028082E2AtanPositive.lo = N3.frac (12622203092984223611379171081709629279293107294950696528457463253855993256599554440704250045680329540126072099745807691701555474965818941927805608979212526347901) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G028082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5595eb895240a803 : q11EdgeS004G028082E2AtanPositive.hi = N3.frac (12622203093125017950539479702597288976894447943560423469676262892975770327645609376901721177935915892313286471128298404703858123471418638775196480914571289237891) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G028082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082E2AtanPositive_exact : atanP q11EdgeS004G028082E2AtanMagnitude = q11EdgeS004G028082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G028082E2AtanMagnitude q11EdgeS004G028082E2AtanReduced q11EdgeS004G028082E2AtanShifted q11EdgeS004G028082E2AtanPositive
    q11EdgeS004G028082E2AtanReduced_exact q11EdgeS004G028082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G028082E2AtanMagnitude = N3.frac (450144254738321218279) (5501670349150000000000) := rfl
  have hInt5 : 0 < (5501670349150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5501670349149999999999 rfl
  have hInt6 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt7 : (450144254738321218279 : Int) * 1 ≤ (1 : Int) * 5501670349150000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5051526094411678781721 rfl
  have hBridge8 : q11EdgeS004G028082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G028082E2AtanShifted.lo = N3.frac (12622203092984223611379171081709629279293107294950696528457463253855993256599554440704250045680329540126072099745807691701555474965818941927805608979212526347901) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6dd2694ed6fd7a74
  have hBridge10 : q11EdgeS004G028082E2AtanShifted.hi = N3.frac (12622203093125017950539479702597288976894447943560423469676262892975770327645609376901721177935915892313286471128298404703858123471418638775196480914571289237891) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9f2ab3b4e4afa5e3
  have hBridge11 : q11EdgeS004G028082E2AtanPositive.lo = N3.frac (12622203092984223611379171081709629279293107294950696528457463253855993256599554440704250045680329540126072099745807691701555474965818941927805608979212526347901) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b10fed936bd597e2
  have hBridge12 : q11EdgeS004G028082E2AtanPositive.hi = N3.frac (12622203093125017950539479702597288976894447943560423469676262892975770327645609376901721177935915892313286471128298404703858123471418638775196480914571289237891) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5595eb895240a803
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt15 : (12622203092984223611379171081709629279293107294950696528457463253855993256599554440704250045680329540126072099745807691701555474965818941927805608979212526347901 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (12622203092984223611379171081709629279293107294950696528457463253855993256599554440704250045680329540126072099745807691701555474965818941927805608979212526347901 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS004G028082E2AtanShifted.lo = q11EdgeS004G028082E2AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (12622203093125017950539479702597288976894447943560423469676262892975770327645609376901721177935915892313286471128298404703858123471418638775196480914571289237891 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (12622203093125017950539479702597288976894447943560423469676262892975770327645609376901721177935915892313286471128298404703858123471418638775196480914571289237891 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS004G028082E2AtanShifted.hi = q11EdgeS004G028082E2AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS004G028082E2AtanValue_exact : atanI q11EdgeS004G028082E2AtanArgument = q11EdgeS004G028082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G028082E2AtanArgument q11EdgeS004G028082E2AtanMagnitude q11EdgeS004G028082E2AtanPositive q11EdgeS004G028082E2AtanValue
    q11EdgeS004G028082E2AtanMagnitude_exact q11EdgeS004G028082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G028082E2AtanArgument = N3.frac (-450144254738321218279) (5501670349150000000000) := rfl
  have hInt5 : 0 < (5501670349150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5501670349149999999999 rfl
  have hInt6 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt7 : (-450144254738321218279 : Int) * 1 < (0 : Int) * 5501670349150000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 450144254738321218278 rfl
  have hBridge8 : q11EdgeS004G028082E2AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G028082E2AtanPositive.lo = N3.frac (12622203092984223611379171081709629279293107294950696528457463253855993256599554440704250045680329540126072099745807691701555474965818941927805608979212526347901) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b10fed936bd597e2
  have hBridge10 : q11EdgeS004G028082E2AtanPositive.hi = N3.frac (12622203093125017950539479702597288976894447943560423469676262892975770327645609376901721177935915892313286471128298404703858123471418638775196480914571289237891) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5595eb895240a803
  have hBridge11 : (-q11EdgeS004G028082E2AtanPositive.hi) = N3.frac (-12622203093125017950539479702597288976894447943560423469676262892975770327645609376901721177935915892313286471128298404703858123471418638775196480914571289237891) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (12622203093125017950539479702597288976894447943560423469676262892975770327645609376901721177935915892313286471128298404703858123471418638775196480914571289237891) (((45045 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((45045 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (-89761614161 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) ≤ (-12622203093125017950539479702597288976894447943560423469676262892975770327645609376901721177935915892313286471128298404703858123471418638775196480914571289237891 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 27780482372789709033452685101571873111127571246220942846434194830186852378207045248632716217872053140971643052302303316564742096188437812389206103647569475272704 rfl
  have hInt14 : (-12622203093125017950539479702597288976894447943560423469676262892975770327645609376901721177935915892313286471128298404703858123471418638775196480914571289237891 : Int) * 1099511627776 < ((-89761614161 : Int)+1) * ((45045 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 126831922927501948272227175645738805624823285301256653236652608429319543969866663185297633288925557073504513121012324308576337878535180297879492448539069399433215 rfl
  have hBridge15 : (rdn (-q11EdgeS004G028082E2AtanPositive.hi)) = N3.frac (-89761614161) 1099511627776 := root129_rdn_cert (-89761614161 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS004G028082E2AtanPositive.lo) = N3.frac (-12622203092984223611379171081709629279293107294950696528457463253855993256599554440704250045680329540126072099745807691701555474965818941927805608979212526347901) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (12622203092984223611379171081709629279293107294950696528457463253855993256599554440704250045680329540126072099745807691701555474965818941927805608979212526347901) (((45045 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((45045 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt18 : ((-89761614159 : Int)-1) * ((45045 * 2 ^ 520 : Nat) : Int) < (-12622203092984223611379171081709629279293107294950696528457463253855993256599554440704250045680329540126072099745807691701555474965818941927805608979212526347901 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 27973090104295204490489212495063173647933215185107207344734846790769917991734645215811895273768534300318442237352308786011558653191692762290776387179457516929023 rfl
  have hInt19 : (-12622203092984223611379171081709629279293107294950696528457463253855993256599554440704250045680329540126072099745807691701555474965818941927805608979212526347901 : Int) * 1099511627776 ≤ (-89761614159 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 126639315195996452815190648252247505088017641362370388738351956468736478356339063218118454233029075914157713935962318839129521321531925347977922165007181357776896 rfl
  have hBridge20 : (rup (-q11EdgeS004G028082E2AtanPositive.lo)) = N3.frac (-89761614159) 1099511627776 := root129_rup_cert (-89761614159 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS004G028082E2AtanValue.lo = N3.frac (-89761614161) (1099511627776) := rfl
  have hBridge22 : q11EdgeS004G028082E2AtanValue.hi = N3.frac (-89761614159) (1099511627776) := rfl
  have hInt23 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-89761614161 : Int) * 1099511627776 = (-89761614161 : Int) * 1099511627776 := rfl
  have hBridge26 : (rdn (-q11EdgeS004G028082E2AtanPositive.hi)) = q11EdgeS004G028082E2AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (-89761614159 : Int) * 1099511627776 = (-89761614159 : Int) * 1099511627776 := rfl
  have hBridge30 : (rup (-q11EdgeS004G028082E2AtanPositive.lo)) = q11EdgeS004G028082E2AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS004G028082E2 : EV := ⟨⟨((8926566577 : Rat) / 1099511627776), ((2231641645 : Rat) / 274877906944)⟩, ⟨((-239200816523 : Rat) / 2199023255552), ((-239200816519 : Rat) / 2199023255552)⟩, ⟨((-89761614161 : Rat) / 1099511627776), ((-89761614159 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G028082E2AtU_exact : edge q11EdgeS004G028082E2U q11EdgeS004G028082Y = q11EdgeS004G028082E2 := by
  refine q11Edge082_exact q11EdgeS004G028082E2U q11EdgeS004G028082Y q11EdgeS004G028082E2LogArgument q11EdgeS004G028082E2AtanArgument q11EdgeS004G028082E2LogValue q11EdgeS004G028082E2AtanValue q11EdgeS004G028082E2
    q11EdgeS004G028082E2LogArgument_exact q11EdgeS004G028082E2AtanArgument_exact q11EdgeS004G028082E2LogValue_exact q11EdgeS004G028082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G028082E2U = N3.frac (-450144254738321218279) (6154378315848907645000) := rfl
  have hBridge5 : q11EdgeS004G028082Y = N3.frac (1100334069830000000) (1230875663169781529) := rfl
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
  have hInt16 : 0 < (6154378315848907645000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6154378315848907644999 rfl
  have hInt17 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt18 : (-450144254738321218279 : Int) * 1 < (0 : Int) * 6154378315848907645000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 450144254738321218278 rfl
  have hBridge19 : q11EdgeS004G028082E2U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1230875663169781529 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1230875663169781528 rfl
  have hInt22 : (0 : Int) * 1230875663169781529 ≤ (1100334069830000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1100334069830000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G028082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G028082E2LogValue.lo = N3.frac (-239200816523) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G028082E2LogValue.hi = N3.frac (-239200816519) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-239200816523 : Int) * (2199023255552 : Int) = (-239200816523 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082E2LogValue.lo) = N3.frac (-239200816523) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-239200816519 : Int) * (2199023255552 : Int) = (-239200816519 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082E2LogValue.hi) = N3.frac (-239200816519) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G028082E2AtanValue.lo = N3.frac (-89761614161) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G028082E2AtanValue.hi = N3.frac (-89761614159) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-239200816519 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2438224072071 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082E2LogValue.hi) - (1 : Rat)) = N3.frac (-2438224072071) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (6154378315848907645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (13533621040016699808050881495040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (-450144254738321218279 : Int) * (-2438224072071 : Int) * (13533621040016699808050881495040000 : Int) = (1097552557807435097362645018585809 : Int) * 6154378315848907645000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G028082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082E2LogValue.hi) - (1 : Rat))) = N3.frac (1097552557807435097362645018585809) (13533621040016699808050881495040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1230875663169781529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (10573141437513046725039751168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1100334069830000000 : Int) * (-89761614161 : Int) * (10573141437513046725039751168 : Int) = (-771623142377213209864296875 : Int) * 1230875663169781529 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G028082Y * q11EdgeS004G028082E2AtanValue.lo) = N3.frac (-771623142377213209864296875) (10573141437513046725039751168) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (13533621040016699808050881495040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (10573141437513046725039751168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (13533621040016699808050881495040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((1097552557807435097362645018585809 : Int) * 10573141437513046725039751168 + (-771623142377213209864296875 : Int) * 13533621040016699808050881495040000) * (13533621040016699808050881495040000 : Int) = (109874935564602188736345018585809 : Int) * 13533621040016699808050881495040000 * 10573141437513046725039751168 := rfl
  have hBridge57 : ((q11EdgeS004G028082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS004G028082Y * q11EdgeS004G028082E2AtanValue.lo)) = N3.frac (109874935564602188736345018585809) (13533621040016699808050881495040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-239200816523 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2438224072075 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082E2LogValue.lo) - (1 : Rat)) = N3.frac (-2438224072075) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (6154378315848907645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (541344841600667992322035259801600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (-450144254738321218279 : Int) * (-2438224072075 : Int) * (541344841600667992322035259801600 : Int) = (43902102312369426975263932138357 : Int) * 6154378315848907645000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G028082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082E2LogValue.lo) - (1 : Rat))) = N3.frac (43902102312369426975263932138357) (541344841600667992322035259801600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1230875663169781529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (10573141437513046725039751168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1100334069830000000 : Int) * (-89761614159 : Int) * (10573141437513046725039751168 : Int) = (-771623142360020490023203125 : Int) * 1230875663169781529 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G028082Y * q11EdgeS004G028082E2AtanValue.hi) = N3.frac (-771623142360020490023203125) (10573141437513046725039751168) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (541344841600667992322035259801600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (10573141437513046725039751168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (541344841600667992322035259801600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((43902102312369426975263932138357 : Int) * 10573141437513046725039751168 + (-771623142360020490023203125 : Int) * 541344841600667992322035259801600) * (541344841600667992322035259801600 : Int) = (4394997423536377886075932138357 : Int) * 541344841600667992322035259801600 * 10573141437513046725039751168 := rfl
  have hBridge77 : ((q11EdgeS004G028082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS004G028082Y * q11EdgeS004G028082E2AtanValue.hi)) = N3.frac (4394997423536377886075932138357) (541344841600667992322035259801600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (13533621040016699808050881495040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (8926566577 : Int) * 13533621040016699808050881495040000 ≤ (109874935564602188736345018585809 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12821814115001769609019971845750784 rfl
  have hInt80 : (109874935564602188736345018585809 : Int) * 1099511627776 < ((8926566577 : Int)+1) * 13533621040016699808050881495040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 711806925014930199030909649289215 rfl
  have hBridge81 : (rdn ((q11EdgeS004G028082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS004G028082Y * q11EdgeS004G028082E2AtanValue.lo))) = N3.frac (8926566577) 1099511627776 := root129_rdn_cert (8926566577 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (541344841600667992322035259801600 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((8926566580 : Int)-1) * 541344841600667992322035259801600 < (4394997423536377886075932138357 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 477237179533489475176872785477631 rfl
  have hInt84 : (4394997423536377886075932138357 : Int) * 1099511627776 ≤ (8926566580 : Int) * 541344841600667992322035259801600 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 64107662067178517145162474323968 rfl
  have hBridge85 : (rup ((q11EdgeS004G028082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS004G028082Y * q11EdgeS004G028082E2AtanValue.hi))) = N3.frac (8926566580) 1099511627776 := root129_rup_cert (8926566580 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G028082E2.g.lo = N3.frac (8926566577) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (8926566577 : Int) * 1099511627776 = (8926566577 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G028082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS004G028082Y * q11EdgeS004G028082E2AtanValue.lo))) = q11EdgeS004G028082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G028082E2.g.hi = N3.frac (2231641645) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (8926566580 : Int) * 274877906944 = (2231641645 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G028082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS004G028082Y * q11EdgeS004G028082E2AtanValue.hi))) = q11EdgeS004G028082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G028082E2.l.lo = N3.frac (-239200816523) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-239200816523 : Int) * 2199023255552 = (-239200816523 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082E2LogValue.lo) = q11EdgeS004G028082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G028082E2.l.hi = N3.frac (-239200816519) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-239200816519 : Int) * 2199023255552 = (-239200816519 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082E2LogValue.hi) = q11EdgeS004G028082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G028082E2.a.lo = N3.frac (-89761614161) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (-89761614161 : Int) * 1099511627776 = (-89761614161 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G028082E2AtanValue.lo = q11EdgeS004G028082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G028082E2.a.hi = N3.frac (-89761614159) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (-89761614159 : Int) * 1099511627776 = (-89761614159 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G028082E2AtanValue.hi = q11EdgeS004G028082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G028082E2_exact : edge (q11EdgeS004G028082X - 2) q11EdgeS004G028082Y = q11EdgeS004G028082E2 := by
  rw [q11EdgeS004G028082E2U_exact]
  exact q11EdgeS004G028082E2AtU_exact

end Li2Lean.P0.Q11Data
end
