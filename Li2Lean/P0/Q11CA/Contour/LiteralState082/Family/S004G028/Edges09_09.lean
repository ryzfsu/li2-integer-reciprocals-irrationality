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
def q11EdgeS004G028082F00U : Rat := ((14935801534883947894221 : Rat) / 6154378315848907645000)
def q11EdgeS004G028082F00LogArgument : Rat := ((253346544120157976691468026949725740205196841 : Rat) / 37876372454591236829372080539739446025000000)
def q11EdgeS004G028082F00AtanArgument : Rat := ((14935801534883947894221 : Rat) / 5501670349150000000000)
theorem q11EdgeS004G028082F00U_exact : q11EdgeS004G028082X + frequencyEdge 0 = q11EdgeS004G028082F00U := by
  have hBridge1 : q11EdgeS004G028082X = N3.frac (11858612376959494071721) (6154378315848907645000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (6154378315848907645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6154378315848907645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11858612376959494071721 : Int) * 2 + (1 : Int) * 6154378315848907645000) * (6154378315848907645000 : Int) = (14935801534883947894221 : Int) * 6154378315848907645000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G028082X + frequencyEdge 0) = N3.frac (14935801534883947894221) (6154378315848907645000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G028082F00U = N3.frac (14935801534883947894221) (6154378315848907645000) := rfl
  have hInt9 : (6154378315848907645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6154378315848907645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (14935801534883947894221 : Int) * 6154378315848907645000 = (14935801534883947894221 : Int) * 6154378315848907645000 := rfl
  have hBridge12 : (q11EdgeS004G028082X + frequencyEdge 0) = q11EdgeS004G028082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G028082F00LogArgument_exact : q11EdgeS004G028082F00U ^ 2 + q11EdgeS004G028082Y ^ 2 = q11EdgeS004G028082F00LogArgument := by
  have hBridge1 : q11EdgeS004G028082F00U = N3.frac (14935801534883947894221) (6154378315848907645000) := rfl
  have hInt2 : (6154378315848907645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (6154378315848907645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (37876372454591236829372080539739446025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14935801534883947894221 : Int) * (14935801534883947894221 : Int) * (37876372454591236829372080539739446025000000 : Int) = (223078167489441693785745526949725740205196841 : Int) * 6154378315848907645000 * 6154378315848907645000 := rfl
  have hBridge6 : (q11EdgeS004G028082F00U * q11EdgeS004G028082F00U) = N3.frac (223078167489441693785745526949725740205196841) (37876372454591236829372080539739446025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082F00U ^ 2) = (q11EdgeS004G028082F00U * q11EdgeS004G028082F00U) := pow_two q11EdgeS004G028082F00U
  have hBridge8 : (q11EdgeS004G028082F00U ^ 2) = N3.frac (223078167489441693785745526949725740205196841) (37876372454591236829372080539739446025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((223078167489441693785745526949725740205196841 : Int) * 1515054898183649473174883221589577841 + (1210735065228651316228900000000000000 : Int) * 37876372454591236829372080539739446025000000) * (37876372454591236829372080539739446025000000 : Int) = (253346544120157976691468026949725740205196841 : Int) * 37876372454591236829372080539739446025000000 * 1515054898183649473174883221589577841 := rfl
  have hBridge21 : ((q11EdgeS004G028082F00U ^ 2) + (q11EdgeS004G028082Y ^ 2)) = N3.frac (253346544120157976691468026949725740205196841) (37876372454591236829372080539739446025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G028082F00LogArgument = N3.frac (253346544120157976691468026949725740205196841) (37876372454591236829372080539739446025000000) := rfl
  have hInt23 : (37876372454591236829372080539739446025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (37876372454591236829372080539739446025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (253346544120157976691468026949725740205196841 : Int) * 37876372454591236829372080539739446025000000 = (253346544120157976691468026949725740205196841 : Int) * 37876372454591236829372080539739446025000000 := rfl
  have hBridge26 : ((q11EdgeS004G028082F00U ^ 2) + (q11EdgeS004G028082Y ^ 2)) = q11EdgeS004G028082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G028082F00AtanArgument_exact : q11EdgeS004G028082F00U / q11EdgeS004G028082Y = q11EdgeS004G028082F00AtanArgument := by
  have hBridge1 : q11EdgeS004G028082F00U = N3.frac (14935801534883947894221) (6154378315848907645000) := rfl
  have hBridge2 : q11EdgeS004G028082Y = N3.frac (1100334069830000000) (1230875663169781529) := rfl
  have hInt3 : (6154378315848907645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1230875663169781529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5501670349150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1100334069830000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14935801534883947894221 : Int) * 1230875663169781529 * (5501670349150000000000 : Int) = (14935801534883947894221 : Int) * 6154378315848907645000 * (1100334069830000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G028082F00U / q11EdgeS004G028082Y) = N3.frac (14935801534883947894221) (5501670349150000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G028082F00AtanArgument = N3.frac (14935801534883947894221) (5501670349150000000000) := rfl
  have hInt10 : (5501670349150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5501670349150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14935801534883947894221 : Int) * 5501670349150000000000 = (14935801534883947894221 : Int) * 5501670349150000000000 := rfl
  have hBridge13 : (q11EdgeS004G028082F00U / q11EdgeS004G028082Y) = q11EdgeS004G028082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G028082F00LogK : Int := 3
def q11EdgeS004G028082F00LogDown : Rat := ((919298275761 : Rat) / 1099511627776)
def q11EdgeS004G028082F00LogUp : Rat := ((459649137881 : Rat) / 549755813888)
def q11EdgeS004G028082F00LogY : Rat := ((-180213352015 : Rat) / 2018809903537)
theorem q11EdgeS004G028082F00LogK_exact : logRed q11EdgeS004G028082F00LogArgument = q11EdgeS004G028082F00LogK := by
  have hBridge1 : q11EdgeS004G028082F00LogArgument = N3.frac (253346544120157976691468026949725740205196841) (37876372454591236829372080539739446025000000) := rfl
  have hInt2 : (37876372454591236829372080539739446025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (11922051310142116405236049140196680276244761 : Int) * 253346544120157976691468026949725740205196841 + (-79743922200278809198009586201503734907776812 : Int) * 37876372454591236829372080539739446025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G028082F00LogArgument.num = (253346544120157976691468026949725740205196841 : Int) ∧ q11EdgeS004G028082F00LogArgument.den = (37876372454591236829372080539739446025000000 : Nat) := N3.canonical hInt2 (11922051310142116405236049140196680276244761) (-79743922200278809198009586201503734907776812) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 147 ≤ 253346544120157976691468026949725740205196841 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (253346544120157976691468026949725740205196841 : Nat) < 2 ^ (147 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 253346544120157976691468026949725740205196841 = 147 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 37876372454591236829372080539739446025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (37876372454591236829372080539739446025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 37876372454591236829372080539739446025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (37876372454591236829372080539739446025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (303010979636729894634976644317915568200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (253346544120157976691468026949725740205196841 : Int) * 1 * (303010979636729894634976644317915568200000000 : Int) = (253346544120157976691468026949725740205196841 : Int) * 37876372454591236829372080539739446025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS004G028082F00LogArgument / pow2z (3 : Int)) = N3.frac (253346544120157976691468026949725740205196841) (303010979636729894634976644317915568200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (303010979636729894634976644317915568200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 303010979636729894634976644317915568199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (253346544120157976691468026949725740205196841 : Int) * 3 ≤ (4 : Int) * 303010979636729894634976644317915568200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 452004286186445648465502496422485052184409477 rfl
  have hBridge42 : (q11EdgeS004G028082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (303010979636729894634976644317915568200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 303010979636729894634976644317915568199999999 rfl
  have hInt45 : (2 : Int) * 303010979636729894634976644317915568200000000 ≤ (253346544120157976691468026949725740205196841 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 154017673087014140804450792213346084215590523 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G028082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (147 : Int) - 144 = 3 := rfl
  have he : (Nat.log2 q11EdgeS004G028082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G028082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 253346544120157976691468026949725740205196841 : Int) - (Nat.log2 37876372454591236829372080539739446025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G028082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS004G028082F00LogDown_exact : rdn (q11EdgeS004G028082F00LogArgument / pow2z q11EdgeS004G028082F00LogK) = q11EdgeS004G028082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G028082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS004G028082F00LogK]
  have hBridge8 : pow2z q11EdgeS004G028082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082F00LogArgument = N3.frac (253346544120157976691468026949725740205196841) (37876372454591236829372080539739446025000000) := rfl
  have hInt10 : (37876372454591236829372080539739446025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (303010979636729894634976644317915568200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (253346544120157976691468026949725740205196841 : Int) * 1 * (303010979636729894634976644317915568200000000 : Int) = (253346544120157976691468026949725740205196841 : Int) * 37876372454591236829372080539739446025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS004G028082F00LogArgument / pow2z q11EdgeS004G028082F00LogK) = N3.frac (253346544120157976691468026949725740205196841) (303010979636729894634976644317915568200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (303010979636729894634976644317915568200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (919298275761 : Int) * 303010979636729894634976644317915568200000000 ≤ (253346544120157976691468026949725740205196841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 281824403889443638586424961943864502203055616 rfl
  have hInt18 : (253346544120157976691468026949725740205196841 : Int) * 1099511627776 < ((919298275761 : Int)+1) * 303010979636729894634976644317915568200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21186575747286256048551682374051065996944383 rfl
  have hBridge19 : (rdn (q11EdgeS004G028082F00LogArgument / pow2z q11EdgeS004G028082F00LogK)) = N3.frac (919298275761) 1099511627776 := root129_rdn_cert (919298275761 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G028082F00LogDown = N3.frac (919298275761) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (919298275761 : Int) * 1099511627776 = (919298275761 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G028082F00LogArgument / pow2z q11EdgeS004G028082F00LogK)) = q11EdgeS004G028082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G028082F00LogUp_exact : rup (q11EdgeS004G028082F00LogArgument / pow2z q11EdgeS004G028082F00LogK) = q11EdgeS004G028082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G028082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS004G028082F00LogK]
  have hBridge8 : pow2z q11EdgeS004G028082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082F00LogArgument = N3.frac (253346544120157976691468026949725740205196841) (37876372454591236829372080539739446025000000) := rfl
  have hInt10 : (37876372454591236829372080539739446025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (303010979636729894634976644317915568200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (253346544120157976691468026949725740205196841 : Int) * 1 * (303010979636729894634976644317915568200000000 : Int) = (253346544120157976691468026949725740205196841 : Int) * 37876372454591236829372080539739446025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS004G028082F00LogArgument / pow2z q11EdgeS004G028082F00LogK) = N3.frac (253346544120157976691468026949725740205196841) (303010979636729894634976644317915568200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (303010979636729894634976644317915568200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((919298275762 : Int)-1) * 303010979636729894634976644317915568200000000 < (253346544120157976691468026949725740205196841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 281824403889443638586424961943864502203055615 rfl
  have hInt18 : (253346544120157976691468026949725740205196841 : Int) * 1099511627776 ≤ (919298275762 : Int) * 303010979636729894634976644317915568200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21186575747286256048551682374051065996944384 rfl
  have hBridge19 : (rup (q11EdgeS004G028082F00LogArgument / pow2z q11EdgeS004G028082F00LogK)) = N3.frac (919298275762) 1099511627776 := root129_rup_cert (919298275762 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G028082F00LogUp = N3.frac (459649137881) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (919298275762 : Int) * 549755813888 = (459649137881 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G028082F00LogArgument / pow2z q11EdgeS004G028082F00LogK)) = q11EdgeS004G028082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G028082F00LogY_exact : logCoordinate q11EdgeS004G028082F00LogDown = q11EdgeS004G028082F00LogY := by
  have hBridge1 : q11EdgeS004G028082F00LogDown = N3.frac (919298275761) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((919298275761 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-180213352015 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G028082F00LogDown - (1 : Rat)) = N3.frac (-180213352015) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((919298275761 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2018809903537 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G028082F00LogDown + (1 : Rat)) = N3.frac (2018809903537) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2018809903537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2018809903537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-180213352015 : Int) * 1099511627776 * (2018809903537 : Int) = (-180213352015 : Int) * 1099511627776 * (2018809903537 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G028082F00LogDown - (1 : Rat)) / (q11EdgeS004G028082F00LogDown + (1 : Rat))) = N3.frac (-180213352015) (2018809903537) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G028082F00LogDown = ((q11EdgeS004G028082F00LogDown - (1 : Rat)) / (q11EdgeS004G028082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G028082F00LogDown = N3.frac (-180213352015) (2018809903537) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G028082F00LogY = N3.frac (-180213352015) (2018809903537) := rfl
  have hInt23 : (2018809903537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2018809903537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-180213352015 : Int) * 2018809903537 = (-180213352015 : Int) * 2018809903537 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G028082F00LogDown = q11EdgeS004G028082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G028082F00LogH0 : Rat := ((111621290401399366332253881463566423269126220038867065175025341840291602294159856755425433248210341368481795851555651594077476 : Rat) / 111324168540888800746937190230846237181015831818551352739030973338742617195976046617188401526864901806697813864912689161922051)
def q11EdgeS004G028082F00LogH1 : Rat := ((9148727169550290253263830779294429835368308525355404662170647181935369139490277395857490801021586113 : Rat) / 27314836610981168766904077886999328542027084919427971803383948929533010513592369669932099594918014179)
def q11EdgeS004G028082F00LogH2 : Rat := ((6740436577255676956093356503316968047827350693732333482718631993875811891616 : Rat) / 33510256975804781201583107840506511375432342043456675617087445024954094837455)
def q11EdgeS004G028082F00LogH3 : Rat := ((236384867632867432881112321359542438213714774273177 : Rat) / 1644435716130957704127837670530898166775608140299939)
def q11EdgeS004G028082F00LogH4 : Rat := ((45123819363010124437256084 : Rat) / 403483749235288053265926531)
def q11EdgeS004G028082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G028082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G028082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G028082F00LogP1 : Rat := ((32476852244482304560225 : Rat) / 4075593426619071245110369)
def q11EdgeS004G028082F00LogP2 : Rat := ((1054745931709935303414302066478613830652050625 : Rat) / 16610461779100582869978158288190890573490991316161)
def q11EdgeS004G028082F00LogP3 : Rat := ((34254827779612391888528065158186243663169762881693092401685061390625 : Rat) / 67697488840009658993097187556578810859459276855468031549671606111018373409)
def q11EdgeS004G028082F00LogP4 : Rat := ((1112488980458659506602979158680376008170834855105872000001137351039612294395457517562890625 : Rat) / 275907440514961300675798766535346752949768534539676482862464130601343540541337067373051511059777921)
def q11EdgeS004G028082F00LogP5 : Rat := ((36130140241970646654726168898799166986528919541357029432276644772438738025720084756871938175903652676670400390625 : Rat) / 1124486550918068694413506972028749870515311432510619724636676498371137547434101480981701025523887897037351655201138274362849)
def q11EdgeS004G028082F00LogP6 : Rat := ((1173393226210904830190945899428655307560316863141650661161446407586614466980645075096335509986338655348692299270840669390175058837890625 : Rat) / 4582949995243232324754805076589909484994297215812268159461156211397256977361473106110884565183055541569714700533368942706506584790528942380158281281)
theorem q11EdgeS004G028082F00LogH6_exact : hsum (q11EdgeS004G028082F00LogY ^ 2) 6 0 = q11EdgeS004G028082F00LogH6 := by
  have hBridge1 : q11EdgeS004G028082F00LogY = N3.frac (-180213352015) (2018809903537) := rfl
  have hInt2 : (2018809903537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2018809903537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4075593426619071245110369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-180213352015 : Int) * (-180213352015 : Int) * (4075593426619071245110369 : Int) = (32476852244482304560225 : Int) * 2018809903537 * 2018809903537 := rfl
  have hBridge6 : (q11EdgeS004G028082F00LogY * q11EdgeS004G028082F00LogY) = N3.frac (32476852244482304560225) (4075593426619071245110369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082F00LogY ^ 2) = (q11EdgeS004G028082F00LogY * q11EdgeS004G028082F00LogY) := pow_two q11EdgeS004G028082F00LogY
  have hBridge8 : (q11EdgeS004G028082F00LogY ^ 2) = N3.frac (32476852244482304560225) (4075593426619071245110369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G028082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G028082F00LogH5_exact : hsum (q11EdgeS004G028082F00LogY ^ 2) 5 1 = q11EdgeS004G028082F00LogH5 := by
  have hBridge1 : q11EdgeS004G028082F00LogY = N3.frac (-180213352015) (2018809903537) := rfl
  have hInt2 : (2018809903537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2018809903537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4075593426619071245110369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-180213352015 : Int) * (-180213352015 : Int) * (4075593426619071245110369 : Int) = (32476852244482304560225 : Int) * 2018809903537 * 2018809903537 := rfl
  have hBridge6 : (q11EdgeS004G028082F00LogY * q11EdgeS004G028082F00LogY) = N3.frac (32476852244482304560225) (4075593426619071245110369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082F00LogY ^ 2) = (q11EdgeS004G028082F00LogY * q11EdgeS004G028082F00LogY) := pow_two q11EdgeS004G028082F00LogY
  have hBridge8 : (q11EdgeS004G028082F00LogY ^ 2) = N3.frac (32476852244482304560225) (4075593426619071245110369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G028082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4075593426619071245110369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32476852244482304560225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4075593426619071245110369 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G028082F00LogY ^ 2) * q11EdgeS004G028082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G028082F00LogY ^ 2) * q11EdgeS004G028082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G028082F00LogY ^ 2) * q11EdgeS004G028082F00LogH6)) = q11EdgeS004G028082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G028082F00LogY ^ 2) 5 0 q11EdgeS004G028082F00LogH6 q11EdgeS004G028082F00LogH5 q11EdgeS004G028082F00LogH6_exact hBridge32
theorem q11EdgeS004G028082F00LogH4_exact : hsum (q11EdgeS004G028082F00LogY ^ 2) 4 2 = q11EdgeS004G028082F00LogH4 := by
  have hBridge1 : q11EdgeS004G028082F00LogY = N3.frac (-180213352015) (2018809903537) := rfl
  have hInt2 : (2018809903537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2018809903537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4075593426619071245110369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-180213352015 : Int) * (-180213352015 : Int) * (4075593426619071245110369 : Int) = (32476852244482304560225 : Int) * 2018809903537 * 2018809903537 := rfl
  have hBridge6 : (q11EdgeS004G028082F00LogY * q11EdgeS004G028082F00LogY) = N3.frac (32476852244482304560225) (4075593426619071245110369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082F00LogY ^ 2) = (q11EdgeS004G028082F00LogY * q11EdgeS004G028082F00LogY) := pow_two q11EdgeS004G028082F00LogY
  have hBridge8 : (q11EdgeS004G028082F00LogY ^ 2) = N3.frac (32476852244482304560225) (4075593426619071245110369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082F00LogH4 = N3.frac (45123819363010124437256084) (403483749235288053265926531) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G028082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4075593426619071245110369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (44831527692809783696214059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32476852244482304560225 : Int) * (1 : Int) * (44831527692809783696214059 : Int) = (32476852244482304560225 : Int) * 4075593426619071245110369 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G028082F00LogY ^ 2) * q11EdgeS004G028082F00LogH5) = N3.frac (32476852244482304560225) (44831527692809783696214059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (44831527692809783696214059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (403483749235288053265926531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 44831527692809783696214059 + (32476852244482304560225 : Int) * 9) * (403483749235288053265926531 : Int) = (45123819363010124437256084 : Int) * 9 * 44831527692809783696214059 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G028082F00LogY ^ 2) * q11EdgeS004G028082F00LogH5)) = N3.frac (45123819363010124437256084) (403483749235288053265926531) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (403483749235288053265926531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (403483749235288053265926531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (45123819363010124437256084 : Int) * 403483749235288053265926531 = (45123819363010124437256084 : Int) * 403483749235288053265926531 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G028082F00LogY ^ 2) * q11EdgeS004G028082F00LogH5)) = q11EdgeS004G028082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G028082F00LogY ^ 2) 4 1 q11EdgeS004G028082F00LogH5 q11EdgeS004G028082F00LogH4 q11EdgeS004G028082F00LogH5_exact hBridge32
theorem q11EdgeS004G028082F00LogH3_exact : hsum (q11EdgeS004G028082F00LogY ^ 2) 3 3 = q11EdgeS004G028082F00LogH3 := by
  have hBridge1 : q11EdgeS004G028082F00LogY = N3.frac (-180213352015) (2018809903537) := rfl
  have hInt2 : (2018809903537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2018809903537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4075593426619071245110369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-180213352015 : Int) * (-180213352015 : Int) * (4075593426619071245110369 : Int) = (32476852244482304560225 : Int) * 2018809903537 * 2018809903537 := rfl
  have hBridge6 : (q11EdgeS004G028082F00LogY * q11EdgeS004G028082F00LogY) = N3.frac (32476852244482304560225) (4075593426619071245110369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082F00LogY ^ 2) = (q11EdgeS004G028082F00LogY * q11EdgeS004G028082F00LogY) := pow_two q11EdgeS004G028082F00LogY
  have hBridge8 : (q11EdgeS004G028082F00LogY ^ 2) = N3.frac (32476852244482304560225) (4075593426619071245110369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082F00LogH3 = N3.frac (236384867632867432881112321359542438213714774273177) (1644435716130957704127837670530898166775608140299939) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G028082F00LogH4 = N3.frac (45123819363010124437256084) (403483749235288053265926531) := rfl
  have hInt19 : (4075593426619071245110369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (403483749235288053265926531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1644435716130957704127837670530898166775608140299939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32476852244482304560225 : Int) * (45123819363010124437256084 : Int) * (1644435716130957704127837670530898166775608140299939 : Int) = (1465479614159189434278368426556985817199325658900 : Int) * 4075593426619071245110369 * 403483749235288053265926531 := rfl
  have hBridge23 : ((q11EdgeS004G028082F00LogY ^ 2) * q11EdgeS004G028082F00LogH4) = N3.frac (1465479614159189434278368426556985817199325658900) (1644435716130957704127837670530898166775608140299939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1644435716130957704127837670530898166775608140299939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1644435716130957704127837670530898166775608140299939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1644435716130957704127837670530898166775608140299939 + (1465479614159189434278368426556985817199325658900 : Int) * 7) * (1644435716130957704127837670530898166775608140299939 : Int) = (236384867632867432881112321359542438213714774273177 : Int) * 7 * 1644435716130957704127837670530898166775608140299939 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G028082F00LogY ^ 2) * q11EdgeS004G028082F00LogH4)) = N3.frac (236384867632867432881112321359542438213714774273177) (1644435716130957704127837670530898166775608140299939) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1644435716130957704127837670530898166775608140299939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1644435716130957704127837670530898166775608140299939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (236384867632867432881112321359542438213714774273177 : Int) * 1644435716130957704127837670530898166775608140299939 = (236384867632867432881112321359542438213714774273177 : Int) * 1644435716130957704127837670530898166775608140299939 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G028082F00LogY ^ 2) * q11EdgeS004G028082F00LogH4)) = q11EdgeS004G028082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G028082F00LogY ^ 2) 3 2 q11EdgeS004G028082F00LogH4 q11EdgeS004G028082F00LogH3 q11EdgeS004G028082F00LogH4_exact hBridge32
theorem q11EdgeS004G028082F00LogH2_exact : hsum (q11EdgeS004G028082F00LogY ^ 2) 2 4 = q11EdgeS004G028082F00LogH2 := by
  have hBridge1 : q11EdgeS004G028082F00LogY = N3.frac (-180213352015) (2018809903537) := rfl
  have hInt2 : (2018809903537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2018809903537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4075593426619071245110369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-180213352015 : Int) * (-180213352015 : Int) * (4075593426619071245110369 : Int) = (32476852244482304560225 : Int) * 2018809903537 * 2018809903537 := rfl
  have hBridge6 : (q11EdgeS004G028082F00LogY * q11EdgeS004G028082F00LogY) = N3.frac (32476852244482304560225) (4075593426619071245110369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082F00LogY ^ 2) = (q11EdgeS004G028082F00LogY * q11EdgeS004G028082F00LogY) := pow_two q11EdgeS004G028082F00LogY
  have hBridge8 : (q11EdgeS004G028082F00LogY ^ 2) = N3.frac (32476852244482304560225) (4075593426619071245110369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082F00LogH2 = N3.frac (6740436577255676956093356503316968047827350693732333482718631993875811891616) (33510256975804781201583107840506511375432342043456675617087445024954094837455) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G028082F00LogH3 = N3.frac (236384867632867432881112321359542438213714774273177) (1644435716130957704127837670530898166775608140299939) := rfl
  have hInt19 : (4075593426619071245110369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1644435716130957704127837670530898166775608140299939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6702051395160956240316621568101302275086468408691335123417489004990818967491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32476852244482304560225 : Int) * (236384867632867432881112321359542438213714774273177 : Int) * (6702051395160956240316621568101302275086468408691335123417489004990818967491 : Int) = (7677036418944143155346987043133154548176457008199671860228597776998584825 : Int) * 4075593426619071245110369 * 1644435716130957704127837670530898166775608140299939 := rfl
  have hBridge23 : ((q11EdgeS004G028082F00LogY ^ 2) * q11EdgeS004G028082F00LogH3) = N3.frac (7677036418944143155346987043133154548176457008199671860228597776998584825) (6702051395160956240316621568101302275086468408691335123417489004990818967491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6702051395160956240316621568101302275086468408691335123417489004990818967491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (33510256975804781201583107840506511375432342043456675617087445024954094837455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6702051395160956240316621568101302275086468408691335123417489004990818967491 + (7677036418944143155346987043133154548176457008199671860228597776998584825 : Int) * 5) * (33510256975804781201583107840506511375432342043456675617087445024954094837455 : Int) = (6740436577255676956093356503316968047827350693732333482718631993875811891616 : Int) * 5 * 6702051395160956240316621568101302275086468408691335123417489004990818967491 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G028082F00LogY ^ 2) * q11EdgeS004G028082F00LogH3)) = N3.frac (6740436577255676956093356503316968047827350693732333482718631993875811891616) (33510256975804781201583107840506511375432342043456675617087445024954094837455) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (33510256975804781201583107840506511375432342043456675617087445024954094837455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (33510256975804781201583107840506511375432342043456675617087445024954094837455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6740436577255676956093356503316968047827350693732333482718631993875811891616 : Int) * 33510256975804781201583107840506511375432342043456675617087445024954094837455 = (6740436577255676956093356503316968047827350693732333482718631993875811891616 : Int) * 33510256975804781201583107840506511375432342043456675617087445024954094837455 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G028082F00LogY ^ 2) * q11EdgeS004G028082F00LogH3)) = q11EdgeS004G028082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G028082F00LogY ^ 2) 2 3 q11EdgeS004G028082F00LogH3 q11EdgeS004G028082F00LogH2 q11EdgeS004G028082F00LogH3_exact hBridge32
theorem q11EdgeS004G028082F00LogH1_exact : hsum (q11EdgeS004G028082F00LogY ^ 2) 1 5 = q11EdgeS004G028082F00LogH1 := by
  have hBridge1 : q11EdgeS004G028082F00LogY = N3.frac (-180213352015) (2018809903537) := rfl
  have hInt2 : (2018809903537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2018809903537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4075593426619071245110369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-180213352015 : Int) * (-180213352015 : Int) * (4075593426619071245110369 : Int) = (32476852244482304560225 : Int) * 2018809903537 * 2018809903537 := rfl
  have hBridge6 : (q11EdgeS004G028082F00LogY * q11EdgeS004G028082F00LogY) = N3.frac (32476852244482304560225) (4075593426619071245110369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082F00LogY ^ 2) = (q11EdgeS004G028082F00LogY * q11EdgeS004G028082F00LogY) := pow_two q11EdgeS004G028082F00LogY
  have hBridge8 : (q11EdgeS004G028082F00LogY ^ 2) = N3.frac (32476852244482304560225) (4075593426619071245110369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082F00LogH1 = N3.frac (9148727169550290253263830779294429835368308525355404662170647181935369139490277395857490801021586113) (27314836610981168766904077886999328542027084919427971803383948929533010513592369669932099594918014179) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G028082F00LogH2 = N3.frac (6740436577255676956093356503316968047827350693732333482718631993875811891616) (33510256975804781201583107840506511375432342043456675617087445024954094837455) := rfl
  have hInt19 : (4075593426619071245110369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (33510256975804781201583107840506511375432342043456675617087445024954094837455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (27314836610981168766904077886999328542027084919427971803383948929533010513592369669932099594918014179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32476852244482304560225 : Int) * (6740436577255676956093356503316968047827350693732333482718631993875811891616 : Int) * (27314836610981168766904077886999328542027084919427971803383948929533010513592369669932099594918014179 : Int) = (43781632556567330962471483627986988025946885546080727709330872091032301626154172546790936048914720 : Int) * 4075593426619071245110369 * 33510256975804781201583107840506511375432342043456675617087445024954094837455 := rfl
  have hBridge23 : ((q11EdgeS004G028082F00LogY ^ 2) * q11EdgeS004G028082F00LogH2) = N3.frac (43781632556567330962471483627986988025946885546080727709330872091032301626154172546790936048914720) (27314836610981168766904077886999328542027084919427971803383948929533010513592369669932099594918014179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (27314836610981168766904077886999328542027084919427971803383948929533010513592369669932099594918014179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (27314836610981168766904077886999328542027084919427971803383948929533010513592369669932099594918014179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 27314836610981168766904077886999328542027084919427971803383948929533010513592369669932099594918014179 + (43781632556567330962471483627986988025946885546080727709330872091032301626154172546790936048914720 : Int) * 3) * (27314836610981168766904077886999328542027084919427971803383948929533010513592369669932099594918014179 : Int) = (9148727169550290253263830779294429835368308525355404662170647181935369139490277395857490801021586113 : Int) * 3 * 27314836610981168766904077886999328542027084919427971803383948929533010513592369669932099594918014179 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G028082F00LogY ^ 2) * q11EdgeS004G028082F00LogH2)) = N3.frac (9148727169550290253263830779294429835368308525355404662170647181935369139490277395857490801021586113) (27314836610981168766904077886999328542027084919427971803383948929533010513592369669932099594918014179) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (27314836610981168766904077886999328542027084919427971803383948929533010513592369669932099594918014179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (27314836610981168766904077886999328542027084919427971803383948929533010513592369669932099594918014179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9148727169550290253263830779294429835368308525355404662170647181935369139490277395857490801021586113 : Int) * 27314836610981168766904077886999328542027084919427971803383948929533010513592369669932099594918014179 = (9148727169550290253263830779294429835368308525355404662170647181935369139490277395857490801021586113 : Int) * 27314836610981168766904077886999328542027084919427971803383948929533010513592369669932099594918014179 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G028082F00LogY ^ 2) * q11EdgeS004G028082F00LogH2)) = q11EdgeS004G028082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G028082F00LogY ^ 2) 1 4 q11EdgeS004G028082F00LogH2 q11EdgeS004G028082F00LogH1 q11EdgeS004G028082F00LogH2_exact hBridge32
theorem q11EdgeS004G028082F00LogH0_exact : hsum (q11EdgeS004G028082F00LogY ^ 2) 0 6 = q11EdgeS004G028082F00LogH0 := by
  have hBridge1 : q11EdgeS004G028082F00LogY = N3.frac (-180213352015) (2018809903537) := rfl
  have hInt2 : (2018809903537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2018809903537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4075593426619071245110369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-180213352015 : Int) * (-180213352015 : Int) * (4075593426619071245110369 : Int) = (32476852244482304560225 : Int) * 2018809903537 * 2018809903537 := rfl
  have hBridge6 : (q11EdgeS004G028082F00LogY * q11EdgeS004G028082F00LogY) = N3.frac (32476852244482304560225) (4075593426619071245110369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082F00LogY ^ 2) = (q11EdgeS004G028082F00LogY * q11EdgeS004G028082F00LogY) := pow_two q11EdgeS004G028082F00LogY
  have hBridge8 : (q11EdgeS004G028082F00LogY ^ 2) = N3.frac (32476852244482304560225) (4075593426619071245110369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082F00LogH0 = N3.frac (111621290401399366332253881463566423269126220038867065175025341840291602294159856755425433248210341368481795851555651594077476) (111324168540888800746937190230846237181015831818551352739030973338742617195976046617188401526864901806697813864912689161922051) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G028082F00LogH1 = N3.frac (9148727169550290253263830779294429835368308525355404662170647181935369139490277395857490801021586113) (27314836610981168766904077886999328542027084919427971803383948929533010513592369669932099594918014179) := rfl
  have hInt19 : (4075593426619071245110369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (27314836610981168766904077886999328542027084919427971803383948929533010513592369669932099594918014179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (111324168540888800746937190230846237181015831818551352739030973338742617195976046617188401526864901806697813864912689161922051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32476852244482304560225 : Int) * (9148727169550290253263830779294429835368308525355404662170647181935369139490277395857490801021586113 : Int) * (111324168540888800746937190230846237181015831818551352739030973338742617195976046617188401526864901806697813864912689161922051 : Int) = (297121860510565585316691232720186088110388220315712435994368501548985098183810138237031721345439561783981986642962432155425 : Int) * 4075593426619071245110369 * 27314836610981168766904077886999328542027084919427971803383948929533010513592369669932099594918014179 := rfl
  have hBridge23 : ((q11EdgeS004G028082F00LogY ^ 2) * q11EdgeS004G028082F00LogH1) = N3.frac (297121860510565585316691232720186088110388220315712435994368501548985098183810138237031721345439561783981986642962432155425) (111324168540888800746937190230846237181015831818551352739030973338742617195976046617188401526864901806697813864912689161922051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (111324168540888800746937190230846237181015831818551352739030973338742617195976046617188401526864901806697813864912689161922051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (111324168540888800746937190230846237181015831818551352739030973338742617195976046617188401526864901806697813864912689161922051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 111324168540888800746937190230846237181015831818551352739030973338742617195976046617188401526864901806697813864912689161922051 + (297121860510565585316691232720186088110388220315712435994368501548985098183810138237031721345439561783981986642962432155425 : Int) * 1) * (111324168540888800746937190230846237181015831818551352739030973338742617195976046617188401526864901806697813864912689161922051 : Int) = (111621290401399366332253881463566423269126220038867065175025341840291602294159856755425433248210341368481795851555651594077476 : Int) * 1 * 111324168540888800746937190230846237181015831818551352739030973338742617195976046617188401526864901806697813864912689161922051 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G028082F00LogY ^ 2) * q11EdgeS004G028082F00LogH1)) = N3.frac (111621290401399366332253881463566423269126220038867065175025341840291602294159856755425433248210341368481795851555651594077476) (111324168540888800746937190230846237181015831818551352739030973338742617195976046617188401526864901806697813864912689161922051) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (111324168540888800746937190230846237181015831818551352739030973338742617195976046617188401526864901806697813864912689161922051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (111324168540888800746937190230846237181015831818551352739030973338742617195976046617188401526864901806697813864912689161922051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (111621290401399366332253881463566423269126220038867065175025341840291602294159856755425433248210341368481795851555651594077476 : Int) * 111324168540888800746937190230846237181015831818551352739030973338742617195976046617188401526864901806697813864912689161922051 = (111621290401399366332253881463566423269126220038867065175025341840291602294159856755425433248210341368481795851555651594077476 : Int) * 111324168540888800746937190230846237181015831818551352739030973338742617195976046617188401526864901806697813864912689161922051 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G028082F00LogY ^ 2) * q11EdgeS004G028082F00LogH1)) = q11EdgeS004G028082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G028082F00LogY ^ 2) 0 5 q11EdgeS004G028082F00LogH1 q11EdgeS004G028082F00LogH0 q11EdgeS004G028082F00LogH1_exact hBridge32
theorem q11EdgeS004G028082F00LogP0_exact : (q11EdgeS004G028082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G028082F00LogP0 := by
  have hBridge1 : q11EdgeS004G028082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G028082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G028082F00LogP1_exact : (q11EdgeS004G028082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G028082F00LogP1 := by
  have hBridge1 : q11EdgeS004G028082F00LogP1 = N3.frac (32476852244482304560225) (4075593426619071245110369) := rfl
  have hBridge2 : q11EdgeS004G028082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G028082F00LogY = N3.frac (-180213352015) (2018809903537) := rfl
  have hInt4 : (2018809903537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2018809903537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4075593426619071245110369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-180213352015 : Int) * (-180213352015 : Int) * (4075593426619071245110369 : Int) = (32476852244482304560225 : Int) * 2018809903537 * 2018809903537 := rfl
  have hBridge8 : (q11EdgeS004G028082F00LogY * q11EdgeS004G028082F00LogY) = N3.frac (32476852244482304560225) (4075593426619071245110369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082F00LogY ^ 2) = (q11EdgeS004G028082F00LogY * q11EdgeS004G028082F00LogY) := pow_two q11EdgeS004G028082F00LogY
  have hBridge10 : (q11EdgeS004G028082F00LogY ^ 2) = N3.frac (32476852244482304560225) (4075593426619071245110369) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4075593426619071245110369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4075593426619071245110369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (32476852244482304560225 : Int) * (4075593426619071245110369 : Int) = (32476852244482304560225 : Int) * 1 * 4075593426619071245110369 := rfl
  have hBridge15 : (q11EdgeS004G028082F00LogP0 * (q11EdgeS004G028082F00LogY ^ 2)) = N3.frac (32476852244482304560225) (4075593426619071245110369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4075593426619071245110369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4075593426619071245110369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (32476852244482304560225 : Int) * 4075593426619071245110369 = (32476852244482304560225 : Int) * 4075593426619071245110369 := rfl
  have hBridge19 : (q11EdgeS004G028082F00LogP0 * (q11EdgeS004G028082F00LogY ^ 2)) = q11EdgeS004G028082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082F00LogY ^ 2) 0 q11EdgeS004G028082F00LogP0 q11EdgeS004G028082F00LogP1 q11EdgeS004G028082F00LogP0_exact hBridge19
theorem q11EdgeS004G028082F00LogP2_exact : (q11EdgeS004G028082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G028082F00LogP2 := by
  have hBridge1 : q11EdgeS004G028082F00LogP2 = N3.frac (1054745931709935303414302066478613830652050625) (16610461779100582869978158288190890573490991316161) := rfl
  have hBridge2 : q11EdgeS004G028082F00LogP1 = N3.frac (32476852244482304560225) (4075593426619071245110369) := rfl
  have hBridge3 : q11EdgeS004G028082F00LogY = N3.frac (-180213352015) (2018809903537) := rfl
  have hInt4 : (2018809903537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2018809903537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4075593426619071245110369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-180213352015 : Int) * (-180213352015 : Int) * (4075593426619071245110369 : Int) = (32476852244482304560225 : Int) * 2018809903537 * 2018809903537 := rfl
  have hBridge8 : (q11EdgeS004G028082F00LogY * q11EdgeS004G028082F00LogY) = N3.frac (32476852244482304560225) (4075593426619071245110369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082F00LogY ^ 2) = (q11EdgeS004G028082F00LogY * q11EdgeS004G028082F00LogY) := pow_two q11EdgeS004G028082F00LogY
  have hBridge10 : (q11EdgeS004G028082F00LogY ^ 2) = N3.frac (32476852244482304560225) (4075593426619071245110369) := hBridge9.trans hBridge8
  have hInt11 : (4075593426619071245110369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4075593426619071245110369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16610461779100582869978158288190890573490991316161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32476852244482304560225 : Int) * (32476852244482304560225 : Int) * (16610461779100582869978158288190890573490991316161 : Int) = (1054745931709935303414302066478613830652050625 : Int) * 4075593426619071245110369 * 4075593426619071245110369 := rfl
  have hBridge15 : (q11EdgeS004G028082F00LogP1 * (q11EdgeS004G028082F00LogY ^ 2)) = N3.frac (1054745931709935303414302066478613830652050625) (16610461779100582869978158288190890573490991316161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (16610461779100582869978158288190890573490991316161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (16610461779100582869978158288190890573490991316161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1054745931709935303414302066478613830652050625 : Int) * 16610461779100582869978158288190890573490991316161 = (1054745931709935303414302066478613830652050625 : Int) * 16610461779100582869978158288190890573490991316161 := rfl
  have hBridge19 : (q11EdgeS004G028082F00LogP1 * (q11EdgeS004G028082F00LogY ^ 2)) = q11EdgeS004G028082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082F00LogY ^ 2) 1 q11EdgeS004G028082F00LogP1 q11EdgeS004G028082F00LogP2 q11EdgeS004G028082F00LogP1_exact hBridge19
theorem q11EdgeS004G028082F00LogP3_exact : (q11EdgeS004G028082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G028082F00LogP3 := by
  have hBridge1 : q11EdgeS004G028082F00LogP3 = N3.frac (34254827779612391888528065158186243663169762881693092401685061390625) (67697488840009658993097187556578810859459276855468031549671606111018373409) := rfl
  have hBridge2 : q11EdgeS004G028082F00LogP2 = N3.frac (1054745931709935303414302066478613830652050625) (16610461779100582869978158288190890573490991316161) := rfl
  have hBridge3 : q11EdgeS004G028082F00LogY = N3.frac (-180213352015) (2018809903537) := rfl
  have hInt4 : (2018809903537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2018809903537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4075593426619071245110369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-180213352015 : Int) * (-180213352015 : Int) * (4075593426619071245110369 : Int) = (32476852244482304560225 : Int) * 2018809903537 * 2018809903537 := rfl
  have hBridge8 : (q11EdgeS004G028082F00LogY * q11EdgeS004G028082F00LogY) = N3.frac (32476852244482304560225) (4075593426619071245110369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082F00LogY ^ 2) = (q11EdgeS004G028082F00LogY * q11EdgeS004G028082F00LogY) := pow_two q11EdgeS004G028082F00LogY
  have hBridge10 : (q11EdgeS004G028082F00LogY ^ 2) = N3.frac (32476852244482304560225) (4075593426619071245110369) := hBridge9.trans hBridge8
  have hInt11 : (16610461779100582869978158288190890573490991316161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4075593426619071245110369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (67697488840009658993097187556578810859459276855468031549671606111018373409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1054745931709935303414302066478613830652050625 : Int) * (32476852244482304560225 : Int) * (67697488840009658993097187556578810859459276855468031549671606111018373409 : Int) = (34254827779612391888528065158186243663169762881693092401685061390625 : Int) * 16610461779100582869978158288190890573490991316161 * 4075593426619071245110369 := rfl
  have hBridge15 : (q11EdgeS004G028082F00LogP2 * (q11EdgeS004G028082F00LogY ^ 2)) = N3.frac (34254827779612391888528065158186243663169762881693092401685061390625) (67697488840009658993097187556578810859459276855468031549671606111018373409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (67697488840009658993097187556578810859459276855468031549671606111018373409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (67697488840009658993097187556578810859459276855468031549671606111018373409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34254827779612391888528065158186243663169762881693092401685061390625 : Int) * 67697488840009658993097187556578810859459276855468031549671606111018373409 = (34254827779612391888528065158186243663169762881693092401685061390625 : Int) * 67697488840009658993097187556578810859459276855468031549671606111018373409 := rfl
  have hBridge19 : (q11EdgeS004G028082F00LogP2 * (q11EdgeS004G028082F00LogY ^ 2)) = q11EdgeS004G028082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082F00LogY ^ 2) 2 q11EdgeS004G028082F00LogP2 q11EdgeS004G028082F00LogP3 q11EdgeS004G028082F00LogP2_exact hBridge19
theorem q11EdgeS004G028082F00LogP4_exact : (q11EdgeS004G028082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G028082F00LogP4 := by
  have hBridge1 : q11EdgeS004G028082F00LogP4 = N3.frac (1112488980458659506602979158680376008170834855105872000001137351039612294395457517562890625) (275907440514961300675798766535346752949768534539676482862464130601343540541337067373051511059777921) := rfl
  have hBridge2 : q11EdgeS004G028082F00LogP3 = N3.frac (34254827779612391888528065158186243663169762881693092401685061390625) (67697488840009658993097187556578810859459276855468031549671606111018373409) := rfl
  have hBridge3 : q11EdgeS004G028082F00LogY = N3.frac (-180213352015) (2018809903537) := rfl
  have hInt4 : (2018809903537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2018809903537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4075593426619071245110369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-180213352015 : Int) * (-180213352015 : Int) * (4075593426619071245110369 : Int) = (32476852244482304560225 : Int) * 2018809903537 * 2018809903537 := rfl
  have hBridge8 : (q11EdgeS004G028082F00LogY * q11EdgeS004G028082F00LogY) = N3.frac (32476852244482304560225) (4075593426619071245110369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082F00LogY ^ 2) = (q11EdgeS004G028082F00LogY * q11EdgeS004G028082F00LogY) := pow_two q11EdgeS004G028082F00LogY
  have hBridge10 : (q11EdgeS004G028082F00LogY ^ 2) = N3.frac (32476852244482304560225) (4075593426619071245110369) := hBridge9.trans hBridge8
  have hInt11 : (67697488840009658993097187556578810859459276855468031549671606111018373409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4075593426619071245110369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (275907440514961300675798766535346752949768534539676482862464130601343540541337067373051511059777921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34254827779612391888528065158186243663169762881693092401685061390625 : Int) * (32476852244482304560225 : Int) * (275907440514961300675798766535346752949768534539676482862464130601343540541337067373051511059777921 : Int) = (1112488980458659506602979158680376008170834855105872000001137351039612294395457517562890625 : Int) * 67697488840009658993097187556578810859459276855468031549671606111018373409 * 4075593426619071245110369 := rfl
  have hBridge15 : (q11EdgeS004G028082F00LogP3 * (q11EdgeS004G028082F00LogY ^ 2)) = N3.frac (1112488980458659506602979158680376008170834855105872000001137351039612294395457517562890625) (275907440514961300675798766535346752949768534539676482862464130601343540541337067373051511059777921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (275907440514961300675798766535346752949768534539676482862464130601343540541337067373051511059777921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (275907440514961300675798766535346752949768534539676482862464130601343540541337067373051511059777921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1112488980458659506602979158680376008170834855105872000001137351039612294395457517562890625 : Int) * 275907440514961300675798766535346752949768534539676482862464130601343540541337067373051511059777921 = (1112488980458659506602979158680376008170834855105872000001137351039612294395457517562890625 : Int) * 275907440514961300675798766535346752949768534539676482862464130601343540541337067373051511059777921 := rfl
  have hBridge19 : (q11EdgeS004G028082F00LogP3 * (q11EdgeS004G028082F00LogY ^ 2)) = q11EdgeS004G028082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082F00LogY ^ 2) 3 q11EdgeS004G028082F00LogP3 q11EdgeS004G028082F00LogP4 q11EdgeS004G028082F00LogP3_exact hBridge19
theorem q11EdgeS004G028082F00LogP5_exact : (q11EdgeS004G028082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G028082F00LogP5 := by
  have hBridge1 : q11EdgeS004G028082F00LogP5 = N3.frac (36130140241970646654726168898799166986528919541357029432276644772438738025720084756871938175903652676670400390625) (1124486550918068694413506972028749870515311432510619724636676498371137547434101480981701025523887897037351655201138274362849) := rfl
  have hBridge2 : q11EdgeS004G028082F00LogP4 = N3.frac (1112488980458659506602979158680376008170834855105872000001137351039612294395457517562890625) (275907440514961300675798766535346752949768534539676482862464130601343540541337067373051511059777921) := rfl
  have hBridge3 : q11EdgeS004G028082F00LogY = N3.frac (-180213352015) (2018809903537) := rfl
  have hInt4 : (2018809903537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2018809903537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4075593426619071245110369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-180213352015 : Int) * (-180213352015 : Int) * (4075593426619071245110369 : Int) = (32476852244482304560225 : Int) * 2018809903537 * 2018809903537 := rfl
  have hBridge8 : (q11EdgeS004G028082F00LogY * q11EdgeS004G028082F00LogY) = N3.frac (32476852244482304560225) (4075593426619071245110369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082F00LogY ^ 2) = (q11EdgeS004G028082F00LogY * q11EdgeS004G028082F00LogY) := pow_two q11EdgeS004G028082F00LogY
  have hBridge10 : (q11EdgeS004G028082F00LogY ^ 2) = N3.frac (32476852244482304560225) (4075593426619071245110369) := hBridge9.trans hBridge8
  have hInt11 : (275907440514961300675798766535346752949768534539676482862464130601343540541337067373051511059777921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4075593426619071245110369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1124486550918068694413506972028749870515311432510619724636676498371137547434101480981701025523887897037351655201138274362849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1112488980458659506602979158680376008170834855105872000001137351039612294395457517562890625 : Int) * (32476852244482304560225 : Int) * (1124486550918068694413506972028749870515311432510619724636676498371137547434101480981701025523887897037351655201138274362849 : Int) = (36130140241970646654726168898799166986528919541357029432276644772438738025720084756871938175903652676670400390625 : Int) * 275907440514961300675798766535346752949768534539676482862464130601343540541337067373051511059777921 * 4075593426619071245110369 := rfl
  have hBridge15 : (q11EdgeS004G028082F00LogP4 * (q11EdgeS004G028082F00LogY ^ 2)) = N3.frac (36130140241970646654726168898799166986528919541357029432276644772438738025720084756871938175903652676670400390625) (1124486550918068694413506972028749870515311432510619724636676498371137547434101480981701025523887897037351655201138274362849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1124486550918068694413506972028749870515311432510619724636676498371137547434101480981701025523887897037351655201138274362849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1124486550918068694413506972028749870515311432510619724636676498371137547434101480981701025523887897037351655201138274362849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (36130140241970646654726168898799166986528919541357029432276644772438738025720084756871938175903652676670400390625 : Int) * 1124486550918068694413506972028749870515311432510619724636676498371137547434101480981701025523887897037351655201138274362849 = (36130140241970646654726168898799166986528919541357029432276644772438738025720084756871938175903652676670400390625 : Int) * 1124486550918068694413506972028749870515311432510619724636676498371137547434101480981701025523887897037351655201138274362849 := rfl
  have hBridge19 : (q11EdgeS004G028082F00LogP4 * (q11EdgeS004G028082F00LogY ^ 2)) = q11EdgeS004G028082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082F00LogY ^ 2) 4 q11EdgeS004G028082F00LogP4 q11EdgeS004G028082F00LogP5 q11EdgeS004G028082F00LogP4_exact hBridge19
theorem q11EdgeS004G028082F00LogP6_exact : (q11EdgeS004G028082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G028082F00LogP6 := by
  have hBridge1 : q11EdgeS004G028082F00LogP6 = N3.frac (1173393226210904830190945899428655307560316863141650661161446407586614466980645075096335509986338655348692299270840669390175058837890625) (4582949995243232324754805076589909484994297215812268159461156211397256977361473106110884565183055541569714700533368942706506584790528942380158281281) := rfl
  have hBridge2 : q11EdgeS004G028082F00LogP5 = N3.frac (36130140241970646654726168898799166986528919541357029432276644772438738025720084756871938175903652676670400390625) (1124486550918068694413506972028749870515311432510619724636676498371137547434101480981701025523887897037351655201138274362849) := rfl
  have hBridge3 : q11EdgeS004G028082F00LogY = N3.frac (-180213352015) (2018809903537) := rfl
  have hInt4 : (2018809903537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2018809903537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4075593426619071245110369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-180213352015 : Int) * (-180213352015 : Int) * (4075593426619071245110369 : Int) = (32476852244482304560225 : Int) * 2018809903537 * 2018809903537 := rfl
  have hBridge8 : (q11EdgeS004G028082F00LogY * q11EdgeS004G028082F00LogY) = N3.frac (32476852244482304560225) (4075593426619071245110369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082F00LogY ^ 2) = (q11EdgeS004G028082F00LogY * q11EdgeS004G028082F00LogY) := pow_two q11EdgeS004G028082F00LogY
  have hBridge10 : (q11EdgeS004G028082F00LogY ^ 2) = N3.frac (32476852244482304560225) (4075593426619071245110369) := hBridge9.trans hBridge8
  have hInt11 : (1124486550918068694413506972028749870515311432510619724636676498371137547434101480981701025523887897037351655201138274362849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4075593426619071245110369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4582949995243232324754805076589909484994297215812268159461156211397256977361473106110884565183055541569714700533368942706506584790528942380158281281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (36130140241970646654726168898799166986528919541357029432276644772438738025720084756871938175903652676670400390625 : Int) * (32476852244482304560225 : Int) * (4582949995243232324754805076589909484994297215812268159461156211397256977361473106110884565183055541569714700533368942706506584790528942380158281281 : Int) = (1173393226210904830190945899428655307560316863141650661161446407586614466980645075096335509986338655348692299270840669390175058837890625 : Int) * 1124486550918068694413506972028749870515311432510619724636676498371137547434101480981701025523887897037351655201138274362849 * 4075593426619071245110369 := rfl
  have hBridge15 : (q11EdgeS004G028082F00LogP5 * (q11EdgeS004G028082F00LogY ^ 2)) = N3.frac (1173393226210904830190945899428655307560316863141650661161446407586614466980645075096335509986338655348692299270840669390175058837890625) (4582949995243232324754805076589909484994297215812268159461156211397256977361473106110884565183055541569714700533368942706506584790528942380158281281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4582949995243232324754805076589909484994297215812268159461156211397256977361473106110884565183055541569714700533368942706506584790528942380158281281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4582949995243232324754805076589909484994297215812268159461156211397256977361473106110884565183055541569714700533368942706506584790528942380158281281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1173393226210904830190945899428655307560316863141650661161446407586614466980645075096335509986338655348692299270840669390175058837890625 : Int) * 4582949995243232324754805076589909484994297215812268159461156211397256977361473106110884565183055541569714700533368942706506584790528942380158281281 = (1173393226210904830190945899428655307560316863141650661161446407586614466980645075096335509986338655348692299270840669390175058837890625 : Int) * 4582949995243232324754805076589909484994297215812268159461156211397256977361473106110884565183055541569714700533368942706506584790528942380158281281 := rfl
  have hBridge19 : (q11EdgeS004G028082F00LogP5 * (q11EdgeS004G028082F00LogY ^ 2)) = q11EdgeS004G028082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082F00LogY ^ 2) 5 q11EdgeS004G028082F00LogP5 q11EdgeS004G028082F00LogP6 q11EdgeS004G028082F00LogP5_exact hBridge19
def q11EdgeS004G028082F00LogPositive : QI := ⟨((2089545753033 : Rat) / 1099511627776), ((522386438259 : Rat) / 274877906944)⟩
theorem q11EdgeS004G028082F00LogPositive_exact : logPos q11EdgeS004G028082F00LogArgument q11EdgeS004G028082F00LogK = q11EdgeS004G028082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G028082F00LogArgument q11EdgeS004G028082F00LogK q11EdgeS004G028082F00LogDown q11EdgeS004G028082F00LogUp q11EdgeS004G028082F00LogY q11EdgeS004G028082F00LogH0 q11EdgeS004G028082F00LogP6 q11EdgeS004G028082F00LogPositive
    q11EdgeS004G028082F00LogDown_exact q11EdgeS004G028082F00LogUp_exact q11EdgeS004G028082F00LogY_exact q11EdgeS004G028082F00LogH0_exact q11EdgeS004G028082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G028082F00LogDown = N3.frac (919298275761) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G028082F00LogUp = N3.frac (459649137881) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G028082F00LogY = N3.frac (-180213352015) (2018809903537) := rfl
  have hBridge7 : q11EdgeS004G028082F00LogH0 = N3.frac (111621290401399366332253881463566423269126220038867065175025341840291602294159856755425433248210341368481795851555651594077476) (111324168540888800746937190230846237181015831818551352739030973338742617195976046617188401526864901806697813864912689161922051) := rfl
  have hBridge8 : q11EdgeS004G028082F00LogP6 = N3.frac (1173393226210904830190945899428655307560316863141650661161446407586614466980645075096335509986338655348692299270840669390175058837890625) (4582949995243232324754805076589909484994297215812268159461156211397256977361473106110884565183055541569714700533368942706506584790528942380158281281) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (919298275761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 919298275760 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G028082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2018809903537 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2018809903536 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-180213352015 : Int) * 1 < (0 : Int) * 2018809903537 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 180213352014 rfl
  have hBridge16 : q11EdgeS004G028082F00LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G028082F00LogY) = N3.frac (180213352015) (2018809903537) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-180213352015) (2018809903537))
  have hInt18 : (2018809903537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (111324168540888800746937190230846237181015831818551352739030973338742617195976046617188401526864901806697813864912689161922051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (224742333953368449876167882558132510845285994241279471710163980020842201846279320095808732052605355930410590629133167155907121152823194387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-180213352015 : Int) * (111621290401399366332253881463566423269126220038867065175025341840291602294159856755425433248210341368481795851555651594077476 : Int) * (224742333953368449876167882558132510845285994241279471710163980020842201846279320095808732052605355930410590629133167155907121152823194387 : Int) = (-20115646899475924653432408188543779233933530573330697398176789515610178434485811844147459363043615117801526701915765326086180071570714140 : Int) * 2018809903537 * 111324168540888800746937190230846237181015831818551352739030973338742617195976046617188401526864901806697813864912689161922051 := rfl
  have hBridge22 : (q11EdgeS004G028082F00LogY * q11EdgeS004G028082F00LogH0) = N3.frac (-20115646899475924653432408188543779233933530573330697398176789515610178434485811844147459363043615117801526701915765326086180071570714140) (224742333953368449876167882558132510845285994241279471710163980020842201846279320095808732052605355930410590629133167155907121152823194387) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (224742333953368449876167882558132510845285994241279471710163980020842201846279320095808732052605355930410590629133167155907121152823194387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (224742333953368449876167882558132510845285994241279471710163980020842201846279320095808732052605355930410590629133167155907121152823194387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-20115646899475924653432408188543779233933530573330697398176789515610178434485811844147459363043615117801526701915765326086180071570714140 : Int) * (224742333953368449876167882558132510845285994241279471710163980020842201846279320095808732052605355930410590629133167155907121152823194387 : Int) = (-40231293798951849306864816377087558467867061146661394796353579031220356868971623688294918726087230235603053403831530652172360143141428280 : Int) * 1 * 224742333953368449876167882558132510845285994241279471710163980020842201846279320095808732052605355930410590629133167155907121152823194387 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G028082F00LogY * q11EdgeS004G028082F00LogH0)) = N3.frac (-40231293798951849306864816377087558467867061146661394796353579031220356868971623688294918726087230235603053403831530652172360143141428280) (224742333953368449876167882558132510845285994241279471710163980020842201846279320095808732052605355930410590629133167155907121152823194387) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2018809903537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4582949995243232324754805076589909484994297215812268159461156211397256977361473106110884565183055541569714700533368942706506584790528942380158281281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9252104837811884458390328293847713064308898511249072754102953305029384738453515714127934634262946546623269028144381397674954238143223045517693971015687322790897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (180213352015 : Int) * (1173393226210904830190945899428655307560316863141650661161446407586614466980645075096335509986338655348692299270840669390175058837890625 : Int) * (9252104837811884458390328293847713064308898511249072754102953305029384738453515714127934634262946546623269028144381397674954238143223045517693971015687322790897 : Int) = (211461126527162316794864733039557046319465473702286869408045230196963719540074585110112021297712595937355647898415737377789853260826120023193359375 : Int) * 2018809903537 * 4582949995243232324754805076589909484994297215812268159461156211397256977361473106110884565183055541569714700533368942706506584790528942380158281281 := rfl
  have hBridge32 : ((-q11EdgeS004G028082F00LogY) * q11EdgeS004G028082F00LogP6) = N3.frac (211461126527162316794864733039557046319465473702286869408045230196963719540074585110112021297712595937355647898415737377789853260826120023193359375) (9252104837811884458390328293847713064308898511249072754102953305029384738453515714127934634262946546623269028144381397674954238143223045517693971015687322790897) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2018809903537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2018809903537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4075593426619071245110369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-180213352015 : Int) * (-180213352015 : Int) * (4075593426619071245110369 : Int) = (32476852244482304560225 : Int) * 2018809903537 * 2018809903537 := rfl
  have hBridge37 : (q11EdgeS004G028082F00LogY * q11EdgeS004G028082F00LogY) = N3.frac (32476852244482304560225) (4075593426619071245110369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G028082F00LogY ^ 2) = (q11EdgeS004G028082F00LogY * q11EdgeS004G028082F00LogY) := pow_two q11EdgeS004G028082F00LogY
  have hBridge39 : (q11EdgeS004G028082F00LogY ^ 2) = N3.frac (32476852244482304560225) (4075593426619071245110369) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4075593426619071245110369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4075593426619071245110369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4075593426619071245110369 - (32476852244482304560225 : Int) * 1) * (4075593426619071245110369 : Int) = (4043116574374588940550144 : Int) * 1 * 4075593426619071245110369 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G028082F00LogY ^ 2)) = N3.frac (4043116574374588940550144) (4075593426619071245110369) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (9252104837811884458390328293847713064308898511249072754102953305029384738453515714127934634262946546623269028144381397674954238143223045517693971015687322790897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4075593426619071245110369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (9178378337075686016114965224406766302676569720061828521853374863107239776869194244790561396433767031318488012125465992148295492044983277581923795862010537705472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4043116574374588940550144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (211461126527162316794864733039557046319465473702286869408045230196963719540074585110112021297712595937355647898415737377789853260826120023193359375 : Int) * 4075593426619071245110369 * (9178378337075686016114965224406766302676569720061828521853374863107239776869194244790561396433767031318488012125465992148295492044983277581923795862010537705472 : Int) = (211461126527162316794864733039557046319465473702286869408045230196963719540074585110112021297712595937355647898415737377789853260826120023193359375 : Int) * 9252104837811884458390328293847713064308898511249072754102953305029384738453515714127934634262946546623269028144381397674954238143223045517693971015687322790897 * (4043116574374588940550144 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G028082F00LogY) * q11EdgeS004G028082F00LogP6) / ((1 : Rat) - (q11EdgeS004G028082F00LogY ^ 2))) = N3.frac (211461126527162316794864733039557046319465473702286869408045230196963719540074585110112021297712595937355647898415737377789853260826120023193359375) (9178378337075686016114965224406766302676569720061828521853374863107239776869194244790561396433767031318488012125465992148295492044983277581923795862010537705472) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (9178378337075686016114965224406766302676569720061828521853374863107239776869194244790561396433767031318488012125465992148295492044983277581923795862010537705472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (4589189168537843008057482612203383151338284860030914260926687431553619888434597122395280698216883515659244006062732996074147746022491638790961897931005268852736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (211461126527162316794864733039557046319465473702286869408045230196963719540074585110112021297712595937355647898415737377789853260826120023193359375 : Int) * (4589189168537843008057482612203383151338284860030914260926687431553619888434597122395280698216883515659244006062732996074147746022491638790961897931005268852736 : Int) = (211461126527162316794864733039557046319465473702286869408045230196963719540074585110112021297712595937355647898415737377789853260826120023193359375 : Int) * 1 * 9178378337075686016114965224406766302676569720061828521853374863107239776869194244790561396433767031318488012125465992148295492044983277581923795862010537705472 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G028082F00LogY) * q11EdgeS004G028082F00LogP6) / ((1 : Rat) - (q11EdgeS004G028082F00LogY ^ 2)))) = N3.frac (211461126527162316794864733039557046319465473702286869408045230196963719540074585110112021297712595937355647898415737377789853260826120023193359375) (4589189168537843008057482612203383151338284860030914260926687431553619888434597122395280698216883515659244006062732996074147746022491638790961897931005268852736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS004G028082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS004G028082F00LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G028082F00LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G028082F00LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((459649137881 : Int) * 1099511627776 - (919298275761 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G028082F00LogUp - q11EdgeS004G028082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (919298275761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (919298275761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (919298275761 : Int) = (1 : Int) * 1099511627776 * (919298275761 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G028082F00LogUp - q11EdgeS004G028082F00LogDown) / q11EdgeS004G028082F00LogDown) = N3.frac (1) (919298275761) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (224742333953368449876167882558132510845285994241279471710163980020842201846279320095808732052605355930410590629133167155907121152823194387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (4589189168537843008057482612203383151338284860030914260926687431553619888434597122395280698216883515659244006062732996074147746022491638790961897931005268852736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (151443242561748819265896926202711643994163400381020170610580685241269456318341705039044263041157156016755052200070188870446875618742224080101742631723173872140288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-40231293798951849306864816377087558467867061146661394796353579031220356868971623688294918726087230235603053403831530652172360143141428280 : Int) * 4589189168537843008057482612203383151338284860030914260926687431553619888434597122395280698216883515659244006062732996074147746022491638790961897931005268852736 - (211461126527162316794864733039557046319465473702286869408045230196963719540074585110112021297712595937355647898415737377789853260826120023193359375 : Int) * 224742333953368449876167882558132510845285994241279471710163980020842201846279320095808732052605355930410590629133167155907121152823194387) * (151443242561748819265896926202711643994163400381020170610580685241269456318341705039044263041157156016755052200070188870446875618742224080101742631723173872140288 : Int) = (-27109968461186285464116480074837252863805483333422031415412815974774195112011520109137770314346476311817010480861500721318539322134195029712043846640702234138095 : Int) * 224742333953368449876167882558132510845285994241279471710163980020842201846279320095808732052605355930410590629133167155907121152823194387 * 4589189168537843008057482612203383151338284860030914260926687431553619888434597122395280698216883515659244006062732996074147746022491638790961897931005268852736 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G028082F00LogY * q11EdgeS004G028082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G028082F00LogY) * q11EdgeS004G028082F00LogP6) / ((1 : Rat) - (q11EdgeS004G028082F00LogY ^ 2))))) = N3.frac (-27109968461186285464116480074837252863805483333422031415412815974774195112011520109137770314346476311817010480861500721318539322134195029712043846640702234138095) (151443242561748819265896926202711643994163400381020170610580685241269456318341705039044263041157156016755052200070188870446875618742224080101742631723173872140288) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G028082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (151443242561748819265896926202711643994163400381020170610580685241269456318341705039044263041157156016755052200070188870446875618742224080101742631723173872140288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (72213765412210855133961165524822065350610447111616215997019140835413673552676060218355304260805681236627126789126486239646375474330055275011893573628985344000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-27109968461186285464116480074837252863805483333422031415412815974774195112011520109137770314346476311817010480861500721318539322134195029712043846640702234138095 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 151443242561748819265896926202711643994163400381020170610580685241269456318341705039044263041157156016755052200070188870446875618742224080101742631723173872140288) * (72213765412210855133961165524822065350610447111616215997019140835413673552676060218355304260805681236627126789126486239646375474330055275011893573628985344000000000000000000000 : Int) = (137237263359265339045237814248479364259323677086231643598240570935042204629880532413298524471946433725978290778832337261644953580489923839870639404697104791887505529374204006469 : Int) * 151443242561748819265896926202711643994163400381020170610580685241269456318341705039044263041157156016755052200070188870446875618742224080101742631723173872140288 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G028082F00LogY * q11EdgeS004G028082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G028082F00LogY) * q11EdgeS004G028082F00LogP6) / ((1 : Rat) - (q11EdgeS004G028082F00LogY ^ 2))))) + ((q11EdgeS004G028082F00LogK : Rat) * L2.lo)) = N3.frac (137237263359265339045237814248479364259323677086231643598240570935042204629880532413298524471946433725978290778832337261644953580489923839870639404697104791887505529374204006469) (72213765412210855133961165524822065350610447111616215997019140835413673552676060218355304260805681236627126789126486239646375474330055275011893573628985344000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (224742333953368449876167882558132510845285994241279471710163980020842201846279320095808732052605355930410590629133167155907121152823194387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (4589189168537843008057482612203383151338284860030914260926687431553619888434597122395280698216883515659244006062732996074147746022491638790961897931005268852736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (151443242561748819265896926202711643994163400381020170610580685241269456318341705039044263041157156016755052200070188870446875618742224080101742631723173872140288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-40231293798951849306864816377087558467867061146661394796353579031220356868971623688294918726087230235603053403831530652172360143141428280 : Int) * 4589189168537843008057482612203383151338284860030914260926687431553619888434597122395280698216883515659244006062732996074147746022491638790961897931005268852736 + (211461126527162316794864733039557046319465473702286869408045230196963719540074585110112021297712595937355647898415737377789853260826120023193359375 : Int) * 224742333953368449876167882558132510845285994241279471710163980020842201846279320095808732052605355930410590629133167155907121152823194387) * (151443242561748819265896926202711643994163400381020170610580685241269456318341705039044263041157156016755052200070188870446875618742224080101742631723173872140288 : Int) = (-27109968461172329029765687361928791791424872568364946694148465041393264126818520503648125391729208918411361449529635248557243883467260899396829322719171472419345 : Int) * 224742333953368449876167882558132510845285994241279471710163980020842201846279320095808732052605355930410590629133167155907121152823194387 * 4589189168537843008057482612203383151338284860030914260926687431553619888434597122395280698216883515659244006062732996074147746022491638790961897931005268852736 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G028082F00LogY * q11EdgeS004G028082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G028082F00LogY) * q11EdgeS004G028082F00LogP6) / ((1 : Rat) - (q11EdgeS004G028082F00LogY ^ 2))))) = N3.frac (-27109968461172329029765687361928791791424872568364946694148465041393264126818520503648125391729208918411361449529635248557243883467260899396829322719171472419345) (151443242561748819265896926202711643994163400381020170610580685241269456318341705039044263041157156016755052200070188870446875618742224080101742631723173872140288) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (151443242561748819265896926202711643994163400381020170610580685241269456318341705039044263041157156016755052200070188870446875618742224080101742631723173872140288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (919298275761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (151443242561748819265896926202711643994163400381020170610580685241269456318341705039044263041157156016755052200070188870446875618742224080101742631723173872140288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-27109968461172329029765687361928791791424872568364946694148465041393264126818520503648125391729208918411361449529635248557243883467260899396829322719171472419345 : Int) * 919298275761 + (1 : Int) * 151443242561748819265896926202711643994163400381020170610580685241269456318341705039044263041157156016755052200070188870446875618742224080101742631723173872140288) * (151443242561748819265896926202711643994163400381020170610580685241269456318341705039044263041157156016755052200070188870446875618742224080101742631723173872140288 : Int) = (-27109968461007591156808857003527706981971176917734142442665475872037946966714121202475833039884069446908484955822447512902132029768953073295088874640252514757137 : Int) * 151443242561748819265896926202711643994163400381020170610580685241269456318341705039044263041157156016755052200070188870446875618742224080101742631723173872140288 * 919298275761 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G028082F00LogY * q11EdgeS004G028082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G028082F00LogY) * q11EdgeS004G028082F00LogP6) / ((1 : Rat) - (q11EdgeS004G028082F00LogY ^ 2))))) + ((q11EdgeS004G028082F00LogUp - q11EdgeS004G028082F00LogDown) / q11EdgeS004G028082F00LogDown)) = N3.frac (-27109968461007591156808857003527706981971176917734142442665475872037946966714121202475833039884069446908484955822447512902132029768953073295088874640252514757137) (151443242561748819265896926202711643994163400381020170610580685241269456318341705039044263041157156016755052200070188870446875618742224080101742631723173872140288) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G028082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (151443242561748819265896926202711643994163400381020170610580685241269456318341705039044263041157156016755052200070188870446875618742224080101742631723173872140288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (72213765412210855133961165524822065350610447111616215997019140835413673552676060218355304260805681236627126789126486239646375474330055275011893573628985344000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-27109968461007591156808857003527706981971176917734142442665475872037946966714121202475833039884069446908484955822447512902132029768953073295088874640252514757137 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 151443242561748819265896926202711643994163400381020170610580685241269456318341705039044263041157156016755052200070188870446875618742224080101742631723173872140288) * (72213765412210855133961165524822065350610447111616215997019140835413673552676060218355304260805681236627126789126486239646375474330055275011893573628985344000000000000000000000 : Int) = (137237263359350547131138098442946332957649786588211482877763385830614537325426272999763285082249087982811204327379378523540453977678803102331488975379952955311646091381712056251 : Int) * 151443242561748819265896926202711643994163400381020170610580685241269456318341705039044263041157156016755052200070188870446875618742224080101742631723173872140288 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G028082F00LogY * q11EdgeS004G028082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G028082F00LogY) * q11EdgeS004G028082F00LogP6) / ((1 : Rat) - (q11EdgeS004G028082F00LogY ^ 2))))) + ((q11EdgeS004G028082F00LogUp - q11EdgeS004G028082F00LogDown) / q11EdgeS004G028082F00LogDown)) + ((q11EdgeS004G028082F00LogK : Rat) * L2.hi)) = N3.frac (137237263359350547131138098442946332957649786588211482877763385830614537325426272999763285082249087982811204327379378523540453977678803102331488975379952955311646091381712056251) (72213765412210855133961165524822065350610447111616215997019140835413673552676060218355304260805681236627126789126486239646375474330055275011893573628985344000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (72213765412210855133961165524822065350610447111616215997019140835413673552676060218355304260805681236627126789126486239646375474330055275011893573628985344000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2089545753033 : Int) * 72213765412210855133961165524822065350610447111616215997019140835413673552676060218355304260805681236627126789126486239646375474330055275011893573628985344000000000000000000000 ≤ (137237263359265339045237814248479364259323677086231643598240570935042204629880532413298524471946433725978290778832337261644953580489923839870639404697104791887505529374204006469 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 62893880856201136631190733138968901861421313316038398182703554168293160884501581173753566255906924651722861230663182522377685933194035788609698778480375726431629777031024082944 rfl
  have hInt115 : (137237263359265339045237814248479364259323677086231643598240570935042204629880532413298524471946433725978290778832337261644953580489923839870639404697104791887505529374204006469 : Int) * 1099511627776 < ((2089545753033 : Int)+1) * 72213765412210855133961165524822065350610447111616215997019140835413673552676060218355304260805681236627126789126486239646375474330055275011893573628985344000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9319884556009718502770432385853163489189133795577817814315586667120512668174479044601738004898756584904265558463303717268689541136019486402194795148609617568370222968975917055 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G028082F00LogY * q11EdgeS004G028082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G028082F00LogY) * q11EdgeS004G028082F00LogP6) / ((1 : Rat) - (q11EdgeS004G028082F00LogY ^ 2))))) + ((q11EdgeS004G028082F00LogK : Rat) * L2.lo))) = N3.frac (2089545753033) 1099511627776 := root129_rdn_cert (2089545753033 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (72213765412210855133961165524822065350610447111616215997019140835413673552676060218355304260805681236627126789126486239646375474330055275011893573628985344000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2089545753036 : Int)-1) * 72213765412210855133961165524822065350610447111616215997019140835413673552676060218355304260805681236627126789126486239646375474330055275011893573628985344000000000000000000000 < (137237263359350547131138098442946332957649786588211482877763385830614537325426272999763285082249087982811204327379378523540453977678803102331488975379952955311646091381712056251 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12153631259678135442650088250305316163274200055799236548940249726388870666447272633081535677987908394110345227768974966284107377992968171955063641551260265134267926261086027775 rfl
  have hInt119 : (137237263359350547131138098442946332957649786588211482877763385830614537325426272999763285082249087982811204327379378523540453977678803102331488975379952955311646091381712056251 : Int) * 1099511627776 ≤ (2089545753036 : Int) * 72213765412210855133961165524822065350610447111616215997019140835413673552676060218355304260805681236627126789126486239646375474330055275011893573628985344000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 60060134152532719691311077274516749187336247055816979448078891109024802886228787585273768582817772842516781561357511273362268096337087103056829932077725078865732073738913972224 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G028082F00LogY * q11EdgeS004G028082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G028082F00LogY) * q11EdgeS004G028082F00LogP6) / ((1 : Rat) - (q11EdgeS004G028082F00LogY ^ 2))))) + ((q11EdgeS004G028082F00LogUp - q11EdgeS004G028082F00LogDown) / q11EdgeS004G028082F00LogDown)) + ((q11EdgeS004G028082F00LogK : Rat) * L2.hi))) = N3.frac (2089545753036) 1099511627776 := root129_rup_cert (2089545753036 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G028082F00LogPositive.lo = N3.frac (2089545753033) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G028082F00LogPositive.hi = N3.frac (522386438259) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2089545753033 : Int) * 1099511627776 = (2089545753033 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G028082F00LogY * q11EdgeS004G028082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G028082F00LogY) * q11EdgeS004G028082F00LogP6) / ((1 : Rat) - (q11EdgeS004G028082F00LogY ^ 2))))) + ((q11EdgeS004G028082F00LogK : Rat) * L2.lo))) = q11EdgeS004G028082F00LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2089545753036 : Int) * 274877906944 = (522386438259 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G028082F00LogY * q11EdgeS004G028082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G028082F00LogY) * q11EdgeS004G028082F00LogP6) / ((1 : Rat) - (q11EdgeS004G028082F00LogY ^ 2))))) + ((q11EdgeS004G028082F00LogUp - q11EdgeS004G028082F00LogDown) / q11EdgeS004G028082F00LogDown)) + ((q11EdgeS004G028082F00LogK : Rat) * L2.hi))) = q11EdgeS004G028082F00LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G028082F00LogValue : QI := ⟨((2089545753033 : Rat) / 1099511627776), ((522386438259 : Rat) / 274877906944)⟩
theorem q11EdgeS004G028082F00LogValue_exact : logI q11EdgeS004G028082F00LogArgument = q11EdgeS004G028082F00LogValue := by
  refine q11LogI082_exact q11EdgeS004G028082F00LogArgument q11EdgeS004G028082F00LogK q11EdgeS004G028082F00LogPositive q11EdgeS004G028082F00LogValue q11EdgeS004G028082F00LogK_exact q11EdgeS004G028082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G028082F00LogArgument = N3.frac (253346544120157976691468026949725740205196841) (37876372454591236829372080539739446025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (37876372454591236829372080539739446025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37876372454591236829372080539739446024999999 rfl
  have hInt7 : (0 : Int) * 37876372454591236829372080539739446025000000 < (253346544120157976691468026949725740205196841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 253346544120157976691468026949725740205196840 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G028082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G028082F00LogPositive.lo = N3.frac (2089545753033) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G028082F00LogPositive.hi = N3.frac (522386438259) (274877906944) := rfl
  have hBridge11 : q11EdgeS004G028082F00LogValue.lo = N3.frac (2089545753033) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G028082F00LogValue.hi = N3.frac (522386438259) (274877906944) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2089545753033 : Int) * 1099511627776 = (2089545753033 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G028082F00LogPositive.lo = q11EdgeS004G028082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (522386438259 : Int) * 274877906944 = (522386438259 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS004G028082F00LogPositive.hi = q11EdgeS004G028082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G028082F00AtanMagnitude : Rat := ((14935801534883947894221 : Rat) / 5501670349150000000000)
def q11EdgeS004G028082F00AtanReduced : Rat := ((5501670349150000000000 : Rat) / 14935801534883947894221)
def q11EdgeS004G028082F00AtanRatio : Rat := ((7070879861716052105779 : Rat) / 65244876488685791576884)
def q11EdgeS004G028082F00AtanDown : Rat := ((59579502981 : Rat) / 549755813888)
def q11EdgeS004G028082F00AtanUp : Rat := ((119159005963 : Rat) / 1099511627776)
def q11EdgeS004G028082F00AtanIndex : Nat := 1
theorem q11EdgeS004G028082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G028082F00AtanArgument = q11EdgeS004G028082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS004G028082F00AtanArgument = N3.frac (14935801534883947894221) (5501670349150000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5501670349150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5501670349149999999999 rfl
  have hInt5 : (0 : Int) * 5501670349150000000000 ≤ (14935801534883947894221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14935801534883947894221 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G028082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G028082F00AtanMagnitude = N3.frac (14935801534883947894221) (5501670349150000000000) := rfl
  have hInt8 : (5501670349150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5501670349150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (14935801534883947894221 : Int) * 5501670349150000000000 = (14935801534883947894221 : Int) * 5501670349150000000000 := rfl
  have hBridge11 : q11EdgeS004G028082F00AtanArgument = q11EdgeS004G028082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G028082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS004G028082F00AtanMagnitude = q11EdgeS004G028082F00AtanReduced := by
  have hBridge1 : q11EdgeS004G028082F00AtanMagnitude = N3.frac (14935801534883947894221) (5501670349150000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5501670349150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5501670349149999999999 rfl
  have hInt5 : (1 : Int) * 5501670349150000000000 < (14935801534883947894221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9434131185733947894220 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G028082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (5501670349150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14935801534883947894221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (14935801534883947894221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 5501670349150000000000 * (14935801534883947894221 : Int) = (5501670349150000000000 : Int) * 1 * (14935801534883947894221 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G028082F00AtanMagnitude) = N3.frac (5501670349150000000000) (14935801534883947894221) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G028082F00AtanReduced = N3.frac (5501670349150000000000) (14935801534883947894221) := rfl
  have hInt14 : (14935801534883947894221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (14935801534883947894221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5501670349150000000000 : Int) * 14935801534883947894221 = (5501670349150000000000 : Int) * 14935801534883947894221 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G028082F00AtanMagnitude) = q11EdgeS004G028082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G028082F00AtanIndex_exact : atIdx q11EdgeS004G028082F00AtanReduced = q11EdgeS004G028082F00AtanIndex := by
  have hBridge1 : q11EdgeS004G028082F00AtanReduced = N3.frac (5501670349150000000000) (14935801534883947894221) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (14935801534883947894221 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14935801534883947894220 rfl
  have hInt12 : (1 : Int) * 14935801534883947894221 ≤ (5501670349150000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29077561258316052105779 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G028082F00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (14935801534883947894221 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14935801534883947894220 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (5501670349150000000000 : Int) * 8 < (3 : Int) * 14935801534883947894221 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 794041811451843682662 rfl
  have hBridge25 : q11EdgeS004G028082F00AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G028082F00AtanIndex]
theorem q11EdgeS004G028082F00AtanRatio_exact : (q11EdgeS004G028082F00AtanReduced - (q11EdgeS004G028082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS004G028082F00AtanReduced * ((q11EdgeS004G028082F00AtanIndex : Rat) / 4)) = q11EdgeS004G028082F00AtanRatio := by
  have hBridge1 : q11EdgeS004G028082F00AtanReduced = N3.frac (5501670349150000000000) (14935801534883947894221) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G028082F00AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G028082F00AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G028082F00AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G028082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (14935801534883947894221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (59743206139535791576884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((5501670349150000000000 : Int) * 4 - (1 : Int) * 14935801534883947894221) * (59743206139535791576884 : Int) = (7070879861716052105779 : Int) * 14935801534883947894221 * 4 := rfl
  have hBridge16 : (q11EdgeS004G028082F00AtanReduced - ((q11EdgeS004G028082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (7070879861716052105779) (59743206139535791576884) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (14935801534883947894221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14935801534883947894221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5501670349150000000000 : Int) * (1 : Int) * (14935801534883947894221 : Int) = (1375417587287500000000 : Int) * 14935801534883947894221 * 4 := rfl
  have hBridge22 : (q11EdgeS004G028082F00AtanReduced * ((q11EdgeS004G028082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (1375417587287500000000) (14935801534883947894221) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (14935801534883947894221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14935801534883947894221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 14935801534883947894221 + (1375417587287500000000 : Int) * 1) * (14935801534883947894221 : Int) = (16311219122171447894221 : Int) * 1 * 14935801534883947894221 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G028082F00AtanReduced * ((q11EdgeS004G028082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (16311219122171447894221) (14935801534883947894221) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (59743206139535791576884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (14935801534883947894221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (65244876488685791576884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (16311219122171447894221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (7070879861716052105779 : Int) * 14935801534883947894221 * (65244876488685791576884 : Int) = (7070879861716052105779 : Int) * 59743206139535791576884 * (16311219122171447894221 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G028082F00AtanReduced - ((q11EdgeS004G028082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G028082F00AtanReduced * ((q11EdgeS004G028082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (7070879861716052105779) (65244876488685791576884) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G028082F00AtanRatio = N3.frac (7070879861716052105779) (65244876488685791576884) := rfl
  have hInt35 : (65244876488685791576884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (65244876488685791576884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (7070879861716052105779 : Int) * 65244876488685791576884 = (7070879861716052105779 : Int) * 65244876488685791576884 := rfl
  have hBridge38 : ((q11EdgeS004G028082F00AtanReduced - ((q11EdgeS004G028082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G028082F00AtanReduced * ((q11EdgeS004G028082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G028082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G028082F00AtanDown_exact : rdn q11EdgeS004G028082F00AtanRatio = q11EdgeS004G028082F00AtanDown := by
  have hBridge1 : q11EdgeS004G028082F00AtanRatio = N3.frac (7070879861716052105779) (65244876488685791576884) := rfl
  have hInt2 : 0 < (65244876488685791576884 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (119159005962 : Int) * 65244876488685791576884 ≤ (7070879861716052105779 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 58690371478890889135096 rfl
  have hInt4 : (7070879861716052105779 : Int) * 1099511627776 < ((119159005962 : Int)+1) * 65244876488685791576884 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6554505009794902441787 rfl
  have hBridge5 : (rdn q11EdgeS004G028082F00AtanRatio) = N3.frac (119159005962) 1099511627776 := root129_rdn_cert (119159005962 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G028082F00AtanDown = N3.frac (59579502981) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (119159005962 : Int) * 549755813888 = (59579502981 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G028082F00AtanRatio) = q11EdgeS004G028082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G028082F00AtanUp_exact : rup q11EdgeS004G028082F00AtanRatio = q11EdgeS004G028082F00AtanUp := by
  have hBridge1 : q11EdgeS004G028082F00AtanRatio = N3.frac (7070879861716052105779) (65244876488685791576884) := rfl
  have hInt2 : 0 < (65244876488685791576884 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((119159005963 : Int)-1) * 65244876488685791576884 < (7070879861716052105779 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 58690371478890889135095 rfl
  have hInt4 : (7070879861716052105779 : Int) * 1099511627776 ≤ (119159005963 : Int) * 65244876488685791576884 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6554505009794902441788 rfl
  have hBridge5 : (rup q11EdgeS004G028082F00AtanRatio) = N3.frac (119159005963) 1099511627776 := root129_rup_cert (119159005963 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G028082F00AtanUp = N3.frac (119159005963) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (119159005963 : Int) * 1099511627776 = (119159005963 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G028082F00AtanRatio) = q11EdgeS004G028082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G028082F00AtanH0 : Rat := ((967091047819898557382362696600583140241796521524893110802448831970428135339128889903479992470356894654303653272894658293 : Rat) / (385 * 2 ^ 390))
def q11EdgeS004G028082F00AtanH1 : Rat := ((3189875141618108680730399519035698359012879196490226349886963775707205158367212083884275189732681 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS004G028082F00AtanH2 : Rat := ((2108065752158078260679416219834834922636925231388838090528169126271881413 : Rat) / (385 * 2 ^ 234))
def q11EdgeS004G028082F00AtanH3 : Rat := ((995691869514106823444194034708860472873094861591 : Rat) / (77 * 2 ^ 156))
def q11EdgeS004G028082F00AtanH4 : Rat := ((3292598549361063339464735 : Rat) / (99 * 2 ^ 78))
def q11EdgeS004G028082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G028082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G028082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G028082F00AtanP1 : Rat := ((3549717175462987886361 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G028082F00AtanP2 : Rat := ((12600492025776932729279537683267026249822321 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G028082F00AtanP3 : Rat := ((44728182963184795998066297503551489360473184712634315751589263881 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G028082F00AtanP4 : Rat := ((158772399291668069944100221613212031804019744851324529526710342566138658585884069827041 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G028082F00AtanP5 : Rat := ((563597112755101679840187979843136229238027850614941915411983580374000327011948681611876987808977247432887801 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G028082F00AtanP6 : Rat := ((2000610351188134637793713247446583635843456739564491712885579127572961012657726238617871362504075627536360227267774611183451182161 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G028082F00AtanH6_exact : hsum (-q11EdgeS004G028082F00AtanDown ^ 2) 6 0 = q11EdgeS004G028082F00AtanH6 := by
  have hBridge1 : q11EdgeS004G028082F00AtanDown = N3.frac (59579502981) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (59579502981 : Int) * (59579502981 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3549717175462987886361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G028082F00AtanDown * q11EdgeS004G028082F00AtanDown) = N3.frac (3549717175462987886361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082F00AtanDown ^ 2) = (q11EdgeS004G028082F00AtanDown * q11EdgeS004G028082F00AtanDown) := pow_two q11EdgeS004G028082F00AtanDown
  have hBridge8 : (q11EdgeS004G028082F00AtanDown ^ 2) = N3.frac (3549717175462987886361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G028082F00AtanDown ^ 2)) = N3.frac (-3549717175462987886361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3549717175462987886361) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G028082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G028082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G028082F00AtanH5_exact : hsum (-q11EdgeS004G028082F00AtanDown ^ 2) 5 1 = q11EdgeS004G028082F00AtanH5 := by
  have hBridge1 : q11EdgeS004G028082F00AtanDown = N3.frac (59579502981) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (59579502981 : Int) * (59579502981 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3549717175462987886361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G028082F00AtanDown * q11EdgeS004G028082F00AtanDown) = N3.frac (3549717175462987886361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082F00AtanDown ^ 2) = (q11EdgeS004G028082F00AtanDown * q11EdgeS004G028082F00AtanDown) := pow_two q11EdgeS004G028082F00AtanDown
  have hBridge8 : (q11EdgeS004G028082F00AtanDown ^ 2) = N3.frac (3549717175462987886361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G028082F00AtanDown ^ 2)) = N3.frac (-3549717175462987886361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3549717175462987886361) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G028082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G028082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3549717175462987886361 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G028082F00AtanDown ^ 2)) * q11EdgeS004G028082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G028082F00AtanDown ^ 2)) * q11EdgeS004G028082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G028082F00AtanDown ^ 2)) * q11EdgeS004G028082F00AtanH6)) = q11EdgeS004G028082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G028082F00AtanDown ^ 2) 5 0 q11EdgeS004G028082F00AtanH6 q11EdgeS004G028082F00AtanH5 q11EdgeS004G028082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_bda0ba09ef53cacb : q11EdgeS004G028082F00AtanH4 = N3.frac (3292598549361063339464735) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G028082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082F00AtanH4_exact : hsum (-q11EdgeS004G028082F00AtanDown ^ 2) 4 2 = q11EdgeS004G028082F00AtanH4 := by
  have hBridge1 : q11EdgeS004G028082F00AtanDown = N3.frac (59579502981) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (59579502981 : Int) * (59579502981 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3549717175462987886361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G028082F00AtanDown * q11EdgeS004G028082F00AtanDown) = N3.frac (3549717175462987886361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082F00AtanDown ^ 2) = (q11EdgeS004G028082F00AtanDown * q11EdgeS004G028082F00AtanDown) := pow_two q11EdgeS004G028082F00AtanDown
  have hBridge8 : (q11EdgeS004G028082F00AtanDown ^ 2) = N3.frac (3549717175462987886361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G028082F00AtanDown ^ 2)) = N3.frac (-3549717175462987886361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3549717175462987886361) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G028082F00AtanH4 = N3.frac (3292598549361063339464735) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_bda0ba09ef53cacb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G028082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3549717175462987886361 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-3549717175462987886361 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G028082F00AtanDown ^ 2)) * q11EdgeS004G028082F00AtanH5) = N3.frac (-3549717175462987886361) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-3549717175462987886361 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3292598549361063339464735 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G028082F00AtanDown ^ 2)) * q11EdgeS004G028082F00AtanH5)) = N3.frac (3292598549361063339464735) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3292598549361063339464735 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3292598549361063339464735 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G028082F00AtanDown ^ 2)) * q11EdgeS004G028082F00AtanH5)) = q11EdgeS004G028082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G028082F00AtanDown ^ 2) 4 1 q11EdgeS004G028082F00AtanH5 q11EdgeS004G028082F00AtanH4 q11EdgeS004G028082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_3fd50590fed15bda : q11EdgeS004G028082F00AtanH3 = N3.frac (995691869514106823444194034708860472873094861591) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G028082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082F00AtanH3_exact : hsum (-q11EdgeS004G028082F00AtanDown ^ 2) 3 3 = q11EdgeS004G028082F00AtanH3 := by
  have hBridge1 : q11EdgeS004G028082F00AtanDown = N3.frac (59579502981) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (59579502981 : Int) * (59579502981 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3549717175462987886361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G028082F00AtanDown * q11EdgeS004G028082F00AtanDown) = N3.frac (3549717175462987886361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082F00AtanDown ^ 2) = (q11EdgeS004G028082F00AtanDown * q11EdgeS004G028082F00AtanDown) := pow_two q11EdgeS004G028082F00AtanDown
  have hBridge8 : (q11EdgeS004G028082F00AtanDown ^ 2) = N3.frac (3549717175462987886361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G028082F00AtanDown ^ 2)) = N3.frac (-3549717175462987886361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3549717175462987886361) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G028082F00AtanH3 = N3.frac (995691869514106823444194034708860472873094861591) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_3fd50590fed15bda
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G028082F00AtanH4 = N3.frac (3292598549361063339464735) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_bda0ba09ef53cacb
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3549717175462987886361 : Int) * (3292598549361063339464735 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-1298643735841276117262755397654871877194108815 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G028082F00AtanDown ^ 2)) * q11EdgeS004G028082F00AtanH4) = N3.frac (-1298643735841276117262755397654871877194108815) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-1298643735841276117262755397654871877194108815 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (995691869514106823444194034708860472873094861591 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G028082F00AtanDown ^ 2)) * q11EdgeS004G028082F00AtanH4)) = N3.frac (995691869514106823444194034708860472873094861591) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (995691869514106823444194034708860472873094861591 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (995691869514106823444194034708860472873094861591 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G028082F00AtanDown ^ 2)) * q11EdgeS004G028082F00AtanH4)) = q11EdgeS004G028082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G028082F00AtanDown ^ 2) 3 2 q11EdgeS004G028082F00AtanH4 q11EdgeS004G028082F00AtanH3 q11EdgeS004G028082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_42c241ef4b504724 : q11EdgeS004G028082F00AtanH2 = N3.frac (2108065752158078260679416219834834922636925231388838090528169126271881413) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G028082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082F00AtanH2_exact : hsum (-q11EdgeS004G028082F00AtanDown ^ 2) 2 4 = q11EdgeS004G028082F00AtanH2 := by
  have hBridge1 : q11EdgeS004G028082F00AtanDown = N3.frac (59579502981) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (59579502981 : Int) * (59579502981 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3549717175462987886361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G028082F00AtanDown * q11EdgeS004G028082F00AtanDown) = N3.frac (3549717175462987886361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082F00AtanDown ^ 2) = (q11EdgeS004G028082F00AtanDown * q11EdgeS004G028082F00AtanDown) := pow_two q11EdgeS004G028082F00AtanDown
  have hBridge8 : (q11EdgeS004G028082F00AtanDown ^ 2) = N3.frac (3549717175462987886361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G028082F00AtanDown ^ 2)) = N3.frac (-3549717175462987886361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3549717175462987886361) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G028082F00AtanH2 = N3.frac (2108065752158078260679416219834834922636925231388838090528169126271881413) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_42c241ef4b504724
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G028082F00AtanH3 = N3.frac (995691869514106823444194034708860472873094861591) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_3fd50590fed15bda
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-3549717175462987886361 : Int) * (995691869514106823444194034708860472873094861591 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-3534424530683077170097717149297783343603266407928193692377666931660351 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G028082F00AtanDown ^ 2)) * q11EdgeS004G028082F00AtanH3) = N3.frac (-3534424530683077170097717149297783343603266407928193692377666931660351) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-3534424530683077170097717149297783343603266407928193692377666931660351 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2108065752158078260679416219834834922636925231388838090528169126271881413 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G028082F00AtanDown ^ 2)) * q11EdgeS004G028082F00AtanH3)) = N3.frac (2108065752158078260679416219834834922636925231388838090528169126271881413) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2108065752158078260679416219834834922636925231388838090528169126271881413 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2108065752158078260679416219834834922636925231388838090528169126271881413 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G028082F00AtanDown ^ 2)) * q11EdgeS004G028082F00AtanH3)) = q11EdgeS004G028082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G028082F00AtanDown ^ 2) 2 3 q11EdgeS004G028082F00AtanH3 q11EdgeS004G028082F00AtanH2 q11EdgeS004G028082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a642bdf653aca4fb : q11EdgeS004G028082F00AtanH1 = N3.frac (3189875141618108680730399519035698359012879196490226349886963775707205158367212083884275189732681) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G028082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082F00AtanH1_exact : hsum (-q11EdgeS004G028082F00AtanDown ^ 2) 1 5 = q11EdgeS004G028082F00AtanH1 := by
  have hBridge1 : q11EdgeS004G028082F00AtanDown = N3.frac (59579502981) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (59579502981 : Int) * (59579502981 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3549717175462987886361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G028082F00AtanDown * q11EdgeS004G028082F00AtanDown) = N3.frac (3549717175462987886361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082F00AtanDown ^ 2) = (q11EdgeS004G028082F00AtanDown * q11EdgeS004G028082F00AtanDown) := pow_two q11EdgeS004G028082F00AtanDown
  have hBridge8 : (q11EdgeS004G028082F00AtanDown ^ 2) = N3.frac (3549717175462987886361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G028082F00AtanDown ^ 2)) = N3.frac (-3549717175462987886361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3549717175462987886361) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G028082F00AtanH1 = N3.frac (3189875141618108680730399519035698359012879196490226349886963775707205158367212083884275189732681) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a642bdf653aca4fb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G028082F00AtanH2 = N3.frac (2108065752158078260679416219834834922636925231388838090528169126271881413) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_42c241ef4b504724
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-3549717175462987886361 : Int) * (2108065752158078260679416219834834922636925231388838090528169126271881413 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-7483037207440832623829531252784875279614800528402826638734755768893325369193122766231712108093 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G028082F00AtanDown ^ 2)) * q11EdgeS004G028082F00AtanH2) = N3.frac (-7483037207440832623829531252784875279614800528402826638734755768893325369193122766231712108093) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-7483037207440832623829531252784875279614800528402826638734755768893325369193122766231712108093 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3189875141618108680730399519035698359012879196490226349886963775707205158367212083884275189732681 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G028082F00AtanDown ^ 2)) * q11EdgeS004G028082F00AtanH2)) = N3.frac (3189875141618108680730399519035698359012879196490226349886963775707205158367212083884275189732681) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3189875141618108680730399519035698359012879196490226349886963775707205158367212083884275189732681 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3189875141618108680730399519035698359012879196490226349886963775707205158367212083884275189732681 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G028082F00AtanDown ^ 2)) * q11EdgeS004G028082F00AtanH2)) = q11EdgeS004G028082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G028082F00AtanDown ^ 2) 1 4 q11EdgeS004G028082F00AtanH2 q11EdgeS004G028082F00AtanH1 q11EdgeS004G028082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_fc7eeed14dfba6c5 : q11EdgeS004G028082F00AtanH0 = N3.frac (967091047819898557382362696600583140241796521524893110802448831970428135339128889903479992470356894654303653272894658293) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G028082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082F00AtanH0_exact : hsum (-q11EdgeS004G028082F00AtanDown ^ 2) 0 6 = q11EdgeS004G028082F00AtanH0 := by
  have hBridge1 : q11EdgeS004G028082F00AtanDown = N3.frac (59579502981) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (59579502981 : Int) * (59579502981 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3549717175462987886361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G028082F00AtanDown * q11EdgeS004G028082F00AtanDown) = N3.frac (3549717175462987886361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082F00AtanDown ^ 2) = (q11EdgeS004G028082F00AtanDown * q11EdgeS004G028082F00AtanDown) := pow_two q11EdgeS004G028082F00AtanDown
  have hBridge8 : (q11EdgeS004G028082F00AtanDown ^ 2) = N3.frac (3549717175462987886361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G028082F00AtanDown ^ 2)) = N3.frac (-3549717175462987886361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3549717175462987886361) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G028082F00AtanH0 = N3.frac (967091047819898557382362696600583140241796521524893110802448831970428135339128889903479992470356894654303653272894658293) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_fc7eeed14dfba6c5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G028082F00AtanH1 = N3.frac (3189875141618108680730399519035698359012879196490226349886963775707205158367212083884275189732681) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a642bdf653aca4fb
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-3549717175462987886361 : Int) * (3189875141618108680730399519035698359012879196490226349886963775707205158367212083884275189732681 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-3774384859261410408192851466955503915368254099375495095797117510186449110562379561767528050007426735171660408265287947 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G028082F00AtanDown ^ 2)) * q11EdgeS004G028082F00AtanH1) = N3.frac (-3774384859261410408192851466955503915368254099375495095797117510186449110562379561767528050007426735171660408265287947) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-3774384859261410408192851466955503915368254099375495095797117510186449110562379561767528050007426735171660408265287947 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (967091047819898557382362696600583140241796521524893110802448831970428135339128889903479992470356894654303653272894658293 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G028082F00AtanDown ^ 2)) * q11EdgeS004G028082F00AtanH1)) = N3.frac (967091047819898557382362696600583140241796521524893110802448831970428135339128889903479992470356894654303653272894658293) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (967091047819898557382362696600583140241796521524893110802448831970428135339128889903479992470356894654303653272894658293 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (967091047819898557382362696600583140241796521524893110802448831970428135339128889903479992470356894654303653272894658293 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G028082F00AtanDown ^ 2)) * q11EdgeS004G028082F00AtanH1)) = q11EdgeS004G028082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G028082F00AtanDown ^ 2) 0 5 q11EdgeS004G028082F00AtanH1 q11EdgeS004G028082F00AtanH0 q11EdgeS004G028082F00AtanH1_exact hBridge33
theorem q11EdgeS004G028082F00AtanP0_exact : (q11EdgeS004G028082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G028082F00AtanP0 := by
  have hBridge1 : q11EdgeS004G028082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G028082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_9ebfc2c21ab5ee70 : q11EdgeS004G028082F00AtanP1 = N3.frac (3549717175462987886361) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G028082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082F00AtanP1_exact : (q11EdgeS004G028082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G028082F00AtanP1 := by
  have hBridge1 : q11EdgeS004G028082F00AtanP1 = N3.frac (3549717175462987886361) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_9ebfc2c21ab5ee70
  have hBridge2 : q11EdgeS004G028082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G028082F00AtanDown = N3.frac (59579502981) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (59579502981 : Int) * (59579502981 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3549717175462987886361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G028082F00AtanDown * q11EdgeS004G028082F00AtanDown) = N3.frac (3549717175462987886361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082F00AtanDown ^ 2) = (q11EdgeS004G028082F00AtanDown * q11EdgeS004G028082F00AtanDown) := pow_two q11EdgeS004G028082F00AtanDown
  have hBridge10 : (q11EdgeS004G028082F00AtanDown ^ 2) = N3.frac (3549717175462987886361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3549717175462987886361 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3549717175462987886361 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G028082F00AtanP0 * (q11EdgeS004G028082F00AtanDown ^ 2)) = N3.frac (3549717175462987886361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3549717175462987886361 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (3549717175462987886361 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G028082F00AtanP0 * (q11EdgeS004G028082F00AtanDown ^ 2)) = q11EdgeS004G028082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082F00AtanDown ^ 2) 0 q11EdgeS004G028082F00AtanP0 q11EdgeS004G028082F00AtanP1 q11EdgeS004G028082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_1515952692826ba7 : q11EdgeS004G028082F00AtanP2 = N3.frac (12600492025776932729279537683267026249822321) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G028082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082F00AtanP2_exact : (q11EdgeS004G028082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G028082F00AtanP2 := by
  have hBridge1 : q11EdgeS004G028082F00AtanP2 = N3.frac (12600492025776932729279537683267026249822321) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_1515952692826ba7
  have hBridge2 : q11EdgeS004G028082F00AtanP1 = N3.frac (3549717175462987886361) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_9ebfc2c21ab5ee70
  have hBridge3 : q11EdgeS004G028082F00AtanDown = N3.frac (59579502981) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (59579502981 : Int) * (59579502981 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3549717175462987886361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G028082F00AtanDown * q11EdgeS004G028082F00AtanDown) = N3.frac (3549717175462987886361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082F00AtanDown ^ 2) = (q11EdgeS004G028082F00AtanDown * q11EdgeS004G028082F00AtanDown) := pow_two q11EdgeS004G028082F00AtanDown
  have hBridge10 : (q11EdgeS004G028082F00AtanDown ^ 2) = N3.frac (3549717175462987886361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3549717175462987886361 : Int) * (3549717175462987886361 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (12600492025776932729279537683267026249822321 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G028082F00AtanP1 * (q11EdgeS004G028082F00AtanDown ^ 2)) = N3.frac (12600492025776932729279537683267026249822321) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12600492025776932729279537683267026249822321 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (12600492025776932729279537683267026249822321 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G028082F00AtanP1 * (q11EdgeS004G028082F00AtanDown ^ 2)) = q11EdgeS004G028082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082F00AtanDown ^ 2) 1 q11EdgeS004G028082F00AtanP1 q11EdgeS004G028082F00AtanP2 q11EdgeS004G028082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_71078cadbdb3d839 : q11EdgeS004G028082F00AtanP3 = N3.frac (44728182963184795998066297503551489360473184712634315751589263881) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G028082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082F00AtanP3_exact : (q11EdgeS004G028082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G028082F00AtanP3 := by
  have hBridge1 : q11EdgeS004G028082F00AtanP3 = N3.frac (44728182963184795998066297503551489360473184712634315751589263881) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_71078cadbdb3d839
  have hBridge2 : q11EdgeS004G028082F00AtanP2 = N3.frac (12600492025776932729279537683267026249822321) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_1515952692826ba7
  have hBridge3 : q11EdgeS004G028082F00AtanDown = N3.frac (59579502981) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (59579502981 : Int) * (59579502981 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3549717175462987886361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G028082F00AtanDown * q11EdgeS004G028082F00AtanDown) = N3.frac (3549717175462987886361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082F00AtanDown ^ 2) = (q11EdgeS004G028082F00AtanDown * q11EdgeS004G028082F00AtanDown) := pow_two q11EdgeS004G028082F00AtanDown
  have hBridge10 : (q11EdgeS004G028082F00AtanDown ^ 2) = N3.frac (3549717175462987886361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12600492025776932729279537683267026249822321 : Int) * (3549717175462987886361 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (44728182963184795998066297503551489360473184712634315751589263881 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G028082F00AtanP2 * (q11EdgeS004G028082F00AtanDown ^ 2)) = N3.frac (44728182963184795998066297503551489360473184712634315751589263881) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (44728182963184795998066297503551489360473184712634315751589263881 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (44728182963184795998066297503551489360473184712634315751589263881 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G028082F00AtanP2 * (q11EdgeS004G028082F00AtanDown ^ 2)) = q11EdgeS004G028082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082F00AtanDown ^ 2) 2 q11EdgeS004G028082F00AtanP2 q11EdgeS004G028082F00AtanP3 q11EdgeS004G028082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_af8801fcc8f90178 : q11EdgeS004G028082F00AtanP4 = N3.frac (158772399291668069944100221613212031804019744851324529526710342566138658585884069827041) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G028082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082F00AtanP4_exact : (q11EdgeS004G028082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G028082F00AtanP4 := by
  have hBridge1 : q11EdgeS004G028082F00AtanP4 = N3.frac (158772399291668069944100221613212031804019744851324529526710342566138658585884069827041) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_af8801fcc8f90178
  have hBridge2 : q11EdgeS004G028082F00AtanP3 = N3.frac (44728182963184795998066297503551489360473184712634315751589263881) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_71078cadbdb3d839
  have hBridge3 : q11EdgeS004G028082F00AtanDown = N3.frac (59579502981) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (59579502981 : Int) * (59579502981 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3549717175462987886361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G028082F00AtanDown * q11EdgeS004G028082F00AtanDown) = N3.frac (3549717175462987886361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082F00AtanDown ^ 2) = (q11EdgeS004G028082F00AtanDown * q11EdgeS004G028082F00AtanDown) := pow_two q11EdgeS004G028082F00AtanDown
  have hBridge10 : (q11EdgeS004G028082F00AtanDown ^ 2) = N3.frac (3549717175462987886361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (44728182963184795998066297503551489360473184712634315751589263881 : Int) * (3549717175462987886361 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (158772399291668069944100221613212031804019744851324529526710342566138658585884069827041 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G028082F00AtanP3 * (q11EdgeS004G028082F00AtanDown ^ 2)) = N3.frac (158772399291668069944100221613212031804019744851324529526710342566138658585884069827041) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (158772399291668069944100221613212031804019744851324529526710342566138658585884069827041 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (158772399291668069944100221613212031804019744851324529526710342566138658585884069827041 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G028082F00AtanP3 * (q11EdgeS004G028082F00AtanDown ^ 2)) = q11EdgeS004G028082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082F00AtanDown ^ 2) 3 q11EdgeS004G028082F00AtanP3 q11EdgeS004G028082F00AtanP4 q11EdgeS004G028082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c373f1708ae2453c : q11EdgeS004G028082F00AtanP5 = N3.frac (563597112755101679840187979843136229238027850614941915411983580374000327011948681611876987808977247432887801) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G028082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082F00AtanP5_exact : (q11EdgeS004G028082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G028082F00AtanP5 := by
  have hBridge1 : q11EdgeS004G028082F00AtanP5 = N3.frac (563597112755101679840187979843136229238027850614941915411983580374000327011948681611876987808977247432887801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c373f1708ae2453c
  have hBridge2 : q11EdgeS004G028082F00AtanP4 = N3.frac (158772399291668069944100221613212031804019744851324529526710342566138658585884069827041) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_af8801fcc8f90178
  have hBridge3 : q11EdgeS004G028082F00AtanDown = N3.frac (59579502981) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (59579502981 : Int) * (59579502981 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3549717175462987886361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G028082F00AtanDown * q11EdgeS004G028082F00AtanDown) = N3.frac (3549717175462987886361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082F00AtanDown ^ 2) = (q11EdgeS004G028082F00AtanDown * q11EdgeS004G028082F00AtanDown) := pow_two q11EdgeS004G028082F00AtanDown
  have hBridge10 : (q11EdgeS004G028082F00AtanDown ^ 2) = N3.frac (3549717175462987886361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (158772399291668069944100221613212031804019744851324529526710342566138658585884069827041 : Int) * (3549717175462987886361 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (563597112755101679840187979843136229238027850614941915411983580374000327011948681611876987808977247432887801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G028082F00AtanP4 * (q11EdgeS004G028082F00AtanDown ^ 2)) = N3.frac (563597112755101679840187979843136229238027850614941915411983580374000327011948681611876987808977247432887801) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (563597112755101679840187979843136229238027850614941915411983580374000327011948681611876987808977247432887801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (563597112755101679840187979843136229238027850614941915411983580374000327011948681611876987808977247432887801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G028082F00AtanP4 * (q11EdgeS004G028082F00AtanDown ^ 2)) = q11EdgeS004G028082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082F00AtanDown ^ 2) 4 q11EdgeS004G028082F00AtanP4 q11EdgeS004G028082F00AtanP5 q11EdgeS004G028082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_aea1aa1ece00abad : q11EdgeS004G028082F00AtanP6 = N3.frac (2000610351188134637793713247446583635843456739564491712885579127572961012657726238617871362504075627536360227267774611183451182161) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G028082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082F00AtanP6_exact : (q11EdgeS004G028082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G028082F00AtanP6 := by
  have hBridge1 : q11EdgeS004G028082F00AtanP6 = N3.frac (2000610351188134637793713247446583635843456739564491712885579127572961012657726238617871362504075627536360227267774611183451182161) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_aea1aa1ece00abad
  have hBridge2 : q11EdgeS004G028082F00AtanP5 = N3.frac (563597112755101679840187979843136229238027850614941915411983580374000327011948681611876987808977247432887801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c373f1708ae2453c
  have hBridge3 : q11EdgeS004G028082F00AtanDown = N3.frac (59579502981) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (59579502981 : Int) * (59579502981 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3549717175462987886361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G028082F00AtanDown * q11EdgeS004G028082F00AtanDown) = N3.frac (3549717175462987886361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082F00AtanDown ^ 2) = (q11EdgeS004G028082F00AtanDown * q11EdgeS004G028082F00AtanDown) := pow_two q11EdgeS004G028082F00AtanDown
  have hBridge10 : (q11EdgeS004G028082F00AtanDown ^ 2) = N3.frac (3549717175462987886361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (563597112755101679840187979843136229238027850614941915411983580374000327011948681611876987808977247432887801 : Int) * (3549717175462987886361 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (2000610351188134637793713247446583635843456739564491712885579127572961012657726238617871362504075627536360227267774611183451182161 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G028082F00AtanP5 * (q11EdgeS004G028082F00AtanDown ^ 2)) = N3.frac (2000610351188134637793713247446583635843456739564491712885579127572961012657726238617871362504075627536360227267774611183451182161) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2000610351188134637793713247446583635843456739564491712885579127572961012657726238617871362504075627536360227267774611183451182161 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (2000610351188134637793713247446583635843456739564491712885579127572961012657726238617871362504075627536360227267774611183451182161 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G028082F00AtanP5 * (q11EdgeS004G028082F00AtanDown ^ 2)) = q11EdgeS004G028082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082F00AtanDown ^ 2) 5 q11EdgeS004G028082F00AtanP5 q11EdgeS004G028082F00AtanP6 q11EdgeS004G028082F00AtanP5_exact hBridge19
def q11EdgeS004G028082F00AtanSeries : QI := ⟨((226384794383742371735043753876995369896171864681385056275966072375428092499712040740077815308148154718727215972042095665106078483777302795163506497675030891 : Rat) / (5005 * 2 ^ 507)), ((226384794385741421639761120431783231036665508467212502702068250518908550918582097240225684236082629042783170722923102630331968889166695046349895957715390101 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS004G028082F00AtanShifted : QI := ⟨((70583435491579705490990556423059025079817825710342274052683007834523384551790078077727487344810961187894829067912519865638530378972991127549187254569496681333374311868283 : Rat) / (477313995361328125 * 2 ^ 507)), ((70583435491770349746524871195938914548554869423013431190349168157116550566684488026482950300151523601848304166977951598169141273751085649927067288683139492766343288445061 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS004G028082F00AtanPositive : QI := ⟨((243562790887088386825374117354752796293044425470811527548363157237206056233780757912761379502635576977126804692584943020025156896004395244809040729690001568207573266081659 : Rat) / (477313995361328125 * 2 ^ 507)), ((243562790887279031081908390623269904393337622408130031717086708516857665807718373018824041533354886714517216242583672500757683553359298736632790659373234003189853111834757 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS004G028082F00AtanValue : QI := ⟨((1339056180043 : Rat) / 1099511627776), ((1339056180045 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_ecb5f1145354db28 : q11EdgeS004G028082F00AtanSeries.lo = N3.frac (226384794383742371735043753876995369896171864681385056275966072375428092499712040740077815308148154718727215972042095665106078483777302795163506497675030891) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G028082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a8bdde4fe1aa4f5a : q11EdgeS004G028082F00AtanSeries.hi = N3.frac (226384794385741421639761120431783231036665508467212502702068250518908550918582097240225684236082629042783170722923102630331968889166695046349895957715390101) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G028082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082F00AtanSeries_exact : atser q11EdgeS004G028082F00AtanRatio = q11EdgeS004G028082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G028082F00AtanRatio q11EdgeS004G028082F00AtanDown q11EdgeS004G028082F00AtanUp q11EdgeS004G028082F00AtanH0 q11EdgeS004G028082F00AtanP6 q11EdgeS004G028082F00AtanSeries
    q11EdgeS004G028082F00AtanDown_exact q11EdgeS004G028082F00AtanUp_exact q11EdgeS004G028082F00AtanH0_exact q11EdgeS004G028082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G028082F00AtanDown = N3.frac (59579502981) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G028082F00AtanUp = N3.frac (119159005963) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G028082F00AtanH0 = N3.frac (967091047819898557382362696600583140241796521524893110802448831970428135339128889903479992470356894654303653272894658293) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_fc7eeed14dfba6c5
  have hBridge7 : q11EdgeS004G028082F00AtanP6 = N3.frac (2000610351188134637793713247446583635843456739564491712885579127572961012657726238617871362504075627536360227267774611183451182161) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_aea1aa1ece00abad
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (59579502981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59579502981 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G028082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (59579502981 : Int) * (967091047819898557382362696600583140241796521524893110802448831970428135339128889903479992470356894654303653272894658293 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (57618803966484059650680077838937641770374456914987799760760863486482091193283901141947607013661486159189987474651617700266769871433 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G028082F00AtanDown * q11EdgeS004G028082F00AtanH0) = N3.frac (57618803966484059650680077838937641770374456914987799760760863486482091193283901141947607013661486159189987474651617700266769871433) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (59579502981 : Int) * (2000610351188134637793713247446583635843456739564491712885579127572961012657726238617871362504075627536360227267774611183451182161 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (119195370382432924544259893689302920370001049264227174649616157743144609948637779166415384162186105475452019846390214932240545645429273521941 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G028082F00AtanDown * q11EdgeS004G028082F00AtanP6) = N3.frac (119195370382432924544259893689302920370001049264227174649616157743144609948637779166415384162186105475452019846390214932240545645429273521941) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (119195370382432924544259893689302920370001049264227174649616157743144609948637779166415384162186105475452019846390214932240545645429273521941 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (119195370382432924544259893689302920370001049264227174649616157743144609948637779166415384162186105475452019846390214932240545645429273521941 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G028082F00AtanDown * q11EdgeS004G028082F00AtanP6) / (13 : Rat)) = N3.frac (119195370382432924544259893689302920370001049264227174649616157743144609948637779166415384162186105475452019846390214932240545645429273521941) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((57618803966484059650680077838937641770374456914987799760760863486482091193283901141947607013661486159189987474651617700266769871433 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (119195370382432924544259893689302920370001049264227174649616157743144609948637779166415384162186105475452019846390214932240545645429273521941 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (226384794383742371735043753876995369896171864681385056275966072375428092499712040740077815308148154718727215972042095665106078483777302795163506497675030891 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G028082F00AtanDown * q11EdgeS004G028082F00AtanH0) - ((q11EdgeS004G028082F00AtanDown * q11EdgeS004G028082F00AtanP6) / (13 : Rat))) = N3.frac (226384794383742371735043753876995369896171864681385056275966072375428092499712040740077815308148154718727215972042095665106078483777302795163506497675030891) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((57618803966484059650680077838937641770374456914987799760760863486482091193283901141947607013661486159189987474651617700266769871433 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (119195370382432924544259893689302920370001049264227174649616157743144609948637779166415384162186105475452019846390214932240545645429273521941 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (226384794383834152170238227228894450014312627930069957083899527299908296941174262089738266398106294564532099273258193720387798949275128015310487038286925461 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G028082F00AtanDown * q11EdgeS004G028082F00AtanH0) + ((q11EdgeS004G028082F00AtanDown * q11EdgeS004G028082F00AtanP6) / (13 : Rat))) = N3.frac (226384794383834152170238227228894450014312627930069957083899527299908296941174262089738266398106294564532099273258193720387798949275128015310487038286925461) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((119159005963 : Int) * 549755813888 - (59579502981 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS004G028082F00AtanUp - q11EdgeS004G028082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((226384794383834152170238227228894450014312627930069957083899527299908296941174262089738266398106294564532099273258193720387798949275128015310487038286925461 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (226384794385741421639761120431783231036665508467212502702068250518908550918582097240225684236082629042783170722923102630331968889166695046349895957715390101 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G028082F00AtanDown * q11EdgeS004G028082F00AtanH0) + ((q11EdgeS004G028082F00AtanDown * q11EdgeS004G028082F00AtanP6) / (13 : Rat))) + (q11EdgeS004G028082F00AtanUp - q11EdgeS004G028082F00AtanDown)) = N3.frac (226384794385741421639761120431783231036665508467212502702068250518908550918582097240225684236082629042783170722923102630331968889166695046349895957715390101) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G028082F00AtanSeries.lo = N3.frac (226384794383742371735043753876995369896171864681385056275966072375428092499712040740077815308148154718727215972042095665106078483777302795163506497675030891) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ecb5f1145354db28
  have hBridge52 : q11EdgeS004G028082F00AtanSeries.hi = N3.frac (226384794385741421639761120431783231036665508467212502702068250518908550918582097240225684236082629042783170722923102630331968889166695046349895957715390101) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a8bdde4fe1aa4f5a
  have hInt53 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (226384794383742371735043753876995369896171864681385056275966072375428092499712040740077815308148154718727215972042095665106078483777302795163506497675030891 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (226384794383742371735043753876995369896171864681385056275966072375428092499712040740077815308148154718727215972042095665106078483777302795163506497675030891 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G028082F00AtanDown * q11EdgeS004G028082F00AtanH0) - ((q11EdgeS004G028082F00AtanDown * q11EdgeS004G028082F00AtanP6) / (13 : Rat))) = q11EdgeS004G028082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (226384794385741421639761120431783231036665508467212502702068250518908550918582097240225684236082629042783170722923102630331968889166695046349895957715390101 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (226384794385741421639761120431783231036665508467212502702068250518908550918582097240225684236082629042783170722923102630331968889166695046349895957715390101 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G028082F00AtanDown * q11EdgeS004G028082F00AtanH0) + ((q11EdgeS004G028082F00AtanDown * q11EdgeS004G028082F00AtanP6) / (13 : Rat))) + (q11EdgeS004G028082F00AtanUp - q11EdgeS004G028082F00AtanDown)) = q11EdgeS004G028082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_7f8f0b2e8c6d996e : q11EdgeS004G028082F00AtanShifted.lo = N3.frac (70583435491579705490990556423059025079817825710342274052683007834523384551790078077727487344810961187894829067912519865638530378972991127549187254569496681333374311868283) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G028082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_30ea3778bb1746c5 : q11EdgeS004G028082F00AtanShifted.hi = N3.frac (70583435491770349746524871195938914548554869423013431190349168157116550566684488026482950300151523601848304166977951598169141273751085649927067288683139492766343288445061) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G028082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082F00AtanShifted_exact : atanS q11EdgeS004G028082F00AtanReduced = q11EdgeS004G028082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G028082F00AtanReduced q11EdgeS004G028082F00AtanRatio q11EdgeS004G028082F00AtanIndex q11EdgeS004G028082F00AtanSeries q11EdgeS004G028082F00AtanShifted
    q11EdgeS004G028082F00AtanIndex_exact q11EdgeS004G028082F00AtanRatio_exact q11EdgeS004G028082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G028082F00AtanSeries.lo = N3.frac (226384794383742371735043753876995369896171864681385056275966072375428092499712040740077815308148154718727215972042095665106078483777302795163506497675030891) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ecb5f1145354db28
  have hBridge9 : q11EdgeS004G028082F00AtanSeries.hi = N3.frac (226384794385741421639761120431783231036665508467212502702068250518908550918582097240225684236082629042783170722923102630331968889166695046349895957715390101) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a8bdde4fe1aa4f5a
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (226384794383742371735043753876995369896171864681385056275966072375428092499712040740077815308148154718727215972042095665106078483777302795163506497675030891 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (70583435491579705490990556423059025079817825710342274052683007834523384551790078077727487344810961187894829067912519865638530378972991127549187254569496681333374311868283 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G028082F00AtanSeries.lo) = N3.frac (70583435491579705490990556423059025079817825710342274052683007834523384551790078077727487344810961187894829067912519865638530378972991127549187254569496681333374311868283) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (226384794385741421639761120431783231036665508467212502702068250518908550918582097240225684236082629042783170722923102630331968889166695046349895957715390101 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (70583435491770349746524871195938914548554869423013431190349168157116550566684488026482950300151523601848304166977951598169141273751085649927067288683139492766343288445061 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G028082F00AtanSeries.hi) = N3.frac (70583435491770349746524871195938914548554869423013431190349168157116550566684488026482950300151523601848304166977951598169141273751085649927067288683139492766343288445061) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G028082F00AtanShifted.lo = N3.frac (70583435491579705490990556423059025079817825710342274052683007834523384551790078077727487344810961187894829067912519865638530378972991127549187254569496681333374311868283) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7f8f0b2e8c6d996e
  have hBridge21 : q11EdgeS004G028082F00AtanShifted.hi = N3.frac (70583435491770349746524871195938914548554869423013431190349168157116550566684488026482950300151523601848304166977951598169141273751085649927067288683139492766343288445061) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_30ea3778bb1746c5
  have hInt22 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (70583435491579705490990556423059025079817825710342274052683007834523384551790078077727487344810961187894829067912519865638530378972991127549187254569496681333374311868283 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (70583435491579705490990556423059025079817825710342274052683007834523384551790078077727487344810961187894829067912519865638530378972991127549187254569496681333374311868283 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G028082F00AtanSeries.lo) = q11EdgeS004G028082F00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (70583435491770349746524871195938914548554869423013431190349168157116550566684488026482950300151523601848304166977951598169141273751085649927067288683139492766343288445061 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (70583435491770349746524871195938914548554869423013431190349168157116550566684488026482950300151523601848304166977951598169141273751085649927067288683139492766343288445061 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G028082F00AtanSeries.hi) = q11EdgeS004G028082F00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G028082F00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_f058409dac2e8a8e : q11EdgeS004G028082F00AtanPositive.lo = N3.frac (243562790887088386825374117354752796293044425470811527548363157237206056233780757912761379502635576977126804692584943020025156896004395244809040729690001568207573266081659) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G028082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_057fbe190e2eac0e : q11EdgeS004G028082F00AtanPositive.hi = N3.frac (243562790887279031081908390623269904393337622408130031717086708516857665807718373018824041533354886714517216242583672500757683553359298736632790659373234003189853111834757) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G028082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082F00AtanPositive_exact : atanP q11EdgeS004G028082F00AtanMagnitude = q11EdgeS004G028082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G028082F00AtanMagnitude q11EdgeS004G028082F00AtanReduced q11EdgeS004G028082F00AtanShifted q11EdgeS004G028082F00AtanPositive
    q11EdgeS004G028082F00AtanReduced_exact q11EdgeS004G028082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G028082F00AtanMagnitude = N3.frac (14935801534883947894221) (5501670349150000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5501670349150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5501670349149999999999 rfl
  have hInt7 : (1 : Int) * 5501670349150000000000 < (14935801534883947894221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9434131185733947894220 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G028082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G028082F00AtanShifted.lo = N3.frac (70583435491579705490990556423059025079817825710342274052683007834523384551790078077727487344810961187894829067912519865638530378972991127549187254569496681333374311868283) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7f8f0b2e8c6d996e
  have hBridge24 : q11EdgeS004G028082F00AtanShifted.hi = N3.frac (70583435491770349746524871195938914548554869423013431190349168157116550566684488026482950300151523601848304166977951598169141273751085649927067288683139492766343288445061) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_30ea3778bb1746c5
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (70583435491770349746524871195938914548554869423013431190349168157116550566684488026482950300151523601848304166977951598169141273751085649927067288683139492766343288445061 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (243562790887088386825374117354752796293044425470811527548363157237206056233780757912761379502635576977126804692584943020025156896004395244809040729690001568207573266081659 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G028082F00AtanShifted.hi) = N3.frac (243562790887088386825374117354752796293044425470811527548363157237206056233780757912761379502635576977126804692584943020025156896004395244809040729690001568207573266081659) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (70583435491579705490990556423059025079817825710342274052683007834523384551790078077727487344810961187894829067912519865638530378972991127549187254569496681333374311868283 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (243562790887279031081908390623269904393337622408130031717086708516857665807718373018824041533354886714517216242583672500757683553359298736632790659373234003189853111834757 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G028082F00AtanShifted.lo) = N3.frac (243562790887279031081908390623269904393337622408130031717086708516857665807718373018824041533354886714517216242583672500757683553359298736632790659373234003189853111834757) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G028082F00AtanPositive.lo = N3.frac (243562790887088386825374117354752796293044425470811527548363157237206056233780757912761379502635576977126804692584943020025156896004395244809040729690001568207573266081659) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f058409dac2e8a8e
  have hBridge46 : q11EdgeS004G028082F00AtanPositive.hi = N3.frac (243562790887279031081908390623269904393337622408130031717086708516857665807718373018824041533354886714517216242583672500757683553359298736632790659373234003189853111834757) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_057fbe190e2eac0e
  have hInt47 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (243562790887088386825374117354752796293044425470811527548363157237206056233780757912761379502635576977126804692584943020025156896004395244809040729690001568207573266081659 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (243562790887088386825374117354752796293044425470811527548363157237206056233780757912761379502635576977126804692584943020025156896004395244809040729690001568207573266081659 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G028082F00AtanShifted.hi) = q11EdgeS004G028082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (243562790887279031081908390623269904393337622408130031717086708516857665807718373018824041533354886714517216242583672500757683553359298736632790659373234003189853111834757 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (243562790887279031081908390623269904393337622408130031717086708516857665807718373018824041533354886714517216242583672500757683553359298736632790659373234003189853111834757 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G028082F00AtanShifted.lo) = q11EdgeS004G028082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G028082F00AtanValue_exact : atanI q11EdgeS004G028082F00AtanArgument = q11EdgeS004G028082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G028082F00AtanArgument q11EdgeS004G028082F00AtanMagnitude q11EdgeS004G028082F00AtanPositive q11EdgeS004G028082F00AtanValue
    q11EdgeS004G028082F00AtanMagnitude_exact q11EdgeS004G028082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G028082F00AtanArgument = N3.frac (14935801534883947894221) (5501670349150000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5501670349150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5501670349149999999999 rfl
  have hInt7 : (0 : Int) * 5501670349150000000000 ≤ (14935801534883947894221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14935801534883947894221 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G028082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G028082F00AtanPositive.lo = N3.frac (243562790887088386825374117354752796293044425470811527548363157237206056233780757912761379502635576977126804692584943020025156896004395244809040729690001568207573266081659) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f058409dac2e8a8e
  have hBridge10 : q11EdgeS004G028082F00AtanPositive.hi = N3.frac (243562790887279031081908390623269904393337622408130031717086708516857665807718373018824041533354886714517216242583672500757683553359298736632790659373234003189853111834757) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_057fbe190e2eac0e
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1339056180043 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) ≤ (243562790887088386825374117354752796293044425470811527548363157237206056233780757912761379502635576977126804692584943020025156896004395244809040729690001568207573266081659 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 24278837790970103328908061875571343956441816103476390480085411848272261772310620552647544251443968991475375750860658278381968656340802113901829695549572440225656428560384 rfl
  have hInt13 : (243562790887088386825374117354752796293044425470811527548363157237206056233780757912761379502635576977126804692584943020025156896004395244809040729690001568207573266081659 : Int) * 1099511627776 < ((1339056180043 : Int)+1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 175712861336473622982322583053898062255036375308212321328555619613167553303438844134739745935215580648907776764501135610792010457577122595960344139714427559774343571439615 rfl
  have hBridge14 : (rdn q11EdgeS004G028082F00AtanPositive.lo) = N3.frac (1339056180043) 1099511627776 := root129_rdn_cert (1339056180043 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1339056180045 : Int)-1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) < (243562790887279031081908390623269904393337622408130031717086708516857665807718373018824041533354886714517216242583672500757683553359298736632790659373234003189853111834757 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 33902715491670502818126878003629965154969983810461294308593409205405457838885571517198219578042913104746485327598478286810130372940469486416090501012171359772639003410431 rfl
  have hInt17 : (243562790887279031081908390623269904393337622408130031717086708516857665807718373018824041533354886714517216242583672500757683553359298736632790659373234003189853111834757 : Int) * 1099511627776 ≤ (1339056180045 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 166088983635773223493103766925839441056508207601227417500047622256034357236863893170189070608616636535636667187763315602363848740977455223446083334251828640227360996589568 rfl
  have hBridge18 : (rup q11EdgeS004G028082F00AtanPositive.hi) = N3.frac (1339056180045) 1099511627776 := root129_rup_cert (1339056180045 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G028082F00AtanValue.lo = N3.frac (1339056180043) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G028082F00AtanValue.hi = N3.frac (1339056180045) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1339056180043 : Int) * 1099511627776 = (1339056180043 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G028082F00AtanPositive.lo) = q11EdgeS004G028082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1339056180045 : Int) * 1099511627776 = (1339056180045 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G028082F00AtanPositive.hi) = q11EdgeS004G028082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G028082F00 : EV := ⟨⟨((1064198237479 : Rat) / 1099511627776), ((532099118743 : Rat) / 549755813888)⟩, ⟨((2089545753033 : Rat) / 2199023255552), ((522386438259 : Rat) / 549755813888)⟩, ⟨((1339056180043 : Rat) / 1099511627776), ((1339056180045 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G028082F00AtU_exact : edge q11EdgeS004G028082F00U q11EdgeS004G028082Y = q11EdgeS004G028082F00 := by
  refine q11Edge082_exact q11EdgeS004G028082F00U q11EdgeS004G028082Y q11EdgeS004G028082F00LogArgument q11EdgeS004G028082F00AtanArgument q11EdgeS004G028082F00LogValue q11EdgeS004G028082F00AtanValue q11EdgeS004G028082F00
    q11EdgeS004G028082F00LogArgument_exact q11EdgeS004G028082F00AtanArgument_exact q11EdgeS004G028082F00LogValue_exact q11EdgeS004G028082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G028082F00U = N3.frac (14935801534883947894221) (6154378315848907645000) := rfl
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
  have hInt16 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt17 : 0 < (6154378315848907645000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6154378315848907644999 rfl
  have hInt18 : (0 : Int) * 6154378315848907645000 ≤ (14935801534883947894221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14935801534883947894221 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G028082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1230875663169781529 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1230875663169781528 rfl
  have hInt22 : (0 : Int) * 1230875663169781529 ≤ (1100334069830000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1100334069830000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G028082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G028082F00LogValue.lo = N3.frac (2089545753033) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G028082F00LogValue.hi = N3.frac (522386438259) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2089545753033 : Int) * (2199023255552 : Int) = (2089545753033 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082F00LogValue.lo) = N3.frac (2089545753033) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (522386438259 : Int) * (549755813888 : Int) = (522386438259 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082F00LogValue.hi) = N3.frac (522386438259) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G028082F00AtanValue.lo = N3.frac (1339056180043) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G028082F00AtanValue.hi = N3.frac (1339056180045) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2089545753033 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-109477502519 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082F00LogValue.lo) - (1 : Rat)) = N3.frac (-109477502519) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (6154378315848907645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (13533621040016699808050881495040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (14935801534883947894221 : Int) * (-109477502519 : Int) * (13533621040016699808050881495040000 : Int) = (-1635134250158541471962244273042699 : Int) * 6154378315848907645000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G028082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082F00LogValue.lo) - (1 : Rat))) = N3.frac (-1635134250158541471962244273042699) (13533621040016699808050881495040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1230875663169781529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (10573141437513046725039751168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1100334069830000000 : Int) * (1339056180043 : Int) * (10573141437513046725039751168 : Int) = (11511008877482245425021015625 : Int) * 1230875663169781529 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G028082Y * q11EdgeS004G028082F00AtanValue.lo) = N3.frac (11511008877482245425021015625) (10573141437513046725039751168) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (13533621040016699808050881495040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (10573141437513046725039751168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (13533621040016699808050881495040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1635134250158541471962244273042699 : Int) * 10573141437513046725039751168 + (11511008877482245425021015625 : Int) * 13533621040016699808050881495040000) * (13533621040016699808050881495040000 : Int) = (13098957113018732672064655726957301 : Int) * 13533621040016699808050881495040000 * 10573141437513046725039751168 := rfl
  have hBridge57 : ((q11EdgeS004G028082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G028082Y * q11EdgeS004G028082F00AtanValue.lo)) = N3.frac (13098957113018732672064655726957301) (13533621040016699808050881495040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((522386438259 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-27369375629 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082F00LogValue.hi) - (1 : Rat)) = N3.frac (-27369375629) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (6154378315848907645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (3383405260004174952012720373760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (14935801534883947894221 : Int) * (-27369375629 : Int) * (3383405260004174952012720373760000 : Int) = (-408783562528433516839398107340009 : Int) * 6154378315848907645000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS004G028082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082F00LogValue.hi) - (1 : Rat))) = N3.frac (-408783562528433516839398107340009) (3383405260004174952012720373760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1230875663169781529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (10573141437513046725039751168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1100334069830000000 : Int) * (1339056180045 : Int) * (10573141437513046725039751168 : Int) = (11511008877499438144862109375 : Int) * 1230875663169781529 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G028082Y * q11EdgeS004G028082F00AtanValue.hi) = N3.frac (11511008877499438144862109375) (10573141437513046725039751168) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (3383405260004174952012720373760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (10573141437513046725039751168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (3383405260004174952012720373760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-408783562528433516839398107340009 : Int) * 10573141437513046725039751168 + (11511008877499438144862109375 : Int) * 3383405260004174952012720373760000) * (3383405260004174952012720373760000 : Int) = (3274739278271386689516476892659991 : Int) * 3383405260004174952012720373760000 * 10573141437513046725039751168 := rfl
  have hBridge77 : ((q11EdgeS004G028082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G028082Y * q11EdgeS004G028082F00AtanValue.hi)) = N3.frac (3274739278271386689516476892659991) (3383405260004174952012720373760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (13533621040016699808050881495040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1064198237479 : Int) * 13533621040016699808050881495040000 ≤ (13098957113018732672064655726957301 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8757496988417919689998145553432576 rfl
  have hInt80 : (13098957113018732672064655726957301 : Int) * 1099511627776 < ((1064198237479 : Int)+1) * 13533621040016699808050881495040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4776124051598780118052735941607423 rfl
  have hBridge81 : (rdn ((q11EdgeS004G028082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G028082Y * q11EdgeS004G028082F00AtanValue.lo))) = N3.frac (1064198237479) 1099511627776 := root129_rdn_cert (1064198237479 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (3383405260004174952012720373760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1064198237486 : Int)-1) * 3383405260004174952012720373760000 < (3274739278271386689516476892659991 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 254658801479947565734688525910015 rfl
  have hInt84 : (3274739278271386689516476892659991 : Int) * 1099511627776 ≤ (1064198237486 : Int) * 3383405260004174952012720373760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3128746458524227386278031847849984 rfl
  have hBridge85 : (rup ((q11EdgeS004G028082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G028082Y * q11EdgeS004G028082F00AtanValue.hi))) = N3.frac (1064198237486) 1099511627776 := root129_rup_cert (1064198237486 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G028082F00.g.lo = N3.frac (1064198237479) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1064198237479 : Int) * 1099511627776 = (1064198237479 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G028082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G028082Y * q11EdgeS004G028082F00AtanValue.lo))) = q11EdgeS004G028082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G028082F00.g.hi = N3.frac (532099118743) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1064198237486 : Int) * 549755813888 = (532099118743 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G028082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G028082Y * q11EdgeS004G028082F00AtanValue.hi))) = q11EdgeS004G028082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G028082F00.l.lo = N3.frac (2089545753033) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2089545753033 : Int) * 2199023255552 = (2089545753033 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082F00LogValue.lo) = q11EdgeS004G028082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G028082F00.l.hi = N3.frac (522386438259) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (522386438259 : Int) * 549755813888 = (522386438259 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082F00LogValue.hi) = q11EdgeS004G028082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G028082F00.a.lo = N3.frac (1339056180043) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1339056180043 : Int) * 1099511627776 = (1339056180043 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G028082F00AtanValue.lo = q11EdgeS004G028082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G028082F00.a.hi = N3.frac (1339056180045) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1339056180045 : Int) * 1099511627776 = (1339056180045 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G028082F00AtanValue.hi = q11EdgeS004G028082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G028082F00_exact : edge (q11EdgeS004G028082X + frequencyEdge 0) q11EdgeS004G028082Y = q11EdgeS004G028082F00 := by
  rw [q11EdgeS004G028082F00U_exact]
  exact q11EdgeS004G028082F00AtU_exact

end Li2Lean.P0.Q11Data
end
