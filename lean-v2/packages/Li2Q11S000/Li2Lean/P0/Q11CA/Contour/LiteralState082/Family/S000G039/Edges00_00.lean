/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G039.Coordinates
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
def q11EdgeS000G039082P00U : Rat := ((10780162247893386217551 : Rat) / 5004592084224422245000)
def q11EdgeS000G039082P00LogArgument : Rat := ((116332304835312249233687476927904082700437601 : Rat) / 25045941929481746637651382504050840025000000)
def q11EdgeS000G039082P00AtanArgument : Rat := ((10780162247893386217551 : Rat) / 346996749850000000000)
theorem q11EdgeS000G039082P00U_exact : q11EdgeS000G039082X - pinnedEdge 0 = q11EdgeS000G039082P00U := by
  have hBridge1 : q11EdgeS000G039082X = N3.frac (12031310268949491778801) (5004592084224422245000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5004592084224422245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5004592084224422245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031310268949491778801 : Int) * 32 - (8 : Int) * 5004592084224422245000) * (5004592084224422245000 : Int) = (10780162247893386217551 : Int) * 5004592084224422245000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G039082X - pinnedEdge 0) = N3.frac (10780162247893386217551) (5004592084224422245000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G039082P00U = N3.frac (10780162247893386217551) (5004592084224422245000) := rfl
  have hInt9 : (5004592084224422245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5004592084224422245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10780162247893386217551 : Int) * 5004592084224422245000 = (10780162247893386217551 : Int) * 5004592084224422245000 := rfl
  have hBridge12 : (q11EdgeS000G039082X - pinnedEdge 0) = q11EdgeS000G039082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G039082P00LogArgument_exact : q11EdgeS000G039082P00U ^ 2 + q11EdgeS000G039082Y ^ 2 = q11EdgeS000G039082P00LogArgument := by
  have hBridge1 : q11EdgeS000G039082P00U = N3.frac (10780162247893386217551) (5004592084224422245000) := rfl
  have hInt2 : (5004592084224422245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5004592084224422245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25045941929481746637651382504050840025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10780162247893386217551 : Int) * (10780162247893386217551 : Int) * (25045941929481746637651382504050840025000000 : Int) = (116211898090905785758664976927904082700437601 : Int) * 5004592084224422245000 * 5004592084224422245000 := rfl
  have hBridge6 : (q11EdgeS000G039082P00U * q11EdgeS000G039082P00U) = N3.frac (116211898090905785758664976927904082700437601) (25045941929481746637651382504050840025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P00U ^ 2) = (q11EdgeS000G039082P00U * q11EdgeS000G039082P00U) := pow_two q11EdgeS000G039082P00U
  have hBridge8 : (q11EdgeS000G039082P00U ^ 2) = N3.frac (116211898090905785758664976927904082700437601) (25045941929481746637651382504050840025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082Y = N3.frac (69399349970000000) (1000918416844884449) := rfl
  have hInt10 : (1000918416844884449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000918416844884449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1001837677179269865506055300162033601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (69399349970000000 : Int) * (69399349970000000 : Int) * (1001837677179269865506055300162033601 : Int) = (4816269776258539000900000000000000 : Int) * 1000918416844884449 * 1000918416844884449 := rfl
  have hBridge14 : (q11EdgeS000G039082Y * q11EdgeS000G039082Y) = N3.frac (4816269776258539000900000000000000) (1001837677179269865506055300162033601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G039082Y ^ 2) = (q11EdgeS000G039082Y * q11EdgeS000G039082Y) := pow_two q11EdgeS000G039082Y
  have hBridge16 : (q11EdgeS000G039082Y ^ 2) = N3.frac (4816269776258539000900000000000000) (1001837677179269865506055300162033601) := hBridge15.trans hBridge14
  have hInt17 : (25045941929481746637651382504050840025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1001837677179269865506055300162033601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25045941929481746637651382504050840025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((116211898090905785758664976927904082700437601 : Int) * 1001837677179269865506055300162033601 + (4816269776258539000900000000000000 : Int) * 25045941929481746637651382504050840025000000) * (25045941929481746637651382504050840025000000 : Int) = (116332304835312249233687476927904082700437601 : Int) * 25045941929481746637651382504050840025000000 * 1001837677179269865506055300162033601 := rfl
  have hBridge21 : ((q11EdgeS000G039082P00U ^ 2) + (q11EdgeS000G039082Y ^ 2)) = N3.frac (116332304835312249233687476927904082700437601) (25045941929481746637651382504050840025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G039082P00LogArgument = N3.frac (116332304835312249233687476927904082700437601) (25045941929481746637651382504050840025000000) := rfl
  have hInt23 : (25045941929481746637651382504050840025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25045941929481746637651382504050840025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (116332304835312249233687476927904082700437601 : Int) * 25045941929481746637651382504050840025000000 = (116332304835312249233687476927904082700437601 : Int) * 25045941929481746637651382504050840025000000 := rfl
  have hBridge26 : ((q11EdgeS000G039082P00U ^ 2) + (q11EdgeS000G039082Y ^ 2)) = q11EdgeS000G039082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G039082P00AtanArgument_exact : q11EdgeS000G039082P00U / q11EdgeS000G039082Y = q11EdgeS000G039082P00AtanArgument := by
  have hBridge1 : q11EdgeS000G039082P00U = N3.frac (10780162247893386217551) (5004592084224422245000) := rfl
  have hBridge2 : q11EdgeS000G039082Y = N3.frac (69399349970000000) (1000918416844884449) := rfl
  have hInt3 : (5004592084224422245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000918416844884449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (346996749850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (69399349970000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10780162247893386217551 : Int) * 1000918416844884449 * (346996749850000000000 : Int) = (10780162247893386217551 : Int) * 5004592084224422245000 * (69399349970000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G039082P00U / q11EdgeS000G039082Y) = N3.frac (10780162247893386217551) (346996749850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G039082P00AtanArgument = N3.frac (10780162247893386217551) (346996749850000000000) := rfl
  have hInt10 : (346996749850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (346996749850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (10780162247893386217551 : Int) * 346996749850000000000 = (10780162247893386217551 : Int) * 346996749850000000000 := rfl
  have hBridge13 : (q11EdgeS000G039082P00U / q11EdgeS000G039082Y) = q11EdgeS000G039082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G039082P00LogK : Int := 2
def q11EdgeS000G039082P00LogDown : Rat := ((1276740980759 : Rat) / 1099511627776)
def q11EdgeS000G039082P00LogUp : Rat := ((159592622595 : Rat) / 137438953472)
def q11EdgeS000G039082P00LogY : Rat := ((177229352983 : Rat) / 2376252608535)
theorem q11EdgeS000G039082P00LogK_exact : logRed q11EdgeS000G039082P00LogArgument = q11EdgeS000G039082P00LogK := by
  have hBridge1 : q11EdgeS000G039082P00LogArgument = N3.frac (116332304835312249233687476927904082700437601) (25045941929481746637651382504050840025000000) := rfl
  have hInt2 : (25045941929481746637651382504050840025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (980816783449876034134574745170655342322401 : Int) * 116332304835312249233687476927904082700437601 + (-4555655257891209392020958498209139009651933 : Int) * 25045941929481746637651382504050840025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G039082P00LogArgument.num = (116332304835312249233687476927904082700437601 : Int) ∧ q11EdgeS000G039082P00LogArgument.den = (25045941929481746637651382504050840025000000 : Nat) := N3.canonical hInt2 (980816783449876034134574745170655342322401) (-4555655257891209392020958498209139009651933) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 116332304835312249233687476927904082700437601 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (116332304835312249233687476927904082700437601 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 116332304835312249233687476927904082700437601 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25045941929481746637651382504050840025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25045941929481746637651382504050840025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25045941929481746637651382504050840025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (25045941929481746637651382504050840025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (100183767717926986550605530016203360100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (116332304835312249233687476927904082700437601 : Int) * 1 * (100183767717926986550605530016203360100000000 : Int) = (116332304835312249233687476927904082700437601 : Int) * 25045941929481746637651382504050840025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G039082P00LogArgument / pow2z (2 : Int)) = N3.frac (116332304835312249233687476927904082700437601) (100183767717926986550605530016203360100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (100183767717926986550605530016203360100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100183767717926986550605530016203360099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (116332304835312249233687476927904082700437601 : Int) * 3 ≤ (4 : Int) * 100183767717926986550605530016203360100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51738156365771198501359689281101192298687197 rfl
  have hBridge42 : (q11EdgeS000G039082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (100183767717926986550605530016203360100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100183767717926986550605530016203360099999999 rfl
  have hInt45 : (2 : Int) * 100183767717926986550605530016203360100000000 ≤ (116332304835312249233687476927904082700437601 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 148629379070082774599851370751305527901312803 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G039082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G039082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G039082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 116332304835312249233687476927904082700437601 : Int) - (Nat.log2 25045941929481746637651382504050840025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G039082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS000G039082P00LogDown_exact : rdn (q11EdgeS000G039082P00LogArgument / pow2z q11EdgeS000G039082P00LogK) = q11EdgeS000G039082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G039082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G039082P00LogK]
  have hBridge8 : pow2z q11EdgeS000G039082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082P00LogArgument = N3.frac (116332304835312249233687476927904082700437601) (25045941929481746637651382504050840025000000) := rfl
  have hInt10 : (25045941929481746637651382504050840025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100183767717926986550605530016203360100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (116332304835312249233687476927904082700437601 : Int) * 1 * (100183767717926986550605530016203360100000000 : Int) = (116332304835312249233687476927904082700437601 : Int) * 25045941929481746637651382504050840025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G039082P00LogArgument / pow2z q11EdgeS000G039082P00LogK) = N3.frac (116332304835312249233687476927904082700437601) (100183767717926986550605530016203360100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100183767717926986550605530016203360100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1276740980759 : Int) * 100183767717926986550605530016203360100000000 ≤ (116332304835312249233687476927904082700437601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 90062685190019593649770630289020147126405376 rfl
  have hInt18 : (116332304835312249233687476927904082700437601 : Int) * 1099511627776 < ((1276740980759 : Int)+1) * 100183767717926986550605530016203360100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10121082527907392900834899727183212973594623 rfl
  have hBridge19 : (rdn (q11EdgeS000G039082P00LogArgument / pow2z q11EdgeS000G039082P00LogK)) = N3.frac (1276740980759) 1099511627776 := root129_rdn_cert (1276740980759 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G039082P00LogDown = N3.frac (1276740980759) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1276740980759 : Int) * 1099511627776 = (1276740980759 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G039082P00LogArgument / pow2z q11EdgeS000G039082P00LogK)) = q11EdgeS000G039082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G039082P00LogUp_exact : rup (q11EdgeS000G039082P00LogArgument / pow2z q11EdgeS000G039082P00LogK) = q11EdgeS000G039082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G039082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G039082P00LogK]
  have hBridge8 : pow2z q11EdgeS000G039082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082P00LogArgument = N3.frac (116332304835312249233687476927904082700437601) (25045941929481746637651382504050840025000000) := rfl
  have hInt10 : (25045941929481746637651382504050840025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100183767717926986550605530016203360100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (116332304835312249233687476927904082700437601 : Int) * 1 * (100183767717926986550605530016203360100000000 : Int) = (116332304835312249233687476927904082700437601 : Int) * 25045941929481746637651382504050840025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G039082P00LogArgument / pow2z q11EdgeS000G039082P00LogK) = N3.frac (116332304835312249233687476927904082700437601) (100183767717926986550605530016203360100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100183767717926986550605530016203360100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1276740980760 : Int)-1) * 100183767717926986550605530016203360100000000 < (116332304835312249233687476927904082700437601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 90062685190019593649770630289020147126405375 rfl
  have hInt18 : (116332304835312249233687476927904082700437601 : Int) * 1099511627776 ≤ (1276740980760 : Int) * 100183767717926986550605530016203360100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10121082527907392900834899727183212973594624 rfl
  have hBridge19 : (rup (q11EdgeS000G039082P00LogArgument / pow2z q11EdgeS000G039082P00LogK)) = N3.frac (1276740980760) 1099511627776 := root129_rup_cert (1276740980760 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G039082P00LogUp = N3.frac (159592622595) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1276740980760 : Int) * 137438953472 = (159592622595 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G039082P00LogArgument / pow2z q11EdgeS000G039082P00LogK)) = q11EdgeS000G039082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G039082P00LogY_exact : logCoordinate q11EdgeS000G039082P00LogDown = q11EdgeS000G039082P00LogY := by
  have hBridge1 : q11EdgeS000G039082P00LogDown = N3.frac (1276740980759) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1276740980759 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (177229352983 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G039082P00LogDown - (1 : Rat)) = N3.frac (177229352983) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1276740980759 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2376252608535 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G039082P00LogDown + (1 : Rat)) = N3.frac (2376252608535) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2376252608535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2376252608535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (177229352983 : Int) * 1099511627776 * (2376252608535 : Int) = (177229352983 : Int) * 1099511627776 * (2376252608535 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G039082P00LogDown - (1 : Rat)) / (q11EdgeS000G039082P00LogDown + (1 : Rat))) = N3.frac (177229352983) (2376252608535) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G039082P00LogDown = ((q11EdgeS000G039082P00LogDown - (1 : Rat)) / (q11EdgeS000G039082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G039082P00LogDown = N3.frac (177229352983) (2376252608535) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G039082P00LogY = N3.frac (177229352983) (2376252608535) := rfl
  have hInt23 : (2376252608535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2376252608535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (177229352983 : Int) * 2376252608535 = (177229352983 : Int) * 2376252608535 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G039082P00LogDown = q11EdgeS000G039082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G039082P00LogH0 : Rat := ((442816732829956688889909967383850668672652887512473715196822187527175242621873486340192037426716834212901859802616489196255068 : Rat) / 441994424877203829473385485630650596057673287313402050614235441806859437920341233267965571212561111014490717393933663798828125)
def q11EdgeS000G039082P00LogH1 : Rat := ((26179610839827144180737186890728826501213164859231638740618446223357169211961586420843667534923062287 : Rat) / 78276532345213356775828383639945033796741151702798023015191684862156971594120916699480715249717578125)
def q11EdgeS000G039082P00LogH2 : Rat := ((2783594825015992938139603509562222619111520646787057675191351184782887709408 : Rat) / 13862653398158842403464753383161656234451188298329142707422898378764168328125)
def q11EdgeS000G039082P00LogH3 : Rat := ((352246405333404882428432284772747981908231296237847 : Rat) / 2455054579959767100521481451967417975753281549798125)
def q11EdgeS000G039082P00LogH4 : Rat := ((6932781471921362978032564 : Rat) / 62112341055263311503308475)
def q11EdgeS000G039082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G039082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G039082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G039082P00LogP1 : Rat := ((31410243558772810998289 : Rat) / 5646576459569391954846225)
def q11EdgeS000G039082P00LogP2 : Rat := ((986603400421428862725714459383600440760927521 : Rat) / 31883825713763209097681577298278155529263396750625)
def q11EdgeS000G039082P00LogP3 : Rat := ((30989453103150538379380645361512045728203886484814712522289584011569 : Rat) / 180034459716348602642399394586515016031833614264014840356141537386547640625)
def q11EdgeS000G039082P00LogP4 : Rat := ((973386269723126297824248592452333280229072745727926452304127630633430142306429172215205441 : Rat) / 1016578342145628010075693294025260179178456515620753545651840063144895734988583333759489808437890625)
def q11EdgeS000G039082P00LogP5 : Rat := ((30574299808768721854680028817118055120788631768755141564410320268504625605288629574248104154339303896404434490449 : Rat) / 5740187336067582200953058254943514234515237497576650007977083659829343349614821211272280145617676766421957368752385244140625)
def q11EdgeS000G039082P00LogP6 : Rat := ((960346203632366532705058925036570595640068324884038121997071385033707703512036298054412092906804564376322293391668373233792394725841761 : Rat) / 32412406685357547777416011440339740101404764782017402137747458669268922020655364905477096782372638141207004916297519136027460861241359722754150390625)
theorem q11EdgeS000G039082P00LogH6_exact : hsum (q11EdgeS000G039082P00LogY ^ 2) 6 0 = q11EdgeS000G039082P00LogH6 := by
  have hBridge1 : q11EdgeS000G039082P00LogY = N3.frac (177229352983) (2376252608535) := rfl
  have hInt2 : (2376252608535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2376252608535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5646576459569391954846225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (177229352983 : Int) * (177229352983 : Int) * (5646576459569391954846225 : Int) = (31410243558772810998289 : Int) * 2376252608535 * 2376252608535 := rfl
  have hBridge6 : (q11EdgeS000G039082P00LogY * q11EdgeS000G039082P00LogY) = N3.frac (31410243558772810998289) (5646576459569391954846225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P00LogY ^ 2) = (q11EdgeS000G039082P00LogY * q11EdgeS000G039082P00LogY) := pow_two q11EdgeS000G039082P00LogY
  have hBridge8 : (q11EdgeS000G039082P00LogY ^ 2) = N3.frac (31410243558772810998289) (5646576459569391954846225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G039082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G039082P00LogH5_exact : hsum (q11EdgeS000G039082P00LogY ^ 2) 5 1 = q11EdgeS000G039082P00LogH5 := by
  have hBridge1 : q11EdgeS000G039082P00LogY = N3.frac (177229352983) (2376252608535) := rfl
  have hInt2 : (2376252608535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2376252608535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5646576459569391954846225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (177229352983 : Int) * (177229352983 : Int) * (5646576459569391954846225 : Int) = (31410243558772810998289 : Int) * 2376252608535 * 2376252608535 := rfl
  have hBridge6 : (q11EdgeS000G039082P00LogY * q11EdgeS000G039082P00LogY) = N3.frac (31410243558772810998289) (5646576459569391954846225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P00LogY ^ 2) = (q11EdgeS000G039082P00LogY * q11EdgeS000G039082P00LogY) := pow_two q11EdgeS000G039082P00LogY
  have hBridge8 : (q11EdgeS000G039082P00LogY ^ 2) = N3.frac (31410243558772810998289) (5646576459569391954846225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G039082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5646576459569391954846225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31410243558772810998289 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5646576459569391954846225 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G039082P00LogY ^ 2) * q11EdgeS000G039082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G039082P00LogY ^ 2) * q11EdgeS000G039082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G039082P00LogY ^ 2) * q11EdgeS000G039082P00LogH6)) = q11EdgeS000G039082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G039082P00LogY ^ 2) 5 0 q11EdgeS000G039082P00LogH6 q11EdgeS000G039082P00LogH5 q11EdgeS000G039082P00LogH6_exact hBridge32
theorem q11EdgeS000G039082P00LogH4_exact : hsum (q11EdgeS000G039082P00LogY ^ 2) 4 2 = q11EdgeS000G039082P00LogH4 := by
  have hBridge1 : q11EdgeS000G039082P00LogY = N3.frac (177229352983) (2376252608535) := rfl
  have hInt2 : (2376252608535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2376252608535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5646576459569391954846225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (177229352983 : Int) * (177229352983 : Int) * (5646576459569391954846225 : Int) = (31410243558772810998289 : Int) * 2376252608535 * 2376252608535 := rfl
  have hBridge6 : (q11EdgeS000G039082P00LogY * q11EdgeS000G039082P00LogY) = N3.frac (31410243558772810998289) (5646576459569391954846225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P00LogY ^ 2) = (q11EdgeS000G039082P00LogY * q11EdgeS000G039082P00LogY) := pow_two q11EdgeS000G039082P00LogY
  have hBridge8 : (q11EdgeS000G039082P00LogY ^ 2) = N3.frac (31410243558772810998289) (5646576459569391954846225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082P00LogH4 = N3.frac (6932781471921362978032564) (62112341055263311503308475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G039082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5646576459569391954846225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (62112341055263311503308475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31410243558772810998289 : Int) * (1 : Int) * (62112341055263311503308475 : Int) = (31410243558772810998289 : Int) * 5646576459569391954846225 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G039082P00LogY ^ 2) * q11EdgeS000G039082P00LogH5) = N3.frac (31410243558772810998289) (62112341055263311503308475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (62112341055263311503308475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (62112341055263311503308475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 62112341055263311503308475 + (31410243558772810998289 : Int) * 9) * (62112341055263311503308475 : Int) = (6932781471921362978032564 : Int) * 9 * 62112341055263311503308475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G039082P00LogY ^ 2) * q11EdgeS000G039082P00LogH5)) = N3.frac (6932781471921362978032564) (62112341055263311503308475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (62112341055263311503308475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (62112341055263311503308475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6932781471921362978032564 : Int) * 62112341055263311503308475 = (6932781471921362978032564 : Int) * 62112341055263311503308475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G039082P00LogY ^ 2) * q11EdgeS000G039082P00LogH5)) = q11EdgeS000G039082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G039082P00LogY ^ 2) 4 1 q11EdgeS000G039082P00LogH5 q11EdgeS000G039082P00LogH4 q11EdgeS000G039082P00LogH5_exact hBridge32
theorem q11EdgeS000G039082P00LogH3_exact : hsum (q11EdgeS000G039082P00LogY ^ 2) 3 3 = q11EdgeS000G039082P00LogH3 := by
  have hBridge1 : q11EdgeS000G039082P00LogY = N3.frac (177229352983) (2376252608535) := rfl
  have hInt2 : (2376252608535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2376252608535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5646576459569391954846225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (177229352983 : Int) * (177229352983 : Int) * (5646576459569391954846225 : Int) = (31410243558772810998289 : Int) * 2376252608535 * 2376252608535 := rfl
  have hBridge6 : (q11EdgeS000G039082P00LogY * q11EdgeS000G039082P00LogY) = N3.frac (31410243558772810998289) (5646576459569391954846225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P00LogY ^ 2) = (q11EdgeS000G039082P00LogY * q11EdgeS000G039082P00LogY) := pow_two q11EdgeS000G039082P00LogY
  have hBridge8 : (q11EdgeS000G039082P00LogY ^ 2) = N3.frac (31410243558772810998289) (5646576459569391954846225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082P00LogH3 = N3.frac (352246405333404882428432284772747981908231296237847) (2455054579959767100521481451967417975753281549798125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G039082P00LogH4 = N3.frac (6932781471921362978032564) (62112341055263311503308475) := rfl
  have hInt19 : (5646576459569391954846225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (62112341055263311503308475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (350722082851395300074497350281059710821897364256875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31410243558772810998289 : Int) * (6932781471921362978032564 : Int) * (350722082851395300074497350281059710821897364256875 : Int) = (217760354572797479133562070241181583761990282996 : Int) * 5646576459569391954846225 * 62112341055263311503308475 := rfl
  have hBridge23 : ((q11EdgeS000G039082P00LogY ^ 2) * q11EdgeS000G039082P00LogH4) = N3.frac (217760354572797479133562070241181583761990282996) (350722082851395300074497350281059710821897364256875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (350722082851395300074497350281059710821897364256875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2455054579959767100521481451967417975753281549798125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 350722082851395300074497350281059710821897364256875 + (217760354572797479133562070241181583761990282996 : Int) * 7) * (2455054579959767100521481451967417975753281549798125 : Int) = (352246405333404882428432284772747981908231296237847 : Int) * 7 * 350722082851395300074497350281059710821897364256875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G039082P00LogY ^ 2) * q11EdgeS000G039082P00LogH4)) = N3.frac (352246405333404882428432284772747981908231296237847) (2455054579959767100521481451967417975753281549798125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2455054579959767100521481451967417975753281549798125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2455054579959767100521481451967417975753281549798125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (352246405333404882428432284772747981908231296237847 : Int) * 2455054579959767100521481451967417975753281549798125 = (352246405333404882428432284772747981908231296237847 : Int) * 2455054579959767100521481451967417975753281549798125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G039082P00LogY ^ 2) * q11EdgeS000G039082P00LogH4)) = q11EdgeS000G039082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G039082P00LogY ^ 2) 3 2 q11EdgeS000G039082P00LogH4 q11EdgeS000G039082P00LogH3 q11EdgeS000G039082P00LogH4_exact hBridge32
theorem q11EdgeS000G039082P00LogH2_exact : hsum (q11EdgeS000G039082P00LogY ^ 2) 2 4 = q11EdgeS000G039082P00LogH2 := by
  have hBridge1 : q11EdgeS000G039082P00LogY = N3.frac (177229352983) (2376252608535) := rfl
  have hInt2 : (2376252608535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2376252608535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5646576459569391954846225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (177229352983 : Int) * (177229352983 : Int) * (5646576459569391954846225 : Int) = (31410243558772810998289 : Int) * 2376252608535 * 2376252608535 := rfl
  have hBridge6 : (q11EdgeS000G039082P00LogY * q11EdgeS000G039082P00LogY) = N3.frac (31410243558772810998289) (5646576459569391954846225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P00LogY ^ 2) = (q11EdgeS000G039082P00LogY * q11EdgeS000G039082P00LogY) := pow_two q11EdgeS000G039082P00LogY
  have hBridge8 : (q11EdgeS000G039082P00LogY ^ 2) = N3.frac (31410243558772810998289) (5646576459569391954846225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082P00LogH2 = N3.frac (2783594825015992938139603509562222619111520646787057675191351184782887709408) (13862653398158842403464753383161656234451188298329142707422898378764168328125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G039082P00LogH3 = N3.frac (352246405333404882428432284772747981908231296237847) (2455054579959767100521481451967417975753281549798125) := rfl
  have hInt19 : (5646576459569391954846225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2455054579959767100521481451967417975753281549798125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13862653398158842403464753383161656234451188298329142707422898378764168328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31410243558772810998289 : Int) * (352246405333404882428432284772747981908231296237847 : Int) * (13862653398158842403464753383161656234451188298329142707422898378764168328125 : Int) = (11064145384224457446652832929891372221282987121229133706771509030054043783 : Int) * 5646576459569391954846225 * 2455054579959767100521481451967417975753281549798125 := rfl
  have hBridge23 : ((q11EdgeS000G039082P00LogY ^ 2) * q11EdgeS000G039082P00LogH3) = N3.frac (11064145384224457446652832929891372221282987121229133706771509030054043783) (13862653398158842403464753383161656234451188298329142707422898378764168328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13862653398158842403464753383161656234451188298329142707422898378764168328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13862653398158842403464753383161656234451188298329142707422898378764168328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13862653398158842403464753383161656234451188298329142707422898378764168328125 + (11064145384224457446652832929891372221282987121229133706771509030054043783 : Int) * 5) * (13862653398158842403464753383161656234451188298329142707422898378764168328125 : Int) = (2783594825015992938139603509562222619111520646787057675191351184782887709408 : Int) * 5 * 13862653398158842403464753383161656234451188298329142707422898378764168328125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G039082P00LogY ^ 2) * q11EdgeS000G039082P00LogH3)) = N3.frac (2783594825015992938139603509562222619111520646787057675191351184782887709408) (13862653398158842403464753383161656234451188298329142707422898378764168328125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13862653398158842403464753383161656234451188298329142707422898378764168328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13862653398158842403464753383161656234451188298329142707422898378764168328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2783594825015992938139603509562222619111520646787057675191351184782887709408 : Int) * 13862653398158842403464753383161656234451188298329142707422898378764168328125 = (2783594825015992938139603509562222619111520646787057675191351184782887709408 : Int) * 13862653398158842403464753383161656234451188298329142707422898378764168328125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G039082P00LogY ^ 2) * q11EdgeS000G039082P00LogH3)) = q11EdgeS000G039082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G039082P00LogY ^ 2) 2 3 q11EdgeS000G039082P00LogH3 q11EdgeS000G039082P00LogH2 q11EdgeS000G039082P00LogH3_exact hBridge32
theorem q11EdgeS000G039082P00LogH1_exact : hsum (q11EdgeS000G039082P00LogY ^ 2) 1 5 = q11EdgeS000G039082P00LogH1 := by
  have hBridge1 : q11EdgeS000G039082P00LogY = N3.frac (177229352983) (2376252608535) := rfl
  have hInt2 : (2376252608535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2376252608535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5646576459569391954846225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (177229352983 : Int) * (177229352983 : Int) * (5646576459569391954846225 : Int) = (31410243558772810998289 : Int) * 2376252608535 * 2376252608535 := rfl
  have hBridge6 : (q11EdgeS000G039082P00LogY * q11EdgeS000G039082P00LogY) = N3.frac (31410243558772810998289) (5646576459569391954846225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P00LogY ^ 2) = (q11EdgeS000G039082P00LogY * q11EdgeS000G039082P00LogY) := pow_two q11EdgeS000G039082P00LogY
  have hBridge8 : (q11EdgeS000G039082P00LogY ^ 2) = N3.frac (31410243558772810998289) (5646576459569391954846225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082P00LogH1 = N3.frac (26179610839827144180737186890728826501213164859231638740618446223357169211961586420843667534923062287) (78276532345213356775828383639945033796741151702798023015191684862156971594120916699480715249717578125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G039082P00LogH2 = N3.frac (2783594825015992938139603509562222619111520646787057675191351184782887709408) (13862653398158842403464753383161656234451188298329142707422898378764168328125) := rfl
  have hInt19 : (5646576459569391954846225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13862653398158842403464753383161656234451188298329142707422898378764168328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (78276532345213356775828383639945033796741151702798023015191684862156971594120916699480715249717578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31410243558772810998289 : Int) * (2783594825015992938139603509562222619111520646787057675191351184782887709408 : Int) * (78276532345213356775828383639945033796741151702798023015191684862156971594120916699480715249717578125 : Int) = (87433391422691922127725677413815235632780958298964402221217935971512013921280854350095785017202912 : Int) * 5646576459569391954846225 * 13862653398158842403464753383161656234451188298329142707422898378764168328125 := rfl
  have hBridge23 : ((q11EdgeS000G039082P00LogY ^ 2) * q11EdgeS000G039082P00LogH2) = N3.frac (87433391422691922127725677413815235632780958298964402221217935971512013921280854350095785017202912) (78276532345213356775828383639945033796741151702798023015191684862156971594120916699480715249717578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (78276532345213356775828383639945033796741151702798023015191684862156971594120916699480715249717578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (78276532345213356775828383639945033796741151702798023015191684862156971594120916699480715249717578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 78276532345213356775828383639945033796741151702798023015191684862156971594120916699480715249717578125 + (87433391422691922127725677413815235632780958298964402221217935971512013921280854350095785017202912 : Int) * 3) * (78276532345213356775828383639945033796741151702798023015191684862156971594120916699480715249717578125 : Int) = (26179610839827144180737186890728826501213164859231638740618446223357169211961586420843667534923062287 : Int) * 3 * 78276532345213356775828383639945033796741151702798023015191684862156971594120916699480715249717578125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G039082P00LogY ^ 2) * q11EdgeS000G039082P00LogH2)) = N3.frac (26179610839827144180737186890728826501213164859231638740618446223357169211961586420843667534923062287) (78276532345213356775828383639945033796741151702798023015191684862156971594120916699480715249717578125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (78276532345213356775828383639945033796741151702798023015191684862156971594120916699480715249717578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (78276532345213356775828383639945033796741151702798023015191684862156971594120916699480715249717578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (26179610839827144180737186890728826501213164859231638740618446223357169211961586420843667534923062287 : Int) * 78276532345213356775828383639945033796741151702798023015191684862156971594120916699480715249717578125 = (26179610839827144180737186890728826501213164859231638740618446223357169211961586420843667534923062287 : Int) * 78276532345213356775828383639945033796741151702798023015191684862156971594120916699480715249717578125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G039082P00LogY ^ 2) * q11EdgeS000G039082P00LogH2)) = q11EdgeS000G039082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G039082P00LogY ^ 2) 1 4 q11EdgeS000G039082P00LogH2 q11EdgeS000G039082P00LogH1 q11EdgeS000G039082P00LogH2_exact hBridge32
theorem q11EdgeS000G039082P00LogH0_exact : hsum (q11EdgeS000G039082P00LogY ^ 2) 0 6 = q11EdgeS000G039082P00LogH0 := by
  have hBridge1 : q11EdgeS000G039082P00LogY = N3.frac (177229352983) (2376252608535) := rfl
  have hInt2 : (2376252608535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2376252608535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5646576459569391954846225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (177229352983 : Int) * (177229352983 : Int) * (5646576459569391954846225 : Int) = (31410243558772810998289 : Int) * 2376252608535 * 2376252608535 := rfl
  have hBridge6 : (q11EdgeS000G039082P00LogY * q11EdgeS000G039082P00LogY) = N3.frac (31410243558772810998289) (5646576459569391954846225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P00LogY ^ 2) = (q11EdgeS000G039082P00LogY * q11EdgeS000G039082P00LogY) := pow_two q11EdgeS000G039082P00LogY
  have hBridge8 : (q11EdgeS000G039082P00LogY ^ 2) = N3.frac (31410243558772810998289) (5646576459569391954846225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082P00LogH0 = N3.frac (442816732829956688889909967383850668672652887512473715196822187527175242621873486340192037426716834212901859802616489196255068) (441994424877203829473385485630650596057673287313402050614235441806859437920341233267965571212561111014490717393933663798828125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G039082P00LogH1 = N3.frac (26179610839827144180737186890728826501213164859231638740618446223357169211961586420843667534923062287) (78276532345213356775828383639945033796741151702798023015191684862156971594120916699480715249717578125) := rfl
  have hInt19 : (5646576459569391954846225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (78276532345213356775828383639945033796741151702798023015191684862156971594120916699480715249717578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (441994424877203829473385485630650596057673287313402050614235441806859437920341233267965571212561111014490717393933663798828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31410243558772810998289 : Int) * (26179610839827144180737186890728826501213164859231638740618446223357169211961586420843667534923062287 : Int) * (441994424877203829473385485630650596057673287313402050614235441806859437920341233267965571212561111014490717393933663798828125 : Int) = (822307952752859416524481753200072614979600199071664582586745720315804701532253072226466214155723198411142408682825397426943 : Int) * 5646576459569391954846225 * 78276532345213356775828383639945033796741151702798023015191684862156971594120916699480715249717578125 := rfl
  have hBridge23 : ((q11EdgeS000G039082P00LogY ^ 2) * q11EdgeS000G039082P00LogH1) = N3.frac (822307952752859416524481753200072614979600199071664582586745720315804701532253072226466214155723198411142408682825397426943) (441994424877203829473385485630650596057673287313402050614235441806859437920341233267965571212561111014490717393933663798828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (441994424877203829473385485630650596057673287313402050614235441806859437920341233267965571212561111014490717393933663798828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (441994424877203829473385485630650596057673287313402050614235441806859437920341233267965571212561111014490717393933663798828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 441994424877203829473385485630650596057673287313402050614235441806859437920341233267965571212561111014490717393933663798828125 + (822307952752859416524481753200072614979600199071664582586745720315804701532253072226466214155723198411142408682825397426943 : Int) * 1) * (441994424877203829473385485630650596057673287313402050614235441806859437920341233267965571212561111014490717393933663798828125 : Int) = (442816732829956688889909967383850668672652887512473715196822187527175242621873486340192037426716834212901859802616489196255068 : Int) * 1 * 441994424877203829473385485630650596057673287313402050614235441806859437920341233267965571212561111014490717393933663798828125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G039082P00LogY ^ 2) * q11EdgeS000G039082P00LogH1)) = N3.frac (442816732829956688889909967383850668672652887512473715196822187527175242621873486340192037426716834212901859802616489196255068) (441994424877203829473385485630650596057673287313402050614235441806859437920341233267965571212561111014490717393933663798828125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (441994424877203829473385485630650596057673287313402050614235441806859437920341233267965571212561111014490717393933663798828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (441994424877203829473385485630650596057673287313402050614235441806859437920341233267965571212561111014490717393933663798828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (442816732829956688889909967383850668672652887512473715196822187527175242621873486340192037426716834212901859802616489196255068 : Int) * 441994424877203829473385485630650596057673287313402050614235441806859437920341233267965571212561111014490717393933663798828125 = (442816732829956688889909967383850668672652887512473715196822187527175242621873486340192037426716834212901859802616489196255068 : Int) * 441994424877203829473385485630650596057673287313402050614235441806859437920341233267965571212561111014490717393933663798828125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G039082P00LogY ^ 2) * q11EdgeS000G039082P00LogH1)) = q11EdgeS000G039082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G039082P00LogY ^ 2) 0 5 q11EdgeS000G039082P00LogH1 q11EdgeS000G039082P00LogH0 q11EdgeS000G039082P00LogH1_exact hBridge32
theorem q11EdgeS000G039082P00LogP0_exact : (q11EdgeS000G039082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G039082P00LogP0 := by
  have hBridge1 : q11EdgeS000G039082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G039082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G039082P00LogP1_exact : (q11EdgeS000G039082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G039082P00LogP1 := by
  have hBridge1 : q11EdgeS000G039082P00LogP1 = N3.frac (31410243558772810998289) (5646576459569391954846225) := rfl
  have hBridge2 : q11EdgeS000G039082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G039082P00LogY = N3.frac (177229352983) (2376252608535) := rfl
  have hInt4 : (2376252608535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2376252608535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5646576459569391954846225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (177229352983 : Int) * (177229352983 : Int) * (5646576459569391954846225 : Int) = (31410243558772810998289 : Int) * 2376252608535 * 2376252608535 := rfl
  have hBridge8 : (q11EdgeS000G039082P00LogY * q11EdgeS000G039082P00LogY) = N3.frac (31410243558772810998289) (5646576459569391954846225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082P00LogY ^ 2) = (q11EdgeS000G039082P00LogY * q11EdgeS000G039082P00LogY) := pow_two q11EdgeS000G039082P00LogY
  have hBridge10 : (q11EdgeS000G039082P00LogY ^ 2) = N3.frac (31410243558772810998289) (5646576459569391954846225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5646576459569391954846225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5646576459569391954846225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (31410243558772810998289 : Int) * (5646576459569391954846225 : Int) = (31410243558772810998289 : Int) * 1 * 5646576459569391954846225 := rfl
  have hBridge15 : (q11EdgeS000G039082P00LogP0 * (q11EdgeS000G039082P00LogY ^ 2)) = N3.frac (31410243558772810998289) (5646576459569391954846225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5646576459569391954846225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5646576459569391954846225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31410243558772810998289 : Int) * 5646576459569391954846225 = (31410243558772810998289 : Int) * 5646576459569391954846225 := rfl
  have hBridge19 : (q11EdgeS000G039082P00LogP0 * (q11EdgeS000G039082P00LogY ^ 2)) = q11EdgeS000G039082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082P00LogY ^ 2) 0 q11EdgeS000G039082P00LogP0 q11EdgeS000G039082P00LogP1 q11EdgeS000G039082P00LogP0_exact hBridge19
theorem q11EdgeS000G039082P00LogP2_exact : (q11EdgeS000G039082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G039082P00LogP2 := by
  have hBridge1 : q11EdgeS000G039082P00LogP2 = N3.frac (986603400421428862725714459383600440760927521) (31883825713763209097681577298278155529263396750625) := rfl
  have hBridge2 : q11EdgeS000G039082P00LogP1 = N3.frac (31410243558772810998289) (5646576459569391954846225) := rfl
  have hBridge3 : q11EdgeS000G039082P00LogY = N3.frac (177229352983) (2376252608535) := rfl
  have hInt4 : (2376252608535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2376252608535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5646576459569391954846225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (177229352983 : Int) * (177229352983 : Int) * (5646576459569391954846225 : Int) = (31410243558772810998289 : Int) * 2376252608535 * 2376252608535 := rfl
  have hBridge8 : (q11EdgeS000G039082P00LogY * q11EdgeS000G039082P00LogY) = N3.frac (31410243558772810998289) (5646576459569391954846225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082P00LogY ^ 2) = (q11EdgeS000G039082P00LogY * q11EdgeS000G039082P00LogY) := pow_two q11EdgeS000G039082P00LogY
  have hBridge10 : (q11EdgeS000G039082P00LogY ^ 2) = N3.frac (31410243558772810998289) (5646576459569391954846225) := hBridge9.trans hBridge8
  have hInt11 : (5646576459569391954846225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5646576459569391954846225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (31883825713763209097681577298278155529263396750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31410243558772810998289 : Int) * (31410243558772810998289 : Int) * (31883825713763209097681577298278155529263396750625 : Int) = (986603400421428862725714459383600440760927521 : Int) * 5646576459569391954846225 * 5646576459569391954846225 := rfl
  have hBridge15 : (q11EdgeS000G039082P00LogP1 * (q11EdgeS000G039082P00LogY ^ 2)) = N3.frac (986603400421428862725714459383600440760927521) (31883825713763209097681577298278155529263396750625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (31883825713763209097681577298278155529263396750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (31883825713763209097681577298278155529263396750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (986603400421428862725714459383600440760927521 : Int) * 31883825713763209097681577298278155529263396750625 = (986603400421428862725714459383600440760927521 : Int) * 31883825713763209097681577298278155529263396750625 := rfl
  have hBridge19 : (q11EdgeS000G039082P00LogP1 * (q11EdgeS000G039082P00LogY ^ 2)) = q11EdgeS000G039082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082P00LogY ^ 2) 1 q11EdgeS000G039082P00LogP1 q11EdgeS000G039082P00LogP2 q11EdgeS000G039082P00LogP1_exact hBridge19
theorem q11EdgeS000G039082P00LogP3_exact : (q11EdgeS000G039082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G039082P00LogP3 := by
  have hBridge1 : q11EdgeS000G039082P00LogP3 = N3.frac (30989453103150538379380645361512045728203886484814712522289584011569) (180034459716348602642399394586515016031833614264014840356141537386547640625) := rfl
  have hBridge2 : q11EdgeS000G039082P00LogP2 = N3.frac (986603400421428862725714459383600440760927521) (31883825713763209097681577298278155529263396750625) := rfl
  have hBridge3 : q11EdgeS000G039082P00LogY = N3.frac (177229352983) (2376252608535) := rfl
  have hInt4 : (2376252608535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2376252608535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5646576459569391954846225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (177229352983 : Int) * (177229352983 : Int) * (5646576459569391954846225 : Int) = (31410243558772810998289 : Int) * 2376252608535 * 2376252608535 := rfl
  have hBridge8 : (q11EdgeS000G039082P00LogY * q11EdgeS000G039082P00LogY) = N3.frac (31410243558772810998289) (5646576459569391954846225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082P00LogY ^ 2) = (q11EdgeS000G039082P00LogY * q11EdgeS000G039082P00LogY) := pow_two q11EdgeS000G039082P00LogY
  have hBridge10 : (q11EdgeS000G039082P00LogY ^ 2) = N3.frac (31410243558772810998289) (5646576459569391954846225) := hBridge9.trans hBridge8
  have hInt11 : (31883825713763209097681577298278155529263396750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5646576459569391954846225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (180034459716348602642399394586515016031833614264014840356141537386547640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (986603400421428862725714459383600440760927521 : Int) * (31410243558772810998289 : Int) * (180034459716348602642399394586515016031833614264014840356141537386547640625 : Int) = (30989453103150538379380645361512045728203886484814712522289584011569 : Int) * 31883825713763209097681577298278155529263396750625 * 5646576459569391954846225 := rfl
  have hBridge15 : (q11EdgeS000G039082P00LogP2 * (q11EdgeS000G039082P00LogY ^ 2)) = N3.frac (30989453103150538379380645361512045728203886484814712522289584011569) (180034459716348602642399394586515016031833614264014840356141537386547640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (180034459716348602642399394586515016031833614264014840356141537386547640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (180034459716348602642399394586515016031833614264014840356141537386547640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30989453103150538379380645361512045728203886484814712522289584011569 : Int) * 180034459716348602642399394586515016031833614264014840356141537386547640625 = (30989453103150538379380645361512045728203886484814712522289584011569 : Int) * 180034459716348602642399394586515016031833614264014840356141537386547640625 := rfl
  have hBridge19 : (q11EdgeS000G039082P00LogP2 * (q11EdgeS000G039082P00LogY ^ 2)) = q11EdgeS000G039082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082P00LogY ^ 2) 2 q11EdgeS000G039082P00LogP2 q11EdgeS000G039082P00LogP3 q11EdgeS000G039082P00LogP2_exact hBridge19
theorem q11EdgeS000G039082P00LogP4_exact : (q11EdgeS000G039082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G039082P00LogP4 := by
  have hBridge1 : q11EdgeS000G039082P00LogP4 = N3.frac (973386269723126297824248592452333280229072745727926452304127630633430142306429172215205441) (1016578342145628010075693294025260179178456515620753545651840063144895734988583333759489808437890625) := rfl
  have hBridge2 : q11EdgeS000G039082P00LogP3 = N3.frac (30989453103150538379380645361512045728203886484814712522289584011569) (180034459716348602642399394586515016031833614264014840356141537386547640625) := rfl
  have hBridge3 : q11EdgeS000G039082P00LogY = N3.frac (177229352983) (2376252608535) := rfl
  have hInt4 : (2376252608535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2376252608535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5646576459569391954846225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (177229352983 : Int) * (177229352983 : Int) * (5646576459569391954846225 : Int) = (31410243558772810998289 : Int) * 2376252608535 * 2376252608535 := rfl
  have hBridge8 : (q11EdgeS000G039082P00LogY * q11EdgeS000G039082P00LogY) = N3.frac (31410243558772810998289) (5646576459569391954846225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082P00LogY ^ 2) = (q11EdgeS000G039082P00LogY * q11EdgeS000G039082P00LogY) := pow_two q11EdgeS000G039082P00LogY
  have hBridge10 : (q11EdgeS000G039082P00LogY ^ 2) = N3.frac (31410243558772810998289) (5646576459569391954846225) := hBridge9.trans hBridge8
  have hInt11 : (180034459716348602642399394586515016031833614264014840356141537386547640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5646576459569391954846225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1016578342145628010075693294025260179178456515620753545651840063144895734988583333759489808437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30989453103150538379380645361512045728203886484814712522289584011569 : Int) * (31410243558772810998289 : Int) * (1016578342145628010075693294025260179178456515620753545651840063144895734988583333759489808437890625 : Int) = (973386269723126297824248592452333280229072745727926452304127630633430142306429172215205441 : Int) * 180034459716348602642399394586515016031833614264014840356141537386547640625 * 5646576459569391954846225 := rfl
  have hBridge15 : (q11EdgeS000G039082P00LogP3 * (q11EdgeS000G039082P00LogY ^ 2)) = N3.frac (973386269723126297824248592452333280229072745727926452304127630633430142306429172215205441) (1016578342145628010075693294025260179178456515620753545651840063144895734988583333759489808437890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1016578342145628010075693294025260179178456515620753545651840063144895734988583333759489808437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1016578342145628010075693294025260179178456515620753545651840063144895734988583333759489808437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (973386269723126297824248592452333280229072745727926452304127630633430142306429172215205441 : Int) * 1016578342145628010075693294025260179178456515620753545651840063144895734988583333759489808437890625 = (973386269723126297824248592452333280229072745727926452304127630633430142306429172215205441 : Int) * 1016578342145628010075693294025260179178456515620753545651840063144895734988583333759489808437890625 := rfl
  have hBridge19 : (q11EdgeS000G039082P00LogP3 * (q11EdgeS000G039082P00LogY ^ 2)) = q11EdgeS000G039082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082P00LogY ^ 2) 3 q11EdgeS000G039082P00LogP3 q11EdgeS000G039082P00LogP4 q11EdgeS000G039082P00LogP3_exact hBridge19
theorem q11EdgeS000G039082P00LogP5_exact : (q11EdgeS000G039082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G039082P00LogP5 := by
  have hBridge1 : q11EdgeS000G039082P00LogP5 = N3.frac (30574299808768721854680028817118055120788631768755141564410320268504625605288629574248104154339303896404434490449) (5740187336067582200953058254943514234515237497576650007977083659829343349614821211272280145617676766421957368752385244140625) := rfl
  have hBridge2 : q11EdgeS000G039082P00LogP4 = N3.frac (973386269723126297824248592452333280229072745727926452304127630633430142306429172215205441) (1016578342145628010075693294025260179178456515620753545651840063144895734988583333759489808437890625) := rfl
  have hBridge3 : q11EdgeS000G039082P00LogY = N3.frac (177229352983) (2376252608535) := rfl
  have hInt4 : (2376252608535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2376252608535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5646576459569391954846225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (177229352983 : Int) * (177229352983 : Int) * (5646576459569391954846225 : Int) = (31410243558772810998289 : Int) * 2376252608535 * 2376252608535 := rfl
  have hBridge8 : (q11EdgeS000G039082P00LogY * q11EdgeS000G039082P00LogY) = N3.frac (31410243558772810998289) (5646576459569391954846225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082P00LogY ^ 2) = (q11EdgeS000G039082P00LogY * q11EdgeS000G039082P00LogY) := pow_two q11EdgeS000G039082P00LogY
  have hBridge10 : (q11EdgeS000G039082P00LogY ^ 2) = N3.frac (31410243558772810998289) (5646576459569391954846225) := hBridge9.trans hBridge8
  have hInt11 : (1016578342145628010075693294025260179178456515620753545651840063144895734988583333759489808437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5646576459569391954846225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5740187336067582200953058254943514234515237497576650007977083659829343349614821211272280145617676766421957368752385244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (973386269723126297824248592452333280229072745727926452304127630633430142306429172215205441 : Int) * (31410243558772810998289 : Int) * (5740187336067582200953058254943514234515237497576650007977083659829343349614821211272280145617676766421957368752385244140625 : Int) = (30574299808768721854680028817118055120788631768755141564410320268504625605288629574248104154339303896404434490449 : Int) * 1016578342145628010075693294025260179178456515620753545651840063144895734988583333759489808437890625 * 5646576459569391954846225 := rfl
  have hBridge15 : (q11EdgeS000G039082P00LogP4 * (q11EdgeS000G039082P00LogY ^ 2)) = N3.frac (30574299808768721854680028817118055120788631768755141564410320268504625605288629574248104154339303896404434490449) (5740187336067582200953058254943514234515237497576650007977083659829343349614821211272280145617676766421957368752385244140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5740187336067582200953058254943514234515237497576650007977083659829343349614821211272280145617676766421957368752385244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5740187336067582200953058254943514234515237497576650007977083659829343349614821211272280145617676766421957368752385244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30574299808768721854680028817118055120788631768755141564410320268504625605288629574248104154339303896404434490449 : Int) * 5740187336067582200953058254943514234515237497576650007977083659829343349614821211272280145617676766421957368752385244140625 = (30574299808768721854680028817118055120788631768755141564410320268504625605288629574248104154339303896404434490449 : Int) * 5740187336067582200953058254943514234515237497576650007977083659829343349614821211272280145617676766421957368752385244140625 := rfl
  have hBridge19 : (q11EdgeS000G039082P00LogP4 * (q11EdgeS000G039082P00LogY ^ 2)) = q11EdgeS000G039082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082P00LogY ^ 2) 4 q11EdgeS000G039082P00LogP4 q11EdgeS000G039082P00LogP5 q11EdgeS000G039082P00LogP4_exact hBridge19
theorem q11EdgeS000G039082P00LogP6_exact : (q11EdgeS000G039082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G039082P00LogP6 := by
  have hBridge1 : q11EdgeS000G039082P00LogP6 = N3.frac (960346203632366532705058925036570595640068324884038121997071385033707703512036298054412092906804564376322293391668373233792394725841761) (32412406685357547777416011440339740101404764782017402137747458669268922020655364905477096782372638141207004916297519136027460861241359722754150390625) := rfl
  have hBridge2 : q11EdgeS000G039082P00LogP5 = N3.frac (30574299808768721854680028817118055120788631768755141564410320268504625605288629574248104154339303896404434490449) (5740187336067582200953058254943514234515237497576650007977083659829343349614821211272280145617676766421957368752385244140625) := rfl
  have hBridge3 : q11EdgeS000G039082P00LogY = N3.frac (177229352983) (2376252608535) := rfl
  have hInt4 : (2376252608535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2376252608535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5646576459569391954846225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (177229352983 : Int) * (177229352983 : Int) * (5646576459569391954846225 : Int) = (31410243558772810998289 : Int) * 2376252608535 * 2376252608535 := rfl
  have hBridge8 : (q11EdgeS000G039082P00LogY * q11EdgeS000G039082P00LogY) = N3.frac (31410243558772810998289) (5646576459569391954846225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082P00LogY ^ 2) = (q11EdgeS000G039082P00LogY * q11EdgeS000G039082P00LogY) := pow_two q11EdgeS000G039082P00LogY
  have hBridge10 : (q11EdgeS000G039082P00LogY ^ 2) = N3.frac (31410243558772810998289) (5646576459569391954846225) := hBridge9.trans hBridge8
  have hInt11 : (5740187336067582200953058254943514234515237497576650007977083659829343349614821211272280145617676766421957368752385244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5646576459569391954846225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32412406685357547777416011440339740101404764782017402137747458669268922020655364905477096782372638141207004916297519136027460861241359722754150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30574299808768721854680028817118055120788631768755141564410320268504625605288629574248104154339303896404434490449 : Int) * (31410243558772810998289 : Int) * (32412406685357547777416011440339740101404764782017402137747458669268922020655364905477096782372638141207004916297519136027460861241359722754150390625 : Int) = (960346203632366532705058925036570595640068324884038121997071385033707703512036298054412092906804564376322293391668373233792394725841761 : Int) * 5740187336067582200953058254943514234515237497576650007977083659829343349614821211272280145617676766421957368752385244140625 * 5646576459569391954846225 := rfl
  have hBridge15 : (q11EdgeS000G039082P00LogP5 * (q11EdgeS000G039082P00LogY ^ 2)) = N3.frac (960346203632366532705058925036570595640068324884038121997071385033707703512036298054412092906804564376322293391668373233792394725841761) (32412406685357547777416011440339740101404764782017402137747458669268922020655364905477096782372638141207004916297519136027460861241359722754150390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32412406685357547777416011440339740101404764782017402137747458669268922020655364905477096782372638141207004916297519136027460861241359722754150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (32412406685357547777416011440339740101404764782017402137747458669268922020655364905477096782372638141207004916297519136027460861241359722754150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (960346203632366532705058925036570595640068324884038121997071385033707703512036298054412092906804564376322293391668373233792394725841761 : Int) * 32412406685357547777416011440339740101404764782017402137747458669268922020655364905477096782372638141207004916297519136027460861241359722754150390625 = (960346203632366532705058925036570595640068324884038121997071385033707703512036298054412092906804564376322293391668373233792394725841761 : Int) * 32412406685357547777416011440339740101404764782017402137747458669268922020655364905477096782372638141207004916297519136027460861241359722754150390625 := rfl
  have hBridge19 : (q11EdgeS000G039082P00LogP5 * (q11EdgeS000G039082P00LogY ^ 2)) = q11EdgeS000G039082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082P00LogY ^ 2) 5 q11EdgeS000G039082P00LogP5 q11EdgeS000G039082P00LogP6 q11EdgeS000G039082P00LogP5_exact hBridge19
def q11EdgeS000G039082P00LogPositive : QI := ⟨((422140715597 : Rat) / 274877906944), ((844281431195 : Rat) / 549755813888)⟩
theorem q11EdgeS000G039082P00LogPositive_exact : logPos q11EdgeS000G039082P00LogArgument q11EdgeS000G039082P00LogK = q11EdgeS000G039082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G039082P00LogArgument q11EdgeS000G039082P00LogK q11EdgeS000G039082P00LogDown q11EdgeS000G039082P00LogUp q11EdgeS000G039082P00LogY q11EdgeS000G039082P00LogH0 q11EdgeS000G039082P00LogP6 q11EdgeS000G039082P00LogPositive
    q11EdgeS000G039082P00LogDown_exact q11EdgeS000G039082P00LogUp_exact q11EdgeS000G039082P00LogY_exact q11EdgeS000G039082P00LogH0_exact q11EdgeS000G039082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G039082P00LogDown = N3.frac (1276740980759) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G039082P00LogUp = N3.frac (159592622595) (137438953472) := rfl
  have hBridge6 : q11EdgeS000G039082P00LogY = N3.frac (177229352983) (2376252608535) := rfl
  have hBridge7 : q11EdgeS000G039082P00LogH0 = N3.frac (442816732829956688889909967383850668672652887512473715196822187527175242621873486340192037426716834212901859802616489196255068) (441994424877203829473385485630650596057673287313402050614235441806859437920341233267965571212561111014490717393933663798828125) := rfl
  have hBridge8 : q11EdgeS000G039082P00LogP6 = N3.frac (960346203632366532705058925036570595640068324884038121997071385033707703512036298054412092906804564376322293391668373233792394725841761) (32412406685357547777416011440339740101404764782017402137747458669268922020655364905477096782372638141207004916297519136027460861241359722754150390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1276740980759 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1276740980758 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G039082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2376252608535 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2376252608534 rfl
  have hInt15 : (0 : Int) * 2376252608535 ≤ (177229352983 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 177229352983 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G039082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2376252608535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (441994424877203829473385485630650596057673287313402050614235441806859437920341233267965571212561111014490717393933663798828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1050290405072382696843023575587441238431198736281260144837295067598197933014294751090322111246419643006281287391878365786715029507373046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (177229352983 : Int) * (442816732829956688889909967383850668672652887512473715196822187527175242621873486340192037426716834212901859802616489196255068 : Int) * (1050290405072382696843023575587441238431198736281260144837295067598197933014294751090322111246419643006281287391878365786715029507373046875 : Int) = (78480123049499198531871768036562487211946178679982396886127010793139960979530682507354723421105544805506674683695096470739295408274667844 : Int) * 2376252608535 * 441994424877203829473385485630650596057673287313402050614235441806859437920341233267965571212561111014490717393933663798828125 := rfl
  have hBridge21 : (q11EdgeS000G039082P00LogY * q11EdgeS000G039082P00LogH0) = N3.frac (78480123049499198531871768036562487211946178679982396886127010793139960979530682507354723421105544805506674683695096470739295408274667844) (1050290405072382696843023575587441238431198736281260144837295067598197933014294751090322111246419643006281287391878365786715029507373046875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1050290405072382696843023575587441238431198736281260144837295067598197933014294751090322111246419643006281287391878365786715029507373046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1050290405072382696843023575587441238431198736281260144837295067598197933014294751090322111246419643006281287391878365786715029507373046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (78480123049499198531871768036562487211946178679982396886127010793139960979530682507354723421105544805506674683695096470739295408274667844 : Int) * (1050290405072382696843023575587441238431198736281260144837295067598197933014294751090322111246419643006281287391878365786715029507373046875 : Int) = (156960246098998397063743536073124974423892357359964793772254021586279921959061365014709446842211089611013349367390192941478590816549335688 : Int) * 1 * 1050290405072382696843023575587441238431198736281260144837295067598197933014294751090322111246419643006281287391878365786715029507373046875 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G039082P00LogY * q11EdgeS000G039082P00LogH0)) = N3.frac (156960246098998397063743536073124974423892357359964793772254021586279921959061365014709446842211089611013349367390192941478590816549335688) (1050290405072382696843023575587441238431198736281260144837295067598197933014294751090322111246419643006281287391878365786715029507373046875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2376252608535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (32412406685357547777416011440339740101404764782017402137747458669268922020655364905477096782372638141207004916297519136027460861241359722754150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (77020065934978145895235688746982709942587017731146952489586484051917375792989814006882244937811636589452779105766549181134333368917398719424834260220345458984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (177229352983 : Int) * (960346203632366532705058925036570595640068324884038121997071385033707703512036298054412092906804564376322293391668373233792394725841761 : Int) * (77020065934978145895235688746982709942587017731146952489586484051917375792989814006882244937811636589452779105766549181134333368917398719424834260220345458984375 : Int) = (170201536309444684988420702055120906278492229969110714865847381390387685938980989856993996954323856662446770982884082391129181508607076972071323063 : Int) * 2376252608535 * 32412406685357547777416011440339740101404764782017402137747458669268922020655364905477096782372638141207004916297519136027460861241359722754150390625 := rfl
  have hBridge31 : (q11EdgeS000G039082P00LogY * q11EdgeS000G039082P00LogP6) = N3.frac (170201536309444684988420702055120906278492229969110714865847381390387685938980989856993996954323856662446770982884082391129181508607076972071323063) (77020065934978145895235688746982709942587017731146952489586484051917375792989814006882244937811636589452779105766549181134333368917398719424834260220345458984375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2376252608535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2376252608535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5646576459569391954846225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (177229352983 : Int) * (177229352983 : Int) * (5646576459569391954846225 : Int) = (31410243558772810998289 : Int) * 2376252608535 * 2376252608535 := rfl
  have hBridge36 : (q11EdgeS000G039082P00LogY * q11EdgeS000G039082P00LogY) = N3.frac (31410243558772810998289) (5646576459569391954846225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G039082P00LogY ^ 2) = (q11EdgeS000G039082P00LogY * q11EdgeS000G039082P00LogY) := pow_two q11EdgeS000G039082P00LogY
  have hBridge38 : (q11EdgeS000G039082P00LogY ^ 2) = N3.frac (31410243558772810998289) (5646576459569391954846225) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5646576459569391954846225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5646576459569391954846225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5646576459569391954846225 - (31410243558772810998289 : Int) * 1) * (5646576459569391954846225 : Int) = (5615166216010619143847936 : Int) * 1 * 5646576459569391954846225 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G039082P00LogY ^ 2)) = N3.frac (5615166216010619143847936) (5646576459569391954846225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (77020065934978145895235688746982709942587017731146952489586484051917375792989814006882244937811636589452779105766549181134333368917398719424834260220345458984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5646576459569391954846225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (76591625968344825179603719987715324756569978837048519586883545477226647352878902496369281339780205205760550245516868696728117901559213819373979015577600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5615166216010619143847936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (170201536309444684988420702055120906278492229969110714865847381390387685938980989856993996954323856662446770982884082391129181508607076972071323063 : Int) * 5646576459569391954846225 * (76591625968344825179603719987715324756569978837048519586883545477226647352878902496369281339780205205760550245516868696728117901559213819373979015577600000000000 : Int) = (170201536309444684988420702055120906278492229969110714865847381390387685938980989856993996954323856662446770982884082391129181508607076972071323063 : Int) * 77020065934978145895235688746982709942587017731146952489586484051917375792989814006882244937811636589452779105766549181134333368917398719424834260220345458984375 * (5615166216010619143847936 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G039082P00LogY * q11EdgeS000G039082P00LogP6) / ((1 : Rat) - (q11EdgeS000G039082P00LogY ^ 2))) = N3.frac (170201536309444684988420702055120906278492229969110714865847381390387685938980989856993996954323856662446770982884082391129181508607076972071323063) (76591625968344825179603719987715324756569978837048519586883545477226647352878902496369281339780205205760550245516868696728117901559213819373979015577600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (76591625968344825179603719987715324756569978837048519586883545477226647352878902496369281339780205205760550245516868696728117901559213819373979015577600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (38295812984172412589801859993857662378284989418524259793441772738613323676439451248184640669890102602880275122758434348364058950779606909686989507788800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (170201536309444684988420702055120906278492229969110714865847381390387685938980989856993996954323856662446770982884082391129181508607076972071323063 : Int) * (38295812984172412589801859993857662378284989418524259793441772738613323676439451248184640669890102602880275122758434348364058950779606909686989507788800000000000 : Int) = (170201536309444684988420702055120906278492229969110714865847381390387685938980989856993996954323856662446770982884082391129181508607076972071323063 : Int) * 1 * 76591625968344825179603719987715324756569978837048519586883545477226647352878902496369281339780205205760550245516868696728117901559213819373979015577600000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G039082P00LogY * q11EdgeS000G039082P00LogP6) / ((1 : Rat) - (q11EdgeS000G039082P00LogY ^ 2)))) = N3.frac (170201536309444684988420702055120906278492229969110714865847381390387685938980989856993996954323856662446770982884082391129181508607076972071323063) (38295812984172412589801859993857662378284989418524259793441772738613323676439451248184640669890102602880275122758434348364058950779606909686989507788800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS000G039082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G039082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G039082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G039082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((159592622595 : Int) * 1099511627776 - (1276740980759 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS000G039082P00LogUp - q11EdgeS000G039082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1276740980759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1276740980759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1276740980759 : Int) = (1 : Int) * 1099511627776 * (1276740980759 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G039082P00LogUp - q11EdgeS000G039082P00LogDown) / q11EdgeS000G039082P00LogDown) = N3.frac (1) (1276740980759) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1050290405072382696843023575587441238431198736281260144837295067598197933014294751090322111246419643006281287391878365786715029507373046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (38295812984172412589801859993857662378284989418524259793441772738613323676439451248184640669890102602880275122758434348364058950779606909686989507788800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (982925866593758589804914406509013334375981395075456001365005500291075307695279248703405777193845966807260394817466481608010846403343244015299397366579200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((156960246098998397063743536073124974423892357359964793772254021586279921959061365014709446842211089611013349367390192941478590816549335688 : Int) * 38295812984172412589801859993857662378284989418524259793441772738613323676439451248184640669890102602880275122758434348364058950779606909686989507788800000000000 - (170201536309444684988420702055120906278492229969110714865847381390387685938980989856993996954323856662446770982884082391129181508607076972071323063 : Int) * 1050290405072382696843023575587441238431198736281260144837295067598197933014294751090322111246419643006281287391878365786715029507373046875) * (982925866593758589804914406509013334375981395075456001365005500291075307695279248703405777193845966807260394817466481608010846403343244015299397366579200000000000 : Int) = (146892978525297027170937891189348570446719425202114387834743815946956098111087261929150365096523111728893463755535105717371062582752995331315567610498958984364711 : Int) * 1050290405072382696843023575587441238431198736281260144837295067598197933014294751090322111246419643006281287391878365786715029507373046875 * 38295812984172412589801859993857662378284989418524259793441772738613323676439451248184640669890102602880275122758434348364058950779606909686989507788800000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G039082P00LogY * q11EdgeS000G039082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G039082P00LogY * q11EdgeS000G039082P00LogP6) / ((1 : Rat) - (q11EdgeS000G039082P00LogY ^ 2))))) = N3.frac (146892978525297027170937891189348570446719425202114387834743815946956098111087261929150365096523111728893463755535105717371062582752995331315567610498958984364711) (982925866593758589804914406509013334375981395075456001365005500291075307695279248703405777193845966807260394817466481608010846403343244015299397366579200000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G039082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (982925866593758589804914406509013334375981395075456001365005500291075307695279248703405777193845966807260394817466481608010846403343244015299397366579200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (9598885415954673728563617251064583343515443311283750013330131838780032301711711413119197042908652019602152293139321109453230921907648867336908177408000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((146892978525297027170937891189348570446719425202114387834743815946956098111087261929150365096523111728893463755535105717371062582752995331315567610498958984364711 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 982925866593758589804914406509013334375981395075456001365005500291075307695279248703405777193845966807260394817466481608010846403343244015299397366579200000000000) * (9598885415954673728563617251064583343515443311283750013330131838780032301711711413119197042908652019602152293139321109453230921907648867336908177408000000000000000000000 : Int) = (14741382468585023715104240898771189483366380207941663932737561561160618300167027114198069794361954005542701561392773295077264983697089510197783833964777983577366808961647 : Int) * 982925866593758589804914406509013334375981395075456001365005500291075307695279248703405777193845966807260394817466481608010846403343244015299397366579200000000000 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G039082P00LogY * q11EdgeS000G039082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G039082P00LogY * q11EdgeS000G039082P00LogP6) / ((1 : Rat) - (q11EdgeS000G039082P00LogY ^ 2))))) + ((q11EdgeS000G039082P00LogK : Rat) * L2.lo)) = N3.frac (14741382468585023715104240898771189483366380207941663932737561561160618300167027114198069794361954005542701561392773295077264983697089510197783833964777983577366808961647) (9598885415954673728563617251064583343515443311283750013330131838780032301711711413119197042908652019602152293139321109453230921907648867336908177408000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1050290405072382696843023575587441238431198736281260144837295067598197933014294751090322111246419643006281287391878365786715029507373046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (38295812984172412589801859993857662378284989418524259793441772738613323676439451248184640669890102602880275122758434348364058950779606909686989507788800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (589755519956255153882948643905408000625588837045273600819003300174645184617167549222043466316307580084356236890479888964806507842005946409179638419947520000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((156960246098998397063743536073124974423892357359964793772254021586279921959061365014709446842211089611013349367390192941478590816549335688 : Int) * 38295812984172412589801859993857662378284989418524259793441772738613323676439451248184640669890102602880275122758434348364058950779606909686989507788800000000000 + (170201536309444684988420702055120906278492229969110714865847381390387685938980989856993996954323856662446770982884082391129181508607076972071323063 : Int) * 1050290405072382696843023575587441238431198736281260144837295067598197933014294751090322111246419643006281287391878365786715029507373046875) * (589755519956255153882948643905408000625588837045273600819003300174645184617167549222043466316307580084356236890479888964806507842005946409179638419947520000000000 : Int) = (88135787115183458509881065609906785625654952845182010261529338178191526965999181098217139672401462452442271428106266790968910379389443977579805664270115187369167 : Int) * 1050290405072382696843023575587441238431198736281260144837295067598197933014294751090322111246419643006281287391878365786715029507373046875 * 38295812984172412589801859993857662378284989418524259793441772738613323676439451248184640669890102602880275122758434348364058950779606909686989507788800000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G039082P00LogY * q11EdgeS000G039082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G039082P00LogY * q11EdgeS000G039082P00LogP6) / ((1 : Rat) - (q11EdgeS000G039082P00LogY ^ 2))))) = N3.frac (88135787115183458509881065609906785625654952845182010261529338178191526965999181098217139672401462452442271428106266790968910379389443977579805664270115187369167) (589755519956255153882948643905408000625588837045273600819003300174645184617167549222043466316307580084356236890479888964806507842005946409179638419947520000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (589755519956255153882948643905408000625588837045273600819003300174645184617167549222043466316307580084356236890479888964806507842005946409179638419947520000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1276740980759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (589755519956255153882948643905408000625588837045273600819003300174645184617167549222043466316307580084356236890479888964806507842005946409179638419947520000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((88135787115183458509881065609906785625654952845182010261529338178191526965999181098217139672401462452442271428106266790968910379389443977579805664270115187369167 : Int) * 1276740980759 + (1 : Int) * 589755519956255153882948643905408000625588837045273600819003300174645184617167549222043466316307580084356236890479888964806507842005946409179638419947520000000000) * (589755519956255153882948643905408000625588837045273600819003300174645184617167549222043466316307580084356236890479888964806507842005946409179638419947520000000000 : Int) = (88135787115645381115048525572350261460832429361778104921973963174517354094978265323838254005220651578576957755279793651966019598416783893151603908335395187369167 : Int) * 589755519956255153882948643905408000625588837045273600819003300174645184617167549222043466316307580084356236890479888964806507842005946409179638419947520000000000 * 1276740980759 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G039082P00LogY * q11EdgeS000G039082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G039082P00LogY * q11EdgeS000G039082P00LogP6) / ((1 : Rat) - (q11EdgeS000G039082P00LogY ^ 2))))) + ((q11EdgeS000G039082P00LogUp - q11EdgeS000G039082P00LogDown) / q11EdgeS000G039082P00LogDown)) = N3.frac (88135787115645381115048525572350261460832429361778104921973963174517354094978265323838254005220651578576957755279793651966019598416783893151603908335395187369167) (589755519956255153882948643905408000625588837045273600819003300174645184617167549222043466316307580084356236890479888964806507842005946409179638419947520000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G039082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (589755519956255153882948643905408000625588837045273600819003300174645184617167549222043466316307580084356236890479888964806507842005946409179638419947520000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (28796656247864021185690851753193750030546329933851250039990395516340096905135134239357591128725956058806456879417963328359692765722946602010724532224000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((88135787115645381115048525572350261460832429361778104921973963174517354094978265323838254005220651578576957755279793651966019598416783893151603908335395187369167 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 589755519956255153882948643905408000625588837045273600819003300174645184617167549222043466316307580084356236890479888964806507842005946409179638419947520000000000) * (28796656247864021185690851753193750030546329933851250039990395516340096905135134239357591128725956058806456879417963328359692765722946602010724532224000000000000000000000 : Int) = (44224147405777881927229973765583765203056497632043755871571027031159308144151663118311852220807596374034597185867350421448205816449957323185728277173632373074322090793139 : Int) * 589755519956255153882948643905408000625588837045273600819003300174645184617167549222043466316307580084356236890479888964806507842005946409179638419947520000000000 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G039082P00LogY * q11EdgeS000G039082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G039082P00LogY * q11EdgeS000G039082P00LogP6) / ((1 : Rat) - (q11EdgeS000G039082P00LogY ^ 2))))) + ((q11EdgeS000G039082P00LogUp - q11EdgeS000G039082P00LogDown) / q11EdgeS000G039082P00LogDown)) + ((q11EdgeS000G039082P00LogK : Rat) * L2.hi)) = N3.frac (44224147405777881927229973765583765203056497632043755871571027031159308144151663118311852220807596374034597185867350421448205816449957323185728277173632373074322090793139) (28796656247864021185690851753193750030546329933851250039990395516340096905135134239357591128725956058806456879417963328359692765722946602010724532224000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (9598885415954673728563617251064583343515443311283750013330131838780032301711711413119197042908652019602152293139321109453230921907648867336908177408000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1688562862388 : Int) * 9598885415954673728563617251064583343515443311283750013330131838780032301711711413119197042908652019602152293139321109453230921907648867336908177408000000000000000000000 ≤ (14741382468585023715104240898771189483366380207941663932737561561160618300167027114198069794361954005542701561392773295077264983697089510197783833964777983577366808961647 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3656733679820686915874896250876742442810451754865514228894121725834699295887826270150924528251758974714856299927338803741321049504104188414562043293575753255317323907072 rfl
  have hInt114 : (14741382468585023715104240898771189483366380207941663932737561561160618300167027114198069794361954005542701561392773295077264983697089510197783833964777983577366808961647 : Int) * 1099511627776 < ((1688562862388 : Int)+1) * 9598885415954673728563617251064583343515443311283750013330131838780032301711711413119197042908652019602152293139321109453230921907648867336908177408000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5942151736133986812688721000187840900704991556418235784436010112945333005823885142968272514656893044887295993211982305711909872403544678922346134114424246744682676092927 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G039082P00LogY * q11EdgeS000G039082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G039082P00LogY * q11EdgeS000G039082P00LogP6) / ((1 : Rat) - (q11EdgeS000G039082P00LogY ^ 2))))) + ((q11EdgeS000G039082P00LogK : Rat) * L2.lo))) = N3.frac (1688562862388) 1099511627776 := root129_rdn_cert (1688562862388 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (28796656247864021185690851753193750030546329933851250039990395516340096905135134239357591128725956058806456879417963328359692765722946602010724532224000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1688562862390 : Int)-1) * 28796656247864021185690851753193750030546329933851250039990395516340096905135134239357591128725956058806456879417963328359692765722946602010724532224000000000000000000000 < (44224147405777881927229973765583765203056497632043755871571027031159308144151663118311852220807596374034597185867350421448205816449957323185728277173632373074322090793139 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7254264748278108870484401207369823319259721935884562290601918601546305771234371636307141101907253108182506259040083857808954831041604999272126982421595475679924782628863 rfl
  have hInt118 : (44224147405777881927229973765583765203056497632043755871571027031159308144151663118311852220807596374034597185867350421448205816449957323185728277173632373074322090793139 : Int) * 1099511627776 ≤ (1688562862390 : Int) * 28796656247864021185690851753193750030546329933851250039990395516340096905135134239357591128725956058806456879417963328359692765722946602010724532224000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21542391499585912315206450545823926711286607997966687749388476914793791133900762603050450026818702950623950620377879470550737934681341602738597549802404524320075217371136 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G039082P00LogY * q11EdgeS000G039082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G039082P00LogY * q11EdgeS000G039082P00LogP6) / ((1 : Rat) - (q11EdgeS000G039082P00LogY ^ 2))))) + ((q11EdgeS000G039082P00LogUp - q11EdgeS000G039082P00LogDown) / q11EdgeS000G039082P00LogDown)) + ((q11EdgeS000G039082P00LogK : Rat) * L2.hi))) = N3.frac (1688562862390) 1099511627776 := root129_rup_cert (1688562862390 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G039082P00LogPositive.lo = N3.frac (422140715597) (274877906944) := rfl
  have hBridge121 : q11EdgeS000G039082P00LogPositive.hi = N3.frac (844281431195) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1688562862388 : Int) * 274877906944 = (422140715597 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G039082P00LogY * q11EdgeS000G039082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G039082P00LogY * q11EdgeS000G039082P00LogP6) / ((1 : Rat) - (q11EdgeS000G039082P00LogY ^ 2))))) + ((q11EdgeS000G039082P00LogK : Rat) * L2.lo))) = q11EdgeS000G039082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1688562862390 : Int) * 549755813888 = (844281431195 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G039082P00LogY * q11EdgeS000G039082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G039082P00LogY * q11EdgeS000G039082P00LogP6) / ((1 : Rat) - (q11EdgeS000G039082P00LogY ^ 2))))) + ((q11EdgeS000G039082P00LogUp - q11EdgeS000G039082P00LogDown) / q11EdgeS000G039082P00LogDown)) + ((q11EdgeS000G039082P00LogK : Rat) * L2.hi))) = q11EdgeS000G039082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G039082P00LogValue : QI := ⟨((422140715597 : Rat) / 274877906944), ((844281431195 : Rat) / 549755813888)⟩
theorem q11EdgeS000G039082P00LogValue_exact : logI q11EdgeS000G039082P00LogArgument = q11EdgeS000G039082P00LogValue := by
  refine q11LogI082_exact q11EdgeS000G039082P00LogArgument q11EdgeS000G039082P00LogK q11EdgeS000G039082P00LogPositive q11EdgeS000G039082P00LogValue q11EdgeS000G039082P00LogK_exact q11EdgeS000G039082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G039082P00LogArgument = N3.frac (116332304835312249233687476927904082700437601) (25045941929481746637651382504050840025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25045941929481746637651382504050840025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25045941929481746637651382504050840024999999 rfl
  have hInt7 : (0 : Int) * 25045941929481746637651382504050840025000000 < (116332304835312249233687476927904082700437601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116332304835312249233687476927904082700437600 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G039082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G039082P00LogPositive.lo = N3.frac (422140715597) (274877906944) := rfl
  have hBridge10 : q11EdgeS000G039082P00LogPositive.hi = N3.frac (844281431195) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G039082P00LogValue.lo = N3.frac (422140715597) (274877906944) := rfl
  have hBridge12 : q11EdgeS000G039082P00LogValue.hi = N3.frac (844281431195) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (422140715597 : Int) * 274877906944 = (422140715597 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS000G039082P00LogPositive.lo = q11EdgeS000G039082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (844281431195 : Int) * 549755813888 = (844281431195 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G039082P00LogPositive.hi = q11EdgeS000G039082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G039082P00AtanMagnitude : Rat := ((10780162247893386217551 : Rat) / 346996749850000000000)
def q11EdgeS000G039082P00AtanReduced : Rat := ((346996749850000000000 : Rat) / 10780162247893386217551)
def q11EdgeS000G039082P00AtanRatio : Rat := ((346996749850000000000 : Rat) / 10780162247893386217551)
def q11EdgeS000G039082P00AtanDown : Rat := ((35391578761 : Rat) / 1099511627776)
def q11EdgeS000G039082P00AtanUp : Rat := ((17695789381 : Rat) / 549755813888)
def q11EdgeS000G039082P00AtanIndex : Nat := 0
theorem q11EdgeS000G039082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G039082P00AtanArgument = q11EdgeS000G039082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS000G039082P00AtanArgument = N3.frac (10780162247893386217551) (346996749850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (346996749850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 346996749849999999999 rfl
  have hInt5 : (0 : Int) * 346996749850000000000 ≤ (10780162247893386217551 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10780162247893386217551 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G039082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G039082P00AtanMagnitude = N3.frac (10780162247893386217551) (346996749850000000000) := rfl
  have hInt8 : (346996749850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (346996749850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (10780162247893386217551 : Int) * 346996749850000000000 = (10780162247893386217551 : Int) * 346996749850000000000 := rfl
  have hBridge11 : q11EdgeS000G039082P00AtanArgument = q11EdgeS000G039082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G039082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS000G039082P00AtanMagnitude = q11EdgeS000G039082P00AtanReduced := by
  have hBridge1 : q11EdgeS000G039082P00AtanMagnitude = N3.frac (10780162247893386217551) (346996749850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (346996749850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 346996749849999999999 rfl
  have hInt5 : (1 : Int) * 346996749850000000000 < (10780162247893386217551 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10433165498043386217550 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G039082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (346996749850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10780162247893386217551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (10780162247893386217551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 346996749850000000000 * (10780162247893386217551 : Int) = (346996749850000000000 : Int) * 1 * (10780162247893386217551 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G039082P00AtanMagnitude) = N3.frac (346996749850000000000) (10780162247893386217551) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G039082P00AtanReduced = N3.frac (346996749850000000000) (10780162247893386217551) := rfl
  have hInt14 : (10780162247893386217551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (10780162247893386217551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (346996749850000000000 : Int) * 10780162247893386217551 = (346996749850000000000 : Int) * 10780162247893386217551 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G039082P00AtanMagnitude) = q11EdgeS000G039082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G039082P00AtanIndex_exact : atIdx q11EdgeS000G039082P00AtanReduced = q11EdgeS000G039082P00AtanIndex := by
  have hBridge1 : q11EdgeS000G039082P00AtanReduced = N3.frac (346996749850000000000) (10780162247893386217551) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (10780162247893386217551 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10780162247893386217550 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (346996749850000000000 : Int) * 8 < (1 : Int) * 10780162247893386217551 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8004188249093386217550 rfl
  have hBridge13 : q11EdgeS000G039082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G039082P00AtanIndex]
theorem q11EdgeS000G039082P00AtanRatio_exact : (q11EdgeS000G039082P00AtanReduced - (q11EdgeS000G039082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS000G039082P00AtanReduced * ((q11EdgeS000G039082P00AtanIndex : Rat) / 4)) = q11EdgeS000G039082P00AtanRatio := by
  have hBridge1 : q11EdgeS000G039082P00AtanReduced = N3.frac (346996749850000000000) (10780162247893386217551) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G039082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G039082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G039082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G039082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (10780162247893386217551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10780162247893386217551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((346996749850000000000 : Int) * 1 - (0 : Int) * 10780162247893386217551) * (10780162247893386217551 : Int) = (346996749850000000000 : Int) * 10780162247893386217551 * 1 := rfl
  have hBridge16 : (q11EdgeS000G039082P00AtanReduced - ((q11EdgeS000G039082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (346996749850000000000) (10780162247893386217551) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (10780162247893386217551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (346996749850000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 10780162247893386217551 * 1 := rfl
  have hBridge22 : (q11EdgeS000G039082P00AtanReduced * ((q11EdgeS000G039082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G039082P00AtanReduced * ((q11EdgeS000G039082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (10780162247893386217551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10780162247893386217551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (346996749850000000000 : Int) * 1 * (10780162247893386217551 : Int) = (346996749850000000000 : Int) * 10780162247893386217551 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G039082P00AtanReduced - ((q11EdgeS000G039082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G039082P00AtanReduced * ((q11EdgeS000G039082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (346996749850000000000) (10780162247893386217551) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G039082P00AtanRatio = N3.frac (346996749850000000000) (10780162247893386217551) := rfl
  have hInt35 : (10780162247893386217551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (10780162247893386217551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (346996749850000000000 : Int) * 10780162247893386217551 = (346996749850000000000 : Int) * 10780162247893386217551 := rfl
  have hBridge38 : ((q11EdgeS000G039082P00AtanReduced - ((q11EdgeS000G039082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G039082P00AtanReduced * ((q11EdgeS000G039082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G039082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G039082P00AtanDown_exact : rdn q11EdgeS000G039082P00AtanRatio = q11EdgeS000G039082P00AtanDown := by
  have hBridge1 : q11EdgeS000G039082P00AtanRatio = N3.frac (346996749850000000000) (10780162247893386217551) := rfl
  have hInt2 : 0 < (10780162247893386217551 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (35391578761 : Int) * 10780162247893386217551 ≤ (346996749850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7877399184151902965689 rfl
  have hInt4 : (346996749850000000000 : Int) * 1099511627776 < ((35391578761 : Int)+1) * 10780162247893386217551 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2902763063741483251861 rfl
  have hBridge5 : (rdn q11EdgeS000G039082P00AtanRatio) = N3.frac (35391578761) 1099511627776 := root129_rdn_cert (35391578761 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G039082P00AtanDown = N3.frac (35391578761) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (35391578761 : Int) * 1099511627776 = (35391578761 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G039082P00AtanRatio) = q11EdgeS000G039082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G039082P00AtanUp_exact : rup q11EdgeS000G039082P00AtanRatio = q11EdgeS000G039082P00AtanUp := by
  have hBridge1 : q11EdgeS000G039082P00AtanRatio = N3.frac (346996749850000000000) (10780162247893386217551) := rfl
  have hInt2 : 0 < (10780162247893386217551 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((35391578762 : Int)-1) * 10780162247893386217551 < (346996749850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7877399184151902965688 rfl
  have hInt4 : (346996749850000000000 : Int) * 1099511627776 ≤ (35391578762 : Int) * 10780162247893386217551 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2902763063741483251862 rfl
  have hBridge5 : (rup q11EdgeS000G039082P00AtanRatio) = N3.frac (35391578762) 1099511627776 := root129_rup_cert (35391578762 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G039082P00AtanUp = N3.frac (17695789381) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (35391578762 : Int) * 549755813888 = (17695789381 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G039082P00AtanRatio) = q11EdgeS000G039082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G039082P00AtanH0 : Rat := ((116161137541687876803314436768781822589475438319884816725933047197737017632252731193614904044040367592273330196047265350249 : Rat) / (45 * 2 ^ 400))
def q11EdgeS000G039082P00AtanH1 : Rat := ((32019902468677676559793424696150210498652273895676570761056302228817924663149070940059731190440551 : Rat) / (45 * 2 ^ 320))
def q11EdgeS000G039082P00AtanH2 : Rat := ((15889864760609851146625332307086057658630561522808590372065043533615512009 : Rat) / (45 * 2 ^ 240))
def q11EdgeS000G039082P00AtanH3 : Rat := ((13142923924159901984793668306911933662856061269565 : Rat) / (63 * 2 ^ 160))
def q11EdgeS000G039082P00AtanH4 : Rat := ((1207900994648741484101077 : Rat) / (9 * 2 ^ 80))
def q11EdgeS000G039082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G039082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G039082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G039082P00AtanP1 : Rat := ((1252563847196066295121 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G039082P00AtanP2 : Rat := ((1568916191302610514806036173056475068404641 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G039082P00AtanP3 : Rat := ((1965167700506197352552152054358454188319197552975730004952056561 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G039082P00AtanP4 : Rat := ((2461498015331489553583643876551137622327867664116616971007717527509094880144910338881 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G039082P00AtanP5 : Rat := ((3083183423949092331790781223748345295907866857380435550286235657743836456079515444320941148956126266899601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G039082P00AtanP6 : Rat := ((3861884091112815374378239325158564505569299671067122592286816580186136248461160990450997377945992641837217665051924183343146721 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G039082P00AtanH6_exact : hsum (-q11EdgeS000G039082P00AtanDown ^ 2) 6 0 = q11EdgeS000G039082P00AtanH6 := by
  have hBridge1 : q11EdgeS000G039082P00AtanDown = N3.frac (35391578761) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35391578761 : Int) * (35391578761 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1252563847196066295121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G039082P00AtanDown * q11EdgeS000G039082P00AtanDown) = N3.frac (1252563847196066295121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P00AtanDown ^ 2) = (q11EdgeS000G039082P00AtanDown * q11EdgeS000G039082P00AtanDown) := pow_two q11EdgeS000G039082P00AtanDown
  have hBridge8 : (q11EdgeS000G039082P00AtanDown ^ 2) = N3.frac (1252563847196066295121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G039082P00AtanDown ^ 2)) = N3.frac (-1252563847196066295121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1252563847196066295121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G039082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G039082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G039082P00AtanH5_exact : hsum (-q11EdgeS000G039082P00AtanDown ^ 2) 5 1 = q11EdgeS000G039082P00AtanH5 := by
  have hBridge1 : q11EdgeS000G039082P00AtanDown = N3.frac (35391578761) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35391578761 : Int) * (35391578761 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1252563847196066295121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G039082P00AtanDown * q11EdgeS000G039082P00AtanDown) = N3.frac (1252563847196066295121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P00AtanDown ^ 2) = (q11EdgeS000G039082P00AtanDown * q11EdgeS000G039082P00AtanDown) := pow_two q11EdgeS000G039082P00AtanDown
  have hBridge8 : (q11EdgeS000G039082P00AtanDown ^ 2) = N3.frac (1252563847196066295121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G039082P00AtanDown ^ 2)) = N3.frac (-1252563847196066295121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1252563847196066295121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G039082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G039082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1252563847196066295121 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G039082P00AtanDown ^ 2)) * q11EdgeS000G039082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G039082P00AtanDown ^ 2)) * q11EdgeS000G039082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G039082P00AtanDown ^ 2)) * q11EdgeS000G039082P00AtanH6)) = q11EdgeS000G039082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G039082P00AtanDown ^ 2) 5 0 q11EdgeS000G039082P00AtanH6 q11EdgeS000G039082P00AtanH5 q11EdgeS000G039082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_69a658ad347df238 : q11EdgeS000G039082P00AtanH4 = N3.frac (1207900994648741484101077) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G039082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082P00AtanH4_exact : hsum (-q11EdgeS000G039082P00AtanDown ^ 2) 4 2 = q11EdgeS000G039082P00AtanH4 := by
  have hBridge1 : q11EdgeS000G039082P00AtanDown = N3.frac (35391578761) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35391578761 : Int) * (35391578761 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1252563847196066295121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G039082P00AtanDown * q11EdgeS000G039082P00AtanDown) = N3.frac (1252563847196066295121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P00AtanDown ^ 2) = (q11EdgeS000G039082P00AtanDown * q11EdgeS000G039082P00AtanDown) := pow_two q11EdgeS000G039082P00AtanDown
  have hBridge8 : (q11EdgeS000G039082P00AtanDown ^ 2) = N3.frac (1252563847196066295121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G039082P00AtanDown ^ 2)) = N3.frac (-1252563847196066295121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1252563847196066295121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G039082P00AtanH4 = N3.frac (1207900994648741484101077) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_69a658ad347df238
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G039082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-1252563847196066295121 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-113869440654187845011 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G039082P00AtanDown ^ 2)) * q11EdgeS000G039082P00AtanH5) = N3.frac (-113869440654187845011) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-113869440654187845011 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1207900994648741484101077 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G039082P00AtanDown ^ 2)) * q11EdgeS000G039082P00AtanH5)) = N3.frac (1207900994648741484101077) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1207900994648741484101077 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1207900994648741484101077 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G039082P00AtanDown ^ 2)) * q11EdgeS000G039082P00AtanH5)) = q11EdgeS000G039082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G039082P00AtanDown ^ 2) 4 1 q11EdgeS000G039082P00AtanH5 q11EdgeS000G039082P00AtanH4 q11EdgeS000G039082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_ae508253b107454c : q11EdgeS000G039082P00AtanH3 = N3.frac (13142923924159901984793668306911933662856061269565) (((63 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G039082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082P00AtanH3_exact : hsum (-q11EdgeS000G039082P00AtanDown ^ 2) 3 3 = q11EdgeS000G039082P00AtanH3 := by
  have hBridge1 : q11EdgeS000G039082P00AtanDown = N3.frac (35391578761) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35391578761 : Int) * (35391578761 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1252563847196066295121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G039082P00AtanDown * q11EdgeS000G039082P00AtanDown) = N3.frac (1252563847196066295121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P00AtanDown ^ 2) = (q11EdgeS000G039082P00AtanDown * q11EdgeS000G039082P00AtanDown) := pow_two q11EdgeS000G039082P00AtanDown
  have hBridge8 : (q11EdgeS000G039082P00AtanDown ^ 2) = N3.frac (1252563847196066295121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G039082P00AtanDown ^ 2)) = N3.frac (-1252563847196066295121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1252563847196066295121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G039082P00AtanH3 = N3.frac (13142923924159901984793668306911933662856061269565) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ae508253b107454c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G039082P00AtanH4 = N3.frac (1207900994648741484101077) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_69a658ad347df238
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-1252563847196066295121 : Int) * (1207900994648741484101077 : Int) * (((9 * 2 ^ 160 : Nat) : Int) : Int) = (-1512973116889182719927883933516216292475945317 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G039082P00AtanDown ^ 2)) * q11EdgeS000G039082P00AtanH4) = N3.frac (-1512973116889182719927883933516216292475945317) (((9 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 160 : Nat) : Int) + (-1512973116889182719927883933516216292475945317 : Int) * 7) * (((63 * 2 ^ 160 : Nat) : Int) : Int) = (13142923924159901984793668306911933662856061269565 : Int) * 7 * ((9 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G039082P00AtanDown ^ 2)) * q11EdgeS000G039082P00AtanH4)) = N3.frac (13142923924159901984793668306911933662856061269565) (((63 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (13142923924159901984793668306911933662856061269565 : Int) * ((63 * 2 ^ 160 : Nat) : Int) = (13142923924159901984793668306911933662856061269565 : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G039082P00AtanDown ^ 2)) * q11EdgeS000G039082P00AtanH4)) = q11EdgeS000G039082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G039082P00AtanDown ^ 2) 3 2 q11EdgeS000G039082P00AtanH4 q11EdgeS000G039082P00AtanH3 q11EdgeS000G039082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_90ec85631e39cde5 : q11EdgeS000G039082P00AtanH2 = N3.frac (15889864760609851146625332307086057658630561522808590372065043533615512009) (((45 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G039082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082P00AtanH2_exact : hsum (-q11EdgeS000G039082P00AtanDown ^ 2) 2 4 = q11EdgeS000G039082P00AtanH2 := by
  have hBridge1 : q11EdgeS000G039082P00AtanDown = N3.frac (35391578761) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35391578761 : Int) * (35391578761 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1252563847196066295121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G039082P00AtanDown * q11EdgeS000G039082P00AtanDown) = N3.frac (1252563847196066295121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P00AtanDown ^ 2) = (q11EdgeS000G039082P00AtanDown * q11EdgeS000G039082P00AtanDown) := pow_two q11EdgeS000G039082P00AtanDown
  have hBridge8 : (q11EdgeS000G039082P00AtanDown ^ 2) = N3.frac (1252563847196066295121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G039082P00AtanDown ^ 2)) = N3.frac (-1252563847196066295121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1252563847196066295121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G039082P00AtanH2 = N3.frac (15889864760609851146625332307086057658630561522808590372065043533615512009) (((45 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_90ec85631e39cde5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G039082P00AtanH3 = N3.frac (13142923924159901984793668306911933662856061269565) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ae508253b107454c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((9 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-1252563847196066295121 : Int) * (13142923924159901984793668306911933662856061269565 : Int) * (((9 * 2 ^ 240 : Nat) : Int) : Int) = (-2351764479121563924869039920041796763358709814396050205882455603613195 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G039082P00AtanDown ^ 2)) * q11EdgeS000G039082P00AtanH3) = N3.frac (-2351764479121563924869039920041796763358709814396050205882455603613195) (((9 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((45 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 240 : Nat) : Int) + (-2351764479121563924869039920041796763358709814396050205882455603613195 : Int) * 5) * (((45 * 2 ^ 240 : Nat) : Int) : Int) = (15889864760609851146625332307086057658630561522808590372065043533615512009 : Int) * 5 * ((9 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G039082P00AtanDown ^ 2)) * q11EdgeS000G039082P00AtanH3)) = N3.frac (15889864760609851146625332307086057658630561522808590372065043533615512009) (((45 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((45 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt31 : (((45 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt32 : (15889864760609851146625332307086057658630561522808590372065043533615512009 : Int) * ((45 * 2 ^ 240 : Nat) : Int) = (15889864760609851146625332307086057658630561522808590372065043533615512009 : Int) * ((45 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G039082P00AtanDown ^ 2)) * q11EdgeS000G039082P00AtanH3)) = q11EdgeS000G039082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G039082P00AtanDown ^ 2) 2 3 q11EdgeS000G039082P00AtanH3 q11EdgeS000G039082P00AtanH2 q11EdgeS000G039082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_0960016ca698b4ae : q11EdgeS000G039082P00AtanH1 = N3.frac (32019902468677676559793424696150210498652273895676570761056302228817924663149070940059731190440551) (((45 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G039082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082P00AtanH1_exact : hsum (-q11EdgeS000G039082P00AtanDown ^ 2) 1 5 = q11EdgeS000G039082P00AtanH1 := by
  have hBridge1 : q11EdgeS000G039082P00AtanDown = N3.frac (35391578761) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35391578761 : Int) * (35391578761 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1252563847196066295121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G039082P00AtanDown * q11EdgeS000G039082P00AtanDown) = N3.frac (1252563847196066295121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P00AtanDown ^ 2) = (q11EdgeS000G039082P00AtanDown * q11EdgeS000G039082P00AtanDown) := pow_two q11EdgeS000G039082P00AtanDown
  have hBridge8 : (q11EdgeS000G039082P00AtanDown ^ 2) = N3.frac (1252563847196066295121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G039082P00AtanDown ^ 2)) = N3.frac (-1252563847196066295121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1252563847196066295121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G039082P00AtanH1 = N3.frac (32019902468677676559793424696150210498652273895676570761056302228817924663149070940059731190440551) (((45 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0960016ca698b4ae
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G039082P00AtanH2 = N3.frac (15889864760609851146625332307086057658630561522808590372065043533615512009) (((45 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_90ec85631e39cde5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((45 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt22 : (((45 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt23 : (-1252563847196066295121 : Int) * (15889864760609851146625332307086057658630561522808590372065043533615512009 : Int) * (((45 * 2 ^ 320 : Nat) : Int) : Int) = (-19903070135974676131900896393071220388293939673220788149321888515371223560537310284700113608089 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((45 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G039082P00AtanDown ^ 2)) * q11EdgeS000G039082P00AtanH2) = N3.frac (-19903070135974676131900896393071220388293939673220788149321888515371223560537310284700113608089) (((45 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((45 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt27 : (((45 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt28 : ((1 : Int) * ((45 * 2 ^ 320 : Nat) : Int) + (-19903070135974676131900896393071220388293939673220788149321888515371223560537310284700113608089 : Int) * 3) * (((45 * 2 ^ 320 : Nat) : Int) : Int) = (32019902468677676559793424696150210498652273895676570761056302228817924663149070940059731190440551 : Int) * 3 * ((45 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G039082P00AtanDown ^ 2)) * q11EdgeS000G039082P00AtanH2)) = N3.frac (32019902468677676559793424696150210498652273895676570761056302228817924663149070940059731190440551) (((45 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((45 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt31 : (((45 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt32 : (32019902468677676559793424696150210498652273895676570761056302228817924663149070940059731190440551 : Int) * ((45 * 2 ^ 320 : Nat) : Int) = (32019902468677676559793424696150210498652273895676570761056302228817924663149070940059731190440551 : Int) * ((45 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G039082P00AtanDown ^ 2)) * q11EdgeS000G039082P00AtanH2)) = q11EdgeS000G039082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G039082P00AtanDown ^ 2) 1 4 q11EdgeS000G039082P00AtanH2 q11EdgeS000G039082P00AtanH1 q11EdgeS000G039082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_2cf73f38ae87dd53 : q11EdgeS000G039082P00AtanH0 = N3.frac (116161137541687876803314436768781822589475438319884816725933047197737017632252731193614904044040367592273330196047265350249) (((45 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G039082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082P00AtanH0_exact : hsum (-q11EdgeS000G039082P00AtanDown ^ 2) 0 6 = q11EdgeS000G039082P00AtanH0 := by
  have hBridge1 : q11EdgeS000G039082P00AtanDown = N3.frac (35391578761) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35391578761 : Int) * (35391578761 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1252563847196066295121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G039082P00AtanDown * q11EdgeS000G039082P00AtanDown) = N3.frac (1252563847196066295121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P00AtanDown ^ 2) = (q11EdgeS000G039082P00AtanDown * q11EdgeS000G039082P00AtanDown) := pow_two q11EdgeS000G039082P00AtanDown
  have hBridge8 : (q11EdgeS000G039082P00AtanDown ^ 2) = N3.frac (1252563847196066295121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G039082P00AtanDown ^ 2)) = N3.frac (-1252563847196066295121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1252563847196066295121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G039082P00AtanH0 = N3.frac (116161137541687876803314436768781822589475438319884816725933047197737017632252731193614904044040367592273330196047265350249) (((45 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2cf73f38ae87dd53
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G039082P00AtanH1 = N3.frac (32019902468677676559793424696150210498652273895676570761056302228817924663149070940059731190440551) (((45 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0960016ca698b4ae
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((45 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt22 : (((45 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt23 : (-1252563847196066295121 : Int) * (32019902468677676559793424696150210498652273895676570761056302228817924663149070940059731190440551 : Int) * (((45 * 2 ^ 400 : Nat) : Int) : Int) = (-40106972223009731201925971353711755361322357430241351446623846592125358505122564719136853565834822342312542726371851671 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((45 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G039082P00AtanDown ^ 2)) * q11EdgeS000G039082P00AtanH1) = N3.frac (-40106972223009731201925971353711755361322357430241351446623846592125358505122564719136853565834822342312542726371851671) (((45 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((45 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt27 : (((45 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt28 : ((1 : Int) * ((45 * 2 ^ 400 : Nat) : Int) + (-40106972223009731201925971353711755361322357430241351446623846592125358505122564719136853565834822342312542726371851671 : Int) * 1) * (((45 * 2 ^ 400 : Nat) : Int) : Int) = (116161137541687876803314436768781822589475438319884816725933047197737017632252731193614904044040367592273330196047265350249 : Int) * 1 * ((45 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G039082P00AtanDown ^ 2)) * q11EdgeS000G039082P00AtanH1)) = N3.frac (116161137541687876803314436768781822589475438319884816725933047197737017632252731193614904044040367592273330196047265350249) (((45 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((45 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt31 : (((45 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt32 : (116161137541687876803314436768781822589475438319884816725933047197737017632252731193614904044040367592273330196047265350249 : Int) * ((45 * 2 ^ 400 : Nat) : Int) = (116161137541687876803314436768781822589475438319884816725933047197737017632252731193614904044040367592273330196047265350249 : Int) * ((45 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G039082P00AtanDown ^ 2)) * q11EdgeS000G039082P00AtanH1)) = q11EdgeS000G039082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G039082P00AtanDown ^ 2) 0 5 q11EdgeS000G039082P00AtanH1 q11EdgeS000G039082P00AtanH0 q11EdgeS000G039082P00AtanH1_exact hBridge33
theorem q11EdgeS000G039082P00AtanP0_exact : (q11EdgeS000G039082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G039082P00AtanP0 := by
  have hBridge1 : q11EdgeS000G039082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G039082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_8dcb78804c418ee6 : q11EdgeS000G039082P00AtanP1 = N3.frac (1252563847196066295121) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G039082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082P00AtanP1_exact : (q11EdgeS000G039082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G039082P00AtanP1 := by
  have hBridge1 : q11EdgeS000G039082P00AtanP1 = N3.frac (1252563847196066295121) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8dcb78804c418ee6
  have hBridge2 : q11EdgeS000G039082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G039082P00AtanDown = N3.frac (35391578761) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (35391578761 : Int) * (35391578761 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1252563847196066295121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G039082P00AtanDown * q11EdgeS000G039082P00AtanDown) = N3.frac (1252563847196066295121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082P00AtanDown ^ 2) = (q11EdgeS000G039082P00AtanDown * q11EdgeS000G039082P00AtanDown) := pow_two q11EdgeS000G039082P00AtanDown
  have hBridge10 : (q11EdgeS000G039082P00AtanDown ^ 2) = N3.frac (1252563847196066295121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1252563847196066295121 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1252563847196066295121 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G039082P00AtanP0 * (q11EdgeS000G039082P00AtanDown ^ 2)) = N3.frac (1252563847196066295121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1252563847196066295121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1252563847196066295121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G039082P00AtanP0 * (q11EdgeS000G039082P00AtanDown ^ 2)) = q11EdgeS000G039082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082P00AtanDown ^ 2) 0 q11EdgeS000G039082P00AtanP0 q11EdgeS000G039082P00AtanP1 q11EdgeS000G039082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c5eaef5ba20cdbbd : q11EdgeS000G039082P00AtanP2 = N3.frac (1568916191302610514806036173056475068404641) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G039082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082P00AtanP2_exact : (q11EdgeS000G039082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G039082P00AtanP2 := by
  have hBridge1 : q11EdgeS000G039082P00AtanP2 = N3.frac (1568916191302610514806036173056475068404641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c5eaef5ba20cdbbd
  have hBridge2 : q11EdgeS000G039082P00AtanP1 = N3.frac (1252563847196066295121) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8dcb78804c418ee6
  have hBridge3 : q11EdgeS000G039082P00AtanDown = N3.frac (35391578761) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (35391578761 : Int) * (35391578761 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1252563847196066295121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G039082P00AtanDown * q11EdgeS000G039082P00AtanDown) = N3.frac (1252563847196066295121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082P00AtanDown ^ 2) = (q11EdgeS000G039082P00AtanDown * q11EdgeS000G039082P00AtanDown) := pow_two q11EdgeS000G039082P00AtanDown
  have hBridge10 : (q11EdgeS000G039082P00AtanDown ^ 2) = N3.frac (1252563847196066295121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1252563847196066295121 : Int) * (1252563847196066295121 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (1568916191302610514806036173056475068404641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G039082P00AtanP1 * (q11EdgeS000G039082P00AtanDown ^ 2)) = N3.frac (1568916191302610514806036173056475068404641) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1568916191302610514806036173056475068404641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (1568916191302610514806036173056475068404641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G039082P00AtanP1 * (q11EdgeS000G039082P00AtanDown ^ 2)) = q11EdgeS000G039082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082P00AtanDown ^ 2) 1 q11EdgeS000G039082P00AtanP1 q11EdgeS000G039082P00AtanP2 q11EdgeS000G039082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f76e954bfbdc4a0a : q11EdgeS000G039082P00AtanP3 = N3.frac (1965167700506197352552152054358454188319197552975730004952056561) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G039082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082P00AtanP3_exact : (q11EdgeS000G039082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G039082P00AtanP3 := by
  have hBridge1 : q11EdgeS000G039082P00AtanP3 = N3.frac (1965167700506197352552152054358454188319197552975730004952056561) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f76e954bfbdc4a0a
  have hBridge2 : q11EdgeS000G039082P00AtanP2 = N3.frac (1568916191302610514806036173056475068404641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c5eaef5ba20cdbbd
  have hBridge3 : q11EdgeS000G039082P00AtanDown = N3.frac (35391578761) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (35391578761 : Int) * (35391578761 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1252563847196066295121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G039082P00AtanDown * q11EdgeS000G039082P00AtanDown) = N3.frac (1252563847196066295121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082P00AtanDown ^ 2) = (q11EdgeS000G039082P00AtanDown * q11EdgeS000G039082P00AtanDown) := pow_two q11EdgeS000G039082P00AtanDown
  have hBridge10 : (q11EdgeS000G039082P00AtanDown ^ 2) = N3.frac (1252563847196066295121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1568916191302610514806036173056475068404641 : Int) * (1252563847196066295121 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1965167700506197352552152054358454188319197552975730004952056561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G039082P00AtanP2 * (q11EdgeS000G039082P00AtanDown ^ 2)) = N3.frac (1965167700506197352552152054358454188319197552975730004952056561) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1965167700506197352552152054358454188319197552975730004952056561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1965167700506197352552152054358454188319197552975730004952056561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G039082P00AtanP2 * (q11EdgeS000G039082P00AtanDown ^ 2)) = q11EdgeS000G039082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082P00AtanDown ^ 2) 2 q11EdgeS000G039082P00AtanP2 q11EdgeS000G039082P00AtanP3 q11EdgeS000G039082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_74809a3f945c7ee9 : q11EdgeS000G039082P00AtanP4 = N3.frac (2461498015331489553583643876551137622327867664116616971007717527509094880144910338881) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G039082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082P00AtanP4_exact : (q11EdgeS000G039082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G039082P00AtanP4 := by
  have hBridge1 : q11EdgeS000G039082P00AtanP4 = N3.frac (2461498015331489553583643876551137622327867664116616971007717527509094880144910338881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_74809a3f945c7ee9
  have hBridge2 : q11EdgeS000G039082P00AtanP3 = N3.frac (1965167700506197352552152054358454188319197552975730004952056561) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f76e954bfbdc4a0a
  have hBridge3 : q11EdgeS000G039082P00AtanDown = N3.frac (35391578761) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (35391578761 : Int) * (35391578761 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1252563847196066295121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G039082P00AtanDown * q11EdgeS000G039082P00AtanDown) = N3.frac (1252563847196066295121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082P00AtanDown ^ 2) = (q11EdgeS000G039082P00AtanDown * q11EdgeS000G039082P00AtanDown) := pow_two q11EdgeS000G039082P00AtanDown
  have hBridge10 : (q11EdgeS000G039082P00AtanDown ^ 2) = N3.frac (1252563847196066295121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1965167700506197352552152054358454188319197552975730004952056561 : Int) * (1252563847196066295121 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (2461498015331489553583643876551137622327867664116616971007717527509094880144910338881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G039082P00AtanP3 * (q11EdgeS000G039082P00AtanDown ^ 2)) = N3.frac (2461498015331489553583643876551137622327867664116616971007717527509094880144910338881) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2461498015331489553583643876551137622327867664116616971007717527509094880144910338881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (2461498015331489553583643876551137622327867664116616971007717527509094880144910338881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G039082P00AtanP3 * (q11EdgeS000G039082P00AtanDown ^ 2)) = q11EdgeS000G039082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082P00AtanDown ^ 2) 3 q11EdgeS000G039082P00AtanP3 q11EdgeS000G039082P00AtanP4 q11EdgeS000G039082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_2e8534195331207e : q11EdgeS000G039082P00AtanP5 = N3.frac (3083183423949092331790781223748345295907866857380435550286235657743836456079515444320941148956126266899601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G039082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082P00AtanP5_exact : (q11EdgeS000G039082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G039082P00AtanP5 := by
  have hBridge1 : q11EdgeS000G039082P00AtanP5 = N3.frac (3083183423949092331790781223748345295907866857380435550286235657743836456079515444320941148956126266899601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2e8534195331207e
  have hBridge2 : q11EdgeS000G039082P00AtanP4 = N3.frac (2461498015331489553583643876551137622327867664116616971007717527509094880144910338881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_74809a3f945c7ee9
  have hBridge3 : q11EdgeS000G039082P00AtanDown = N3.frac (35391578761) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (35391578761 : Int) * (35391578761 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1252563847196066295121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G039082P00AtanDown * q11EdgeS000G039082P00AtanDown) = N3.frac (1252563847196066295121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082P00AtanDown ^ 2) = (q11EdgeS000G039082P00AtanDown * q11EdgeS000G039082P00AtanDown) := pow_two q11EdgeS000G039082P00AtanDown
  have hBridge10 : (q11EdgeS000G039082P00AtanDown ^ 2) = N3.frac (1252563847196066295121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2461498015331489553583643876551137622327867664116616971007717527509094880144910338881 : Int) * (1252563847196066295121 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (3083183423949092331790781223748345295907866857380435550286235657743836456079515444320941148956126266899601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G039082P00AtanP4 * (q11EdgeS000G039082P00AtanDown ^ 2)) = N3.frac (3083183423949092331790781223748345295907866857380435550286235657743836456079515444320941148956126266899601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3083183423949092331790781223748345295907866857380435550286235657743836456079515444320941148956126266899601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (3083183423949092331790781223748345295907866857380435550286235657743836456079515444320941148956126266899601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G039082P00AtanP4 * (q11EdgeS000G039082P00AtanDown ^ 2)) = q11EdgeS000G039082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082P00AtanDown ^ 2) 4 q11EdgeS000G039082P00AtanP4 q11EdgeS000G039082P00AtanP5 q11EdgeS000G039082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_1122021873c882f4 : q11EdgeS000G039082P00AtanP6 = N3.frac (3861884091112815374378239325158564505569299671067122592286816580186136248461160990450997377945992641837217665051924183343146721) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G039082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082P00AtanP6_exact : (q11EdgeS000G039082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G039082P00AtanP6 := by
  have hBridge1 : q11EdgeS000G039082P00AtanP6 = N3.frac (3861884091112815374378239325158564505569299671067122592286816580186136248461160990450997377945992641837217665051924183343146721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_1122021873c882f4
  have hBridge2 : q11EdgeS000G039082P00AtanP5 = N3.frac (3083183423949092331790781223748345295907866857380435550286235657743836456079515444320941148956126266899601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2e8534195331207e
  have hBridge3 : q11EdgeS000G039082P00AtanDown = N3.frac (35391578761) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (35391578761 : Int) * (35391578761 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1252563847196066295121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G039082P00AtanDown * q11EdgeS000G039082P00AtanDown) = N3.frac (1252563847196066295121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082P00AtanDown ^ 2) = (q11EdgeS000G039082P00AtanDown * q11EdgeS000G039082P00AtanDown) := pow_two q11EdgeS000G039082P00AtanDown
  have hBridge10 : (q11EdgeS000G039082P00AtanDown ^ 2) = N3.frac (1252563847196066295121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3083183423949092331790781223748345295907866857380435550286235657743836456079515444320941148956126266899601 : Int) * (1252563847196066295121 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (3861884091112815374378239325158564505569299671067122592286816580186136248461160990450997377945992641837217665051924183343146721 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G039082P00AtanP5 * (q11EdgeS000G039082P00AtanDown ^ 2)) = N3.frac (3861884091112815374378239325158564505569299671067122592286816580186136248461160990450997377945992641837217665051924183343146721) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3861884091112815374378239325158564505569299671067122592286816580186136248461160990450997377945992641837217665051924183343146721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (3861884091112815374378239325158564505569299671067122592286816580186136248461160990450997377945992641837217665051924183343146721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G039082P00AtanP5 * (q11EdgeS000G039082P00AtanDown ^ 2)) = q11EdgeS000G039082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082P00AtanDown ^ 2) 5 q11EdgeS000G039082P00AtanP5 q11EdgeS000G039082P00AtanP6 q11EdgeS000G039082P00AtanP5_exact hBridge19
def q11EdgeS000G039082P00AtanSeries : QI := ⟨((64610603556833067436259534283431004697278104180973002492363555319828012772893602641275164869008498901332361199631491216216522021570676675320996598909844258187 : Rat) / (585 * 2 ^ 520)), ((64610603558659290350495425486671728567995430733113046611952503763777131187104967517450375933770999953498755837892197439834296642005226011138442577740559352437 : Rat) / (585 * 2 ^ 520))⟩
def q11EdgeS000G039082P00AtanShifted : QI := ⟨((64610603556833067436259534283431004697278104180973002492363555319828012772893602641275164869008498901332361199631491216216522021570676675320996598909844258187 : Rat) / (585 * 2 ^ 520)), ((64610603558659290350495425486671728567995430733113046611952503763777131187104967517450375933770999953498755837892197439834296642005226011138442577740559352437 : Rat) / (585 * 2 ^ 520))⟩
def q11EdgeS000G039082P00AtanPositive : QI := ⟨((58927060870035635943584989016855452258617034827037943464630188785879908710146989377012757376944109383695907641189760693729887196148126283590721122834950822747054516663624991 : Rat) / (11157989501953125 * 2 ^ 520)), ((58927060870070468381563269232713563460454161682331152191510176456213937003288369070716104925819566632925255597136264972108794790368184535747870187590968520764668681328384737 : Rat) / (11157989501953125 * 2 ^ 520))⟩
def q11EdgeS000G039082P00AtanValue : QI := ⟨((845864731427 : Rat) / 549755813888), ((211466182857 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_e597af9611ad002c : q11EdgeS000G039082P00AtanSeries.lo = N3.frac (64610603556833067436259534283431004697278104180973002492363555319828012772893602641275164869008498901332361199631491216216522021570676675320996598909844258187) (((585 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G039082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6273bc12dda179e6 : q11EdgeS000G039082P00AtanSeries.hi = N3.frac (64610603558659290350495425486671728567995430733113046611952503763777131187104967517450375933770999953498755837892197439834296642005226011138442577740559352437) (((585 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G039082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082P00AtanSeries_exact : atser q11EdgeS000G039082P00AtanRatio = q11EdgeS000G039082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G039082P00AtanRatio q11EdgeS000G039082P00AtanDown q11EdgeS000G039082P00AtanUp q11EdgeS000G039082P00AtanH0 q11EdgeS000G039082P00AtanP6 q11EdgeS000G039082P00AtanSeries
    q11EdgeS000G039082P00AtanDown_exact q11EdgeS000G039082P00AtanUp_exact q11EdgeS000G039082P00AtanH0_exact q11EdgeS000G039082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G039082P00AtanDown = N3.frac (35391578761) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G039082P00AtanUp = N3.frac (17695789381) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G039082P00AtanH0 = N3.frac (116161137541687876803314436768781822589475438319884816725933047197737017632252731193614904044040367592273330196047265350249) (((45 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2cf73f38ae87dd53
  have hBridge7 : q11EdgeS000G039082P00AtanP6 = N3.frac (3861884091112815374378239325158564505569299671067122592286816580186136248461160990450997377945992641837217665051924183343146721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_1122021873c882f4
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (35391578761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35391578761 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G039082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((45 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt14 : (((45 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt15 : (35391578761 : Int) * (116161137541687876803314436768781822589475438319884816725933047197737017632252731193614904044040367592273330196047265350249 : Int) * (((45 * 2 ^ 440 : Nat) : Int) : Int) = (4111126048274000412763367794750696220200548944973201003603909591111440000497118269896183416778112082305333500673166362522003734461489 : Int) * 1099511627776 * ((45 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G039082P00AtanDown * q11EdgeS000G039082P00AtanH0) = N3.frac (4111126048274000412763367794750696220200548944973201003603909591111440000497118269896183416778112082305333500673166362522003734461489) (((45 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (35391578761 : Int) * (3861884091112815374378239325158564505569299671067122592286816580186136248461160990450997377945992641837217665051924183343146721 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (136678174976472105458759158480856824512554892452183462142561360099618313077690244243047242612580082987908352733785691889389581465850392681 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G039082P00AtanDown * q11EdgeS000G039082P00AtanP6) = N3.frac (136678174976472105458759158480856824512554892452183462142561360099618313077690244243047242612580082987908352733785691889389581465850392681) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (136678174976472105458759158480856824512554892452183462142561360099618313077690244243047242612580082987908352733785691889389581465850392681 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (136678174976472105458759158480856824512554892452183462142561360099618313077690244243047242612580082987908352733785691889389581465850392681 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G039082P00AtanDown * q11EdgeS000G039082P00AtanP6) / (13 : Rat)) = N3.frac (136678174976472105458759158480856824512554892452183462142561360099618313077690244243047242612580082987908352733785691889389581465850392681) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((45 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt32 : ((4111126048274000412763367794750696220200548944973201003603909591111440000497118269896183416778112082305333500673166362522003734461489 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (136678174976472105458759158480856824512554892452183462142561360099618313077690244243047242612580082987908352733785691889389581465850392681 : Int) * ((45 * 2 ^ 440 : Nat) : Int)) * (((585 * 2 ^ 520 : Nat) : Int) : Int) = (64610603556833067436259534283431004697278104180973002492363555319828012772893602641275164869008498901332361199631491216216522021570676675320996598909844258187 : Int) * ((45 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G039082P00AtanDown * q11EdgeS000G039082P00AtanH0) - ((q11EdgeS000G039082P00AtanDown * q11EdgeS000G039082P00AtanP6) / (13 : Rat))) = N3.frac (64610603556833067436259534283431004697278104180973002492363555319828012772893602641275164869008498901332361199631491216216522021570676675320996598909844258187) (((585 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((45 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt37 : ((4111126048274000412763367794750696220200548944973201003603909591111440000497118269896183416778112082305333500673166362522003734461489 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (136678174976472105458759158480856824512554892452183462142561360099618313077690244243047242612580082987908352733785691889389581465850392681 : Int) * ((45 * 2 ^ 440 : Nat) : Int)) * (((585 * 2 ^ 520 : Nat) : Int) : Int) = (64610603556833067448560570031313494188566428444250116698493495640524524365724125050240813046000620883206613034763698685128273767611388945366058930836379599477 : Int) * ((45 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G039082P00AtanDown * q11EdgeS000G039082P00AtanH0) + ((q11EdgeS000G039082P00AtanDown * q11EdgeS000G039082P00AtanP6) / (13 : Rat))) = N3.frac (64610603556833067448560570031313494188566428444250116698493495640524524365724125050240813046000620883206613034763698685128273767611388945366058930836379599477) (((585 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((17695789381 : Int) * 1099511627776 - (35391578761 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G039082P00AtanUp - q11EdgeS000G039082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt47 : ((64610603556833067448560570031313494188566428444250116698493495640524524365724125050240813046000620883206613034763698685128273767611388945366058930836379599477 : Int) * 1099511627776 + (1 : Int) * ((585 * 2 ^ 520 : Nat) : Int)) * (((585 * 2 ^ 520 : Nat) : Int) : Int) = (64610603558659290350495425486671728567995430733113046611952503763777131187104967517450375933770999953498755837892197439834296642005226011138442577740559352437 : Int) * ((585 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G039082P00AtanDown * q11EdgeS000G039082P00AtanH0) + ((q11EdgeS000G039082P00AtanDown * q11EdgeS000G039082P00AtanP6) / (13 : Rat))) + (q11EdgeS000G039082P00AtanUp - q11EdgeS000G039082P00AtanDown)) = N3.frac (64610603558659290350495425486671728567995430733113046611952503763777131187104967517450375933770999953498755837892197439834296642005226011138442577740559352437) (((585 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G039082P00AtanSeries.lo = N3.frac (64610603556833067436259534283431004697278104180973002492363555319828012772893602641275164869008498901332361199631491216216522021570676675320996598909844258187) (((585 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e597af9611ad002c
  have hBridge52 : q11EdgeS000G039082P00AtanSeries.hi = N3.frac (64610603558659290350495425486671728567995430733113046611952503763777131187104967517450375933770999953498755837892197439834296642005226011138442577740559352437) (((585 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6273bc12dda179e6
  have hInt53 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt54 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt55 : (64610603556833067436259534283431004697278104180973002492363555319828012772893602641275164869008498901332361199631491216216522021570676675320996598909844258187 : Int) * ((585 * 2 ^ 520 : Nat) : Int) = (64610603556833067436259534283431004697278104180973002492363555319828012772893602641275164869008498901332361199631491216216522021570676675320996598909844258187 : Int) * ((585 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G039082P00AtanDown * q11EdgeS000G039082P00AtanH0) - ((q11EdgeS000G039082P00AtanDown * q11EdgeS000G039082P00AtanP6) / (13 : Rat))) = q11EdgeS000G039082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt58 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt59 : (64610603558659290350495425486671728567995430733113046611952503763777131187104967517450375933770999953498755837892197439834296642005226011138442577740559352437 : Int) * ((585 * 2 ^ 520 : Nat) : Int) = (64610603558659290350495425486671728567995430733113046611952503763777131187104967517450375933770999953498755837892197439834296642005226011138442577740559352437 : Int) * ((585 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G039082P00AtanDown * q11EdgeS000G039082P00AtanH0) + ((q11EdgeS000G039082P00AtanDown * q11EdgeS000G039082P00AtanP6) / (13 : Rat))) + (q11EdgeS000G039082P00AtanUp - q11EdgeS000G039082P00AtanDown)) = q11EdgeS000G039082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_9c9d72eff9886b99 : q11EdgeS000G039082P00AtanShifted.lo = N3.frac (64610603556833067436259534283431004697278104180973002492363555319828012772893602641275164869008498901332361199631491216216522021570676675320996598909844258187) (((585 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G039082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_be56c3284e1ee2e0 : q11EdgeS000G039082P00AtanShifted.hi = N3.frac (64610603558659290350495425486671728567995430733113046611952503763777131187104967517450375933770999953498755837892197439834296642005226011138442577740559352437) (((585 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G039082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082P00AtanShifted_exact : atanS q11EdgeS000G039082P00AtanReduced = q11EdgeS000G039082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G039082P00AtanReduced q11EdgeS000G039082P00AtanRatio q11EdgeS000G039082P00AtanIndex q11EdgeS000G039082P00AtanSeries q11EdgeS000G039082P00AtanShifted
    q11EdgeS000G039082P00AtanIndex_exact q11EdgeS000G039082P00AtanRatio_exact q11EdgeS000G039082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G039082P00AtanSeries.lo = N3.frac (64610603556833067436259534283431004697278104180973002492363555319828012772893602641275164869008498901332361199631491216216522021570676675320996598909844258187) (((585 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e597af9611ad002c
  have hBridge5 : q11EdgeS000G039082P00AtanSeries.hi = N3.frac (64610603558659290350495425486671728567995430733113046611952503763777131187104967517450375933770999953498755837892197439834296642005226011138442577740559352437) (((585 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6273bc12dda179e6
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt8 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt9 : ((0 : Int) * ((585 * 2 ^ 520 : Nat) : Int) + (64610603556833067436259534283431004697278104180973002492363555319828012772893602641275164869008498901332361199631491216216522021570676675320996598909844258187 : Int) * 1) * (((585 * 2 ^ 520 : Nat) : Int) : Int) = (64610603556833067436259534283431004697278104180973002492363555319828012772893602641275164869008498901332361199631491216216522021570676675320996598909844258187 : Int) * 1 * ((585 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G039082P00AtanSeries.lo) = N3.frac (64610603556833067436259534283431004697278104180973002492363555319828012772893602641275164869008498901332361199631491216216522021570676675320996598909844258187) (((585 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt13 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt14 : ((0 : Int) * ((585 * 2 ^ 520 : Nat) : Int) + (64610603558659290350495425486671728567995430733113046611952503763777131187104967517450375933770999953498755837892197439834296642005226011138442577740559352437 : Int) * 1) * (((585 * 2 ^ 520 : Nat) : Int) : Int) = (64610603558659290350495425486671728567995430733113046611952503763777131187104967517450375933770999953498755837892197439834296642005226011138442577740559352437 : Int) * 1 * ((585 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G039082P00AtanSeries.hi) = N3.frac (64610603558659290350495425486671728567995430733113046611952503763777131187104967517450375933770999953498755837892197439834296642005226011138442577740559352437) (((585 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G039082P00AtanShifted.lo = N3.frac (64610603556833067436259534283431004697278104180973002492363555319828012772893602641275164869008498901332361199631491216216522021570676675320996598909844258187) (((585 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9c9d72eff9886b99
  have hBridge17 : q11EdgeS000G039082P00AtanShifted.hi = N3.frac (64610603558659290350495425486671728567995430733113046611952503763777131187104967517450375933770999953498755837892197439834296642005226011138442577740559352437) (((585 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_be56c3284e1ee2e0
  have hInt18 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt19 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt20 : (64610603556833067436259534283431004697278104180973002492363555319828012772893602641275164869008498901332361199631491216216522021570676675320996598909844258187 : Int) * ((585 * 2 ^ 520 : Nat) : Int) = (64610603556833067436259534283431004697278104180973002492363555319828012772893602641275164869008498901332361199631491216216522021570676675320996598909844258187 : Int) * ((585 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G039082P00AtanSeries.lo) = q11EdgeS000G039082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt23 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt24 : (64610603558659290350495425486671728567995430733113046611952503763777131187104967517450375933770999953498755837892197439834296642005226011138442577740559352437 : Int) * ((585 * 2 ^ 520 : Nat) : Int) = (64610603558659290350495425486671728567995430733113046611952503763777131187104967517450375933770999953498755837892197439834296642005226011138442577740559352437 : Int) * ((585 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G039082P00AtanSeries.hi) = q11EdgeS000G039082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G039082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_21935dced55b3914 : q11EdgeS000G039082P00AtanPositive.lo = N3.frac (58927060870035635943584989016855452258617034827037943464630188785879908710146989377012757376944109383695907641189760693729887196148126283590721122834950822747054516663624991) (((11157989501953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G039082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_13fcabfc5d7ea274 : q11EdgeS000G039082P00AtanPositive.hi = N3.frac (58927060870070468381563269232713563460454161682331152191510176456213937003288369070716104925819566632925255597136264972108794790368184535747870187590968520764668681328384737) (((11157989501953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G039082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082P00AtanPositive_exact : atanP q11EdgeS000G039082P00AtanMagnitude = q11EdgeS000G039082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G039082P00AtanMagnitude q11EdgeS000G039082P00AtanReduced q11EdgeS000G039082P00AtanShifted q11EdgeS000G039082P00AtanPositive
    q11EdgeS000G039082P00AtanReduced_exact q11EdgeS000G039082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G039082P00AtanMagnitude = N3.frac (10780162247893386217551) (346996749850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (346996749850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 346996749849999999999 rfl
  have hInt7 : (1 : Int) * 346996749850000000000 < (10780162247893386217551 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10433165498043386217550 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G039082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G039082P00AtanShifted.lo = N3.frac (64610603556833067436259534283431004697278104180973002492363555319828012772893602641275164869008498901332361199631491216216522021570676675320996598909844258187) (((585 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9c9d72eff9886b99
  have hBridge24 : q11EdgeS000G039082P00AtanShifted.hi = N3.frac (64610603558659290350495425486671728567995430733113046611952503763777131187104967517450375933770999953498755837892197439834296642005226011138442577740559352437) (((585 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_be56c3284e1ee2e0
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt32 : (((11157989501953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11157989501953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt33 : ((157079632679489661923 : Int) * ((585 * 2 ^ 520 : Nat) : Int) - (64610603558659290350495425486671728567995430733113046611952503763777131187104967517450375933770999953498755837892197439834296642005226011138442577740559352437 : Int) * 100000000000000000000) * (((11157989501953125 * 2 ^ 520 : Nat) : Int) : Int) = (58927060870035635943584989016855452258617034827037943464630188785879908710146989377012757376944109383695907641189760693729887196148126283590721122834950822747054516663624991 : Int) * 100000000000000000000 * ((585 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G039082P00AtanShifted.hi) = N3.frac (58927060870035635943584989016855452258617034827037943464630188785879908710146989377012757376944109383695907641189760693729887196148126283590721122834950822747054516663624991) (((11157989501953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt42 : (((11157989501953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11157989501953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt43 : ((314159265358979323847 : Int) * ((585 * 2 ^ 520 : Nat) : Int) - (64610603556833067436259534283431004697278104180973002492363555319828012772893602641275164869008498901332361199631491216216522021570676675320996598909844258187 : Int) * 200000000000000000000) * (((11157989501953125 * 2 ^ 520 : Nat) : Int) : Int) = (58927060870070468381563269232713563460454161682331152191510176456213937003288369070716104925819566632925255597136264972108794790368184535747870187590968520764668681328384737 : Int) * 200000000000000000000 * ((585 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G039082P00AtanShifted.lo) = N3.frac (58927060870070468381563269232713563460454161682331152191510176456213937003288369070716104925819566632925255597136264972108794790368184535747870187590968520764668681328384737) (((11157989501953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G039082P00AtanPositive.lo = N3.frac (58927060870035635943584989016855452258617034827037943464630188785879908710146989377012757376944109383695907641189760693729887196148126283590721122834950822747054516663624991) (((11157989501953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_21935dced55b3914
  have hBridge46 : q11EdgeS000G039082P00AtanPositive.hi = N3.frac (58927060870070468381563269232713563460454161682331152191510176456213937003288369070716104925819566632925255597136264972108794790368184535747870187590968520764668681328384737) (((11157989501953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_13fcabfc5d7ea274
  have hInt47 : (((11157989501953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11157989501953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt48 : (((11157989501953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11157989501953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt49 : (58927060870035635943584989016855452258617034827037943464630188785879908710146989377012757376944109383695907641189760693729887196148126283590721122834950822747054516663624991 : Int) * ((11157989501953125 * 2 ^ 520 : Nat) : Int) = (58927060870035635943584989016855452258617034827037943464630188785879908710146989377012757376944109383695907641189760693729887196148126283590721122834950822747054516663624991 : Int) * ((11157989501953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G039082P00AtanShifted.hi) = q11EdgeS000G039082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((11157989501953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11157989501953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt52 : (((11157989501953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11157989501953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt53 : (58927060870070468381563269232713563460454161682331152191510176456213937003288369070716104925819566632925255597136264972108794790368184535747870187590968520764668681328384737 : Int) * ((11157989501953125 * 2 ^ 520 : Nat) : Int) = (58927060870070468381563269232713563460454161682331152191510176456213937003288369070716104925819566632925255597136264972108794790368184535747870187590968520764668681328384737 : Int) * ((11157989501953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G039082P00AtanShifted.lo) = q11EdgeS000G039082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G039082P00AtanValue_exact : atanI q11EdgeS000G039082P00AtanArgument = q11EdgeS000G039082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G039082P00AtanArgument q11EdgeS000G039082P00AtanMagnitude q11EdgeS000G039082P00AtanPositive q11EdgeS000G039082P00AtanValue
    q11EdgeS000G039082P00AtanMagnitude_exact q11EdgeS000G039082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G039082P00AtanArgument = N3.frac (10780162247893386217551) (346996749850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (346996749850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 346996749849999999999 rfl
  have hInt7 : (0 : Int) * 346996749850000000000 ≤ (10780162247893386217551 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10780162247893386217551 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G039082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G039082P00AtanPositive.lo = N3.frac (58927060870035635943584989016855452258617034827037943464630188785879908710146989377012757376944109383695907641189760693729887196148126283590721122834950822747054516663624991) (((11157989501953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_21935dced55b3914
  have hBridge10 : q11EdgeS000G039082P00AtanPositive.hi = N3.frac (58927060870070468381563269232713563460454161682331152191510176456213937003288369070716104925819566632925255597136264972108794790368184535747870187590968520764668681328384737) (((11157989501953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_13fcabfc5d7ea274
  have hInt11 : 0 < ((11157989501953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 11157989501953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt12 : (1691729462854 : Int) * ((11157989501953125 * 2 ^ 520 : Nat) : Int) ≤ (58927060870035635943584989016855452258617034827037943464630188785879908710146989377012757376944109383695907641189760693729887196148126283590721122834950822747054516663624991 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 20934043174672779122291580796609790972273105476477549853207076046185048721011165092363241787048507477731437078169144835195853974003224357756797406166842726235230503243350016 rfl
  have hInt13 : (58927060870035635943584989016855452258617034827037943464630188785879908710146989377012757376944109383695907641189760693729887196148126283590721122834950822747054516663624991 : Int) * 1099511627776 < ((1691729462854 : Int)+1) * ((11157989501953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 17364626937712080756862738656273119108661606462226308183747432960539716696923527199771018293164571160933937126123307995611987927583634740967146366628856473764769496756649983 rfl
  have hBridge14 : (rdn q11EdgeS000G039082P00AtanPositive.lo) = N3.frac (1691729462854) 1099511627776 := root129_rdn_cert (1691729462854 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((11157989501953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 11157989501953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt16 : ((1691729462856 : Int)-1) * ((11157989501953125 * 2 ^ 520 : Nat) : Int) < (58927060870070468381563269232713563460454161682331152191510176456213937003288369070716104925819566632925255597136264972108794790368184535747870187590968520764668681328384737 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 20934043643193361914345757528485911185778322587717541024030081274577566829316433924542700103295121432905320771217623429972350051264796804397905072182502036699720171663654911 rfl
  have hInt17 : (58927060870070468381563269232713563460454161682331152191510176456213937003288369070716104925819566632925255597136264972108794790368184535747870187590968520764668681328384737 : Int) * 1099511627776 ≤ (1691729462856 : Int) * ((11157989501953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 17364626469191497964808561924396998895156389350986317012924427732147198588618258367591559976917957205760053433074829400835491850322062294326038700613197163300279828336345088 rfl
  have hBridge18 : (rup q11EdgeS000G039082P00AtanPositive.hi) = N3.frac (1691729462856) 1099511627776 := root129_rup_cert (1691729462856 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G039082P00AtanValue.lo = N3.frac (845864731427) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G039082P00AtanValue.hi = N3.frac (211466182857) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1691729462854 : Int) * 549755813888 = (845864731427 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G039082P00AtanPositive.lo) = q11EdgeS000G039082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1691729462856 : Int) * 137438953472 = (211466182857 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G039082P00AtanPositive.hi) = q11EdgeS000G039082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G039082P00 : EV := ⟨⟨((-432482461719 : Rat) / 1099511627776), ((-432482461715 : Rat) / 1099511627776)⟩, ⟨((422140715597 : Rat) / 549755813888), ((844281431195 : Rat) / 1099511627776)⟩, ⟨((845864731427 : Rat) / 549755813888), ((211466182857 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS000G039082P00AtU_exact : edge q11EdgeS000G039082P00U q11EdgeS000G039082Y = q11EdgeS000G039082P00 := by
  refine q11Edge082_exact q11EdgeS000G039082P00U q11EdgeS000G039082Y q11EdgeS000G039082P00LogArgument q11EdgeS000G039082P00AtanArgument q11EdgeS000G039082P00LogValue q11EdgeS000G039082P00AtanValue q11EdgeS000G039082P00
    q11EdgeS000G039082P00LogArgument_exact q11EdgeS000G039082P00AtanArgument_exact q11EdgeS000G039082P00LogValue_exact q11EdgeS000G039082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G039082P00U = N3.frac (10780162247893386217551) (5004592084224422245000) := rfl
  have hBridge5 : q11EdgeS000G039082Y = N3.frac (69399349970000000) (1000918416844884449) := rfl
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
  have hInt17 : 0 < (5004592084224422245000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5004592084224422244999 rfl
  have hInt18 : (0 : Int) * 5004592084224422245000 ≤ (10780162247893386217551 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10780162247893386217551 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G039082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000918416844884449 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000918416844884448 rfl
  have hInt22 : (0 : Int) * 1000918416844884449 ≤ (69399349970000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 69399349970000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G039082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G039082P00LogValue.lo = N3.frac (422140715597) (274877906944) := rfl
  have hBridge25 : q11EdgeS000G039082P00LogValue.hi = N3.frac (844281431195) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (422140715597 : Int) * (549755813888 : Int) = (422140715597 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082P00LogValue.lo) = N3.frac (422140715597) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (844281431195 : Int) * (1099511627776 : Int) = (844281431195 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082P00LogValue.hi) = N3.frac (844281431195) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G039082P00AtanValue.lo = N3.frac (845864731427) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G039082P00AtanValue.hi = N3.frac (211466182857) (137438953472) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((422140715597 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-127615098291 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082P00LogValue.lo) - (1 : Rat)) = N3.frac (-127615098291) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5004592084224422245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2751303594440239496546547138560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (10780162247893386217551 : Int) * (-127615098291 : Int) * (2751303594440239496546547138560000 : Int) = (-1375711464857841989841595574305341 : Int) * 5004592084224422245000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS000G039082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082P00LogValue.lo) - (1 : Rat))) = N3.frac (-1375711464857841989841595574305341) (2751303594440239496546547138560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000918416844884449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4298911866312874213353979904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (69399349970000000 : Int) * (845864731427 : Int) * (4298911866312874213353979904 : Int) = (458612988465487738337421875 : Int) * 1000918416844884449 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G039082Y * q11EdgeS000G039082P00AtanValue.lo) = N3.frac (458612988465487738337421875) (4298911866312874213353979904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2751303594440239496546547138560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4298911866312874213353979904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2751303594440239496546547138560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1375711464857841989841595574305341 : Int) * 4298911866312874213353979904 + (458612988465487738337421875 : Int) * 2751303594440239496546547138560000) * (2751303594440239496546547138560000 : Int) = (-1082199152239929837305645574305341 : Int) * 2751303594440239496546547138560000 * 4298911866312874213353979904 := rfl
  have hBridge57 : ((q11EdgeS000G039082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G039082Y * q11EdgeS000G039082P00AtanValue.lo)) = N3.frac (-1082199152239929837305645574305341) (2751303594440239496546547138560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((844281431195 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-255230196581 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082P00LogValue.hi) - (1 : Rat)) = N3.frac (-255230196581) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5004592084224422245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5502607188880478993093094277120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (10780162247893386217551 : Int) * (-255230196581 : Int) * (5502607188880478993093094277120000 : Int) = (-2751422929704903817435297762393131 : Int) * 5004592084224422245000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G039082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082P00LogValue.hi) - (1 : Rat))) = N3.frac (-2751422929704903817435297762393131) (5502607188880478993093094277120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000918416844884449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1074727966578218553338494976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (69399349970000000 : Int) * (211466182857 : Int) * (1074727966578218553338494976 : Int) = (114653247116507480189765625 : Int) * 1000918416844884449 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS000G039082Y * q11EdgeS000G039082P00AtanValue.hi) = N3.frac (114653247116507480189765625) (1074727966578218553338494976) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5502607188880478993093094277120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1074727966578218553338494976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5502607188880478993093094277120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2751422929704903817435297762393131 : Int) * 1074727966578218553338494976 + (114653247116507480189765625 : Int) * 5502607188880478993093094277120000) * (5502607188880478993093094277120000 : Int) = (-2164398304468385518863697762393131 : Int) * 5502607188880478993093094277120000 * 1074727966578218553338494976 := rfl
  have hBridge77 : ((q11EdgeS000G039082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G039082Y * q11EdgeS000G039082P00AtanValue.hi)) = N3.frac (-2164398304468385518863697762393131) (5502607188880478993093094277120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2751303594440239496546547138560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-432482461719 : Int) * 2751303594440239496546547138560000 ≤ (-1082199152239929837305645574305341 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2715487378422690114908345423888384 rfl
  have hInt80 : (-1082199152239929837305645574305341 : Int) * 1099511627776 < ((-432482461719 : Int)+1) * 2751303594440239496546547138560000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35816216017549381638201714671615 rfl
  have hBridge81 : (rdn ((q11EdgeS000G039082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G039082Y * q11EdgeS000G039082P00AtanValue.lo))) = N3.frac (-432482461719) 1099511627776 := root129_rdn_cert (-432482461719 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5502607188880478993093094277120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-432482461715 : Int)-1) * 5502607188880478993093094277120000 < (-2164398304468385518863697762393131 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1539120853595693525168751686713343 rfl
  have hInt84 : (-2164398304468385518863697762393131 : Int) * 1099511627776 ≤ (-432482461715 : Int) * 5502607188880478993093094277120000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3963486335284785467924342590406656 rfl
  have hBridge85 : (rup ((q11EdgeS000G039082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G039082Y * q11EdgeS000G039082P00AtanValue.hi))) = N3.frac (-432482461715) 1099511627776 := root129_rup_cert (-432482461715 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G039082P00.g.lo = N3.frac (-432482461719) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-432482461719 : Int) * 1099511627776 = (-432482461719 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G039082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G039082Y * q11EdgeS000G039082P00AtanValue.lo))) = q11EdgeS000G039082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G039082P00.g.hi = N3.frac (-432482461715) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-432482461715 : Int) * 1099511627776 = (-432482461715 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G039082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G039082Y * q11EdgeS000G039082P00AtanValue.hi))) = q11EdgeS000G039082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G039082P00.l.lo = N3.frac (422140715597) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (422140715597 : Int) * 549755813888 = (422140715597 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082P00LogValue.lo) = q11EdgeS000G039082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G039082P00.l.hi = N3.frac (844281431195) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (844281431195 : Int) * 1099511627776 = (844281431195 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082P00LogValue.hi) = q11EdgeS000G039082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G039082P00.a.lo = N3.frac (845864731427) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (845864731427 : Int) * 549755813888 = (845864731427 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G039082P00AtanValue.lo = q11EdgeS000G039082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G039082P00.a.hi = N3.frac (211466182857) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (211466182857 : Int) * 137438953472 = (211466182857 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS000G039082P00AtanValue.hi = q11EdgeS000G039082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G039082P00_exact : edge (q11EdgeS000G039082X - pinnedEdge 0) q11EdgeS000G039082Y = q11EdgeS000G039082P00 := by
  rw [q11EdgeS000G039082P00U_exact]
  exact q11EdgeS000G039082P00AtU_exact

end Li2Lean.P0.Q11Data
end
