/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G016.Coordinates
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
def q11EdgeS000G016082F01U : Rat := ((19533081019497787646461 : Rat) / 5000800873831521445000)
def q11EdgeS000G016082F01LogArgument : Rat := ((381562253426564139267030375788487181525824521 : Rat) / 25008009379714108465839870883494888025000000)
def q11EdgeS000G016082F01AtanArgument : Rat := ((19533081019497787646461 : Rat) / 144911394650000000000)
theorem q11EdgeS000G016082F01U_exact : q11EdgeS000G016082X + frequencyEdge 1 = q11EdgeS000G016082F01U := by
  have hBridge1 : q11EdgeS000G016082X = N3.frac (12031879708750505478961) (5000800873831521445000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5000800873831521445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5000800873831521445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031879708750505478961 : Int) * 2 + (3 : Int) * 5000800873831521445000) * (5000800873831521445000 : Int) = (19533081019497787646461 : Int) * 5000800873831521445000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G016082X + frequencyEdge 1) = N3.frac (19533081019497787646461) (5000800873831521445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G016082F01U = N3.frac (19533081019497787646461) (5000800873831521445000) := rfl
  have hInt9 : (5000800873831521445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5000800873831521445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (19533081019497787646461 : Int) * 5000800873831521445000 = (19533081019497787646461 : Int) * 5000800873831521445000 := rfl
  have hBridge12 : (q11EdgeS000G016082X + frequencyEdge 1) = q11EdgeS000G016082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G016082F01LogArgument_exact : q11EdgeS000G016082F01U ^ 2 + q11EdgeS000G016082Y ^ 2 = q11EdgeS000G016082F01LogArgument := by
  have hBridge1 : q11EdgeS000G016082F01U = N3.frac (19533081019497787646461) (5000800873831521445000) := rfl
  have hInt2 : (5000800873831521445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5000800873831521445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25008009379714108465839870883494888025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19533081019497787646461 : Int) * (19533081019497787646461 : Int) * (25008009379714108465839870883494888025000000 : Int) = (381541254114264731218407875788487181525824521 : Int) * 5000800873831521445000 * 5000800873831521445000 := rfl
  have hBridge6 : (q11EdgeS000G016082F01U * q11EdgeS000G016082F01U) = N3.frac (381541254114264731218407875788487181525824521) (25008009379714108465839870883494888025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082F01U ^ 2) = (q11EdgeS000G016082F01U * q11EdgeS000G016082F01U) := pow_two q11EdgeS000G016082F01U
  have hBridge8 : (q11EdgeS000G016082F01U ^ 2) = N3.frac (381541254114264731218407875788487181525824521) (25008009379714108465839870883494888025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082Y = N3.frac (28982278930000000) (1000160174766304289) := rfl
  have hInt10 : (1000160174766304289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000160174766304289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000320375188564338633594835339795521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (28982278930000000 : Int) * (28982278930000000 : Int) * (1000320375188564338633594835339795521 : Int) = (839972491976321944900000000000000 : Int) * 1000160174766304289 * 1000160174766304289 := rfl
  have hBridge14 : (q11EdgeS000G016082Y * q11EdgeS000G016082Y) = N3.frac (839972491976321944900000000000000) (1000320375188564338633594835339795521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G016082Y ^ 2) = (q11EdgeS000G016082Y * q11EdgeS000G016082Y) := pow_two q11EdgeS000G016082Y
  have hBridge16 : (q11EdgeS000G016082Y ^ 2) = N3.frac (839972491976321944900000000000000) (1000320375188564338633594835339795521) := hBridge15.trans hBridge14
  have hInt17 : (25008009379714108465839870883494888025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1000320375188564338633594835339795521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25008009379714108465839870883494888025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((381541254114264731218407875788487181525824521 : Int) * 1000320375188564338633594835339795521 + (839972491976321944900000000000000 : Int) * 25008009379714108465839870883494888025000000) * (25008009379714108465839870883494888025000000 : Int) = (381562253426564139267030375788487181525824521 : Int) * 25008009379714108465839870883494888025000000 * 1000320375188564338633594835339795521 := rfl
  have hBridge21 : ((q11EdgeS000G016082F01U ^ 2) + (q11EdgeS000G016082Y ^ 2)) = N3.frac (381562253426564139267030375788487181525824521) (25008009379714108465839870883494888025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G016082F01LogArgument = N3.frac (381562253426564139267030375788487181525824521) (25008009379714108465839870883494888025000000) := rfl
  have hInt23 : (25008009379714108465839870883494888025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25008009379714108465839870883494888025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (381562253426564139267030375788487181525824521 : Int) * 25008009379714108465839870883494888025000000 = (381562253426564139267030375788487181525824521 : Int) * 25008009379714108465839870883494888025000000 := rfl
  have hBridge26 : ((q11EdgeS000G016082F01U ^ 2) + (q11EdgeS000G016082Y ^ 2)) = q11EdgeS000G016082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G016082F01AtanArgument_exact : q11EdgeS000G016082F01U / q11EdgeS000G016082Y = q11EdgeS000G016082F01AtanArgument := by
  have hBridge1 : q11EdgeS000G016082F01U = N3.frac (19533081019497787646461) (5000800873831521445000) := rfl
  have hBridge2 : q11EdgeS000G016082Y = N3.frac (28982278930000000) (1000160174766304289) := rfl
  have hInt3 : (5000800873831521445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000160174766304289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (144911394650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (28982278930000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (19533081019497787646461 : Int) * 1000160174766304289 * (144911394650000000000 : Int) = (19533081019497787646461 : Int) * 5000800873831521445000 * (28982278930000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G016082F01U / q11EdgeS000G016082Y) = N3.frac (19533081019497787646461) (144911394650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G016082F01AtanArgument = N3.frac (19533081019497787646461) (144911394650000000000) := rfl
  have hInt10 : (144911394650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (144911394650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19533081019497787646461 : Int) * 144911394650000000000 = (19533081019497787646461 : Int) * 144911394650000000000 := rfl
  have hBridge13 : (q11EdgeS000G016082F01U / q11EdgeS000G016082Y) = q11EdgeS000G016082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G016082F01LogK : Int := 4
def q11EdgeS000G016082F01LogDown : Rat := ((262123606077 : Rat) / 274877906944)
def q11EdgeS000G016082F01LogUp : Rat := ((1048494424309 : Rat) / 1099511627776)
def q11EdgeS000G016082F01LogY : Rat := ((-12754300867 : Rat) / 537001513021)
theorem q11EdgeS000G016082F01LogK_exact : logRed q11EdgeS000G016082F01LogArgument = q11EdgeS000G016082F01LogK := by
  have hBridge1 : q11EdgeS000G016082F01LogArgument = N3.frac (381562253426564139267030375788487181525824521) (25008009379714108465839870883494888025000000) := rfl
  have hInt2 : (25008009379714108465839870883494888025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (6736577330655646141104858976340017792957881 : Int) * 381562253426564139267030375788487181525824521 + (-102784015618305950081177426294761763235830078 : Int) * 25008009379714108465839870883494888025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G016082F01LogArgument.num = (381562253426564139267030375788487181525824521 : Int) ∧ q11EdgeS000G016082F01LogArgument.den = (25008009379714108465839870883494888025000000 : Nat) := N3.canonical hInt2 (6736577330655646141104858976340017792957881) (-102784015618305950081177426294761763235830078) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 381562253426564139267030375788487181525824521 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (381562253426564139267030375788487181525824521 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 381562253426564139267030375788487181525824521 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25008009379714108465839870883494888025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25008009379714108465839870883494888025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25008009379714108465839870883494888025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (25008009379714108465839870883494888025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (400128150075425735453437934135918208400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (381562253426564139267030375788487181525824521 : Int) * 1 * (400128150075425735453437934135918208400000000 : Int) = (381562253426564139267030375788487181525824521 : Int) * 25008009379714108465839870883494888025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS000G016082F01LogArgument / pow2z (4 : Int)) = N3.frac (381562253426564139267030375788487181525824521) (400128150075425735453437934135918208400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (400128150075425735453437934135918208400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 400128150075425735453437934135918208399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (381562253426564139267030375788487181525824521 : Int) * 3 ≤ (4 : Int) * 400128150075425735453437934135918208400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 455825840022010524012660609178211289022526437 rfl
  have hBridge42 : (q11EdgeS000G016082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (400128150075425735453437934135918208400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 400128150075425735453437934135918208399999999 rfl
  have hInt45 : (2 : Int) * 400128150075425735453437934135918208400000000 ≤ (381562253426564139267030375788487181525824521 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 344430460128840946894215259093625127777473563 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G016082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS000G016082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G016082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 381562253426564139267030375788487181525824521 : Int) - (Nat.log2 25008009379714108465839870883494888025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G016082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS000G016082F01LogDown_exact : rdn (q11EdgeS000G016082F01LogArgument / pow2z q11EdgeS000G016082F01LogK) = q11EdgeS000G016082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G016082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS000G016082F01LogK]
  have hBridge8 : pow2z q11EdgeS000G016082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082F01LogArgument = N3.frac (381562253426564139267030375788487181525824521) (25008009379714108465839870883494888025000000) := rfl
  have hInt10 : (25008009379714108465839870883494888025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (400128150075425735453437934135918208400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (381562253426564139267030375788487181525824521 : Int) * 1 * (400128150075425735453437934135918208400000000 : Int) = (381562253426564139267030375788487181525824521 : Int) * 25008009379714108465839870883494888025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS000G016082F01LogArgument / pow2z q11EdgeS000G016082F01LogK) = N3.frac (381562253426564139267030375788487181525824521) (400128150075425735453437934135918208400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (400128150075425735453437934135918208400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1048494424308 : Int) * 400128150075425735453437934135918208400000000 ≤ (381562253426564139267030375788487181525824521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 161637172101015921588137098636944678045495296 rfl
  have hInt18 : (381562253426564139267030375788487181525824521 : Int) * 1099511627776 < ((1048494424308 : Int)+1) * 400128150075425735453437934135918208400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 238490977974409813865300835498973530354504703 rfl
  have hBridge19 : (rdn (q11EdgeS000G016082F01LogArgument / pow2z q11EdgeS000G016082F01LogK)) = N3.frac (1048494424308) 1099511627776 := root129_rdn_cert (1048494424308 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G016082F01LogDown = N3.frac (262123606077) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1048494424308 : Int) * 274877906944 = (262123606077 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G016082F01LogArgument / pow2z q11EdgeS000G016082F01LogK)) = q11EdgeS000G016082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G016082F01LogUp_exact : rup (q11EdgeS000G016082F01LogArgument / pow2z q11EdgeS000G016082F01LogK) = q11EdgeS000G016082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G016082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS000G016082F01LogK]
  have hBridge8 : pow2z q11EdgeS000G016082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082F01LogArgument = N3.frac (381562253426564139267030375788487181525824521) (25008009379714108465839870883494888025000000) := rfl
  have hInt10 : (25008009379714108465839870883494888025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (400128150075425735453437934135918208400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (381562253426564139267030375788487181525824521 : Int) * 1 * (400128150075425735453437934135918208400000000 : Int) = (381562253426564139267030375788487181525824521 : Int) * 25008009379714108465839870883494888025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS000G016082F01LogArgument / pow2z q11EdgeS000G016082F01LogK) = N3.frac (381562253426564139267030375788487181525824521) (400128150075425735453437934135918208400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (400128150075425735453437934135918208400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1048494424309 : Int)-1) * 400128150075425735453437934135918208400000000 < (381562253426564139267030375788487181525824521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 161637172101015921588137098636944678045495295 rfl
  have hInt18 : (381562253426564139267030375788487181525824521 : Int) * 1099511627776 ≤ (1048494424309 : Int) * 400128150075425735453437934135918208400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 238490977974409813865300835498973530354504704 rfl
  have hBridge19 : (rup (q11EdgeS000G016082F01LogArgument / pow2z q11EdgeS000G016082F01LogK)) = N3.frac (1048494424309) 1099511627776 := root129_rup_cert (1048494424309 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G016082F01LogUp = N3.frac (1048494424309) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1048494424309 : Int) * 1099511627776 = (1048494424309 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G016082F01LogArgument / pow2z q11EdgeS000G016082F01LogK)) = q11EdgeS000G016082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G016082F01LogY_exact : logCoordinate q11EdgeS000G016082F01LogDown = q11EdgeS000G016082F01LogY := by
  have hBridge1 : q11EdgeS000G016082F01LogDown = N3.frac (262123606077) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((262123606077 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-12754300867 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS000G016082F01LogDown - (1 : Rat)) = N3.frac (-12754300867) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((262123606077 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (537001513021 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS000G016082F01LogDown + (1 : Rat)) = N3.frac (537001513021) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (537001513021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (537001513021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-12754300867 : Int) * 274877906944 * (537001513021 : Int) = (-12754300867 : Int) * 274877906944 * (537001513021 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G016082F01LogDown - (1 : Rat)) / (q11EdgeS000G016082F01LogDown + (1 : Rat))) = N3.frac (-12754300867) (537001513021) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G016082F01LogDown = ((q11EdgeS000G016082F01LogDown - (1 : Rat)) / (q11EdgeS000G016082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G016082F01LogDown = N3.frac (-12754300867) (537001513021) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G016082F01LogY = N3.frac (-12754300867) (537001513021) := rfl
  have hInt23 : (537001513021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (537001513021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-12754300867 : Int) * 537001513021 = (-12754300867 : Int) * 537001513021 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G016082F01LogDown = q11EdgeS000G016082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G016082F01LogH0 : Rat := ((89753065377998763362232997386940756217517866563016087261413001848842258245787279776108000208433365903197330695332332924 : Rat) / 89736186029627208518913012965262613259519017112502703972941522254424666237830059397699711508132075551351170802542869045)
def q11EdgeS000G016082F01LogH1 : Rat := ((103762962241296161452229741373083109806975390317767405513408851977491960966347905573887882917711 : Rat) / 311183519589491397473414543842025677386190985466481934475218509351347638678865759293914280551245)
def q11EdgeS000G016082F01LogH2 : Rat := ((215908927036211777536085422512666824538621454713668069431083846393872864 : Rat) / 1079109634012441426671011991207262143459267080049747424736639185033985445)
def q11EdgeS000G016082F01LogH3 : Rat := ((748747076923108899670298367624811896220309576765 : Rat) / 5238929893384062193062034453027852850512971288303)
def q11EdgeS000G016082F01LogH4 : Rat := ((288503720415520833688732 : Rat) / 2595335624881589092917969)
def q11EdgeS000G016082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G016082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G016082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G016082F01LogP1 : Rat := ((162672190605956951689 : Rat) / 288370624986843232546441)
def q11EdgeS000G016082F01LogP2 : Rat := ((26462241596540789121131485120225079952721 : Rat) / 83157617355302574493048165921077029373221766481)
def q11EdgeS000G016082F01LogP3 : Rat := ((4304670808853365843360347145450835146847272658707121401095769 : Rat) / 23980214089165365037133599804605825410205935112216609438591981889644121)
def q11EdgeS000G016082F01LogP4 : Rat := ((700250230313693611968032189140884507300838208121846026025718891008156887595303841 : Rat) / 6915189324210919943853656529822792830804244121477376321671522430029947526197016873198095123361)
def q11EdgeS000G016082F01LogP5 : Rat := ((113911238937454421828255969540502694787338203956079065764495468142631367478836289172401922964113137449 : Rat) / 1994137467325049078198066954783613627989311491388948977176478272320548138618445764393326922402935012252248240056508201)
def q11EdgeS000G016082F01LogP6 : Rat := ((18530190772594290933643407226150796651938136862227453624582333179157711151240991915857115376764761302255647419913909701361 : Rat) / 575050667762205077907625662014898720028870658225332271361660735897517115427317531719184344414757330192208020969747528697294620254064029862641)
theorem q11EdgeS000G016082F01LogH6_exact : hsum (q11EdgeS000G016082F01LogY ^ 2) 6 0 = q11EdgeS000G016082F01LogH6 := by
  have hBridge1 : q11EdgeS000G016082F01LogY = N3.frac (-12754300867) (537001513021) := rfl
  have hInt2 : (537001513021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (537001513021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (288370624986843232546441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12754300867 : Int) * (-12754300867 : Int) * (288370624986843232546441 : Int) = (162672190605956951689 : Int) * 537001513021 * 537001513021 := rfl
  have hBridge6 : (q11EdgeS000G016082F01LogY * q11EdgeS000G016082F01LogY) = N3.frac (162672190605956951689) (288370624986843232546441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082F01LogY ^ 2) = (q11EdgeS000G016082F01LogY * q11EdgeS000G016082F01LogY) := pow_two q11EdgeS000G016082F01LogY
  have hBridge8 : (q11EdgeS000G016082F01LogY ^ 2) = N3.frac (162672190605956951689) (288370624986843232546441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G016082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G016082F01LogH5_exact : hsum (q11EdgeS000G016082F01LogY ^ 2) 5 1 = q11EdgeS000G016082F01LogH5 := by
  have hBridge1 : q11EdgeS000G016082F01LogY = N3.frac (-12754300867) (537001513021) := rfl
  have hInt2 : (537001513021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (537001513021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (288370624986843232546441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12754300867 : Int) * (-12754300867 : Int) * (288370624986843232546441 : Int) = (162672190605956951689 : Int) * 537001513021 * 537001513021 := rfl
  have hBridge6 : (q11EdgeS000G016082F01LogY * q11EdgeS000G016082F01LogY) = N3.frac (162672190605956951689) (288370624986843232546441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082F01LogY ^ 2) = (q11EdgeS000G016082F01LogY * q11EdgeS000G016082F01LogY) := pow_two q11EdgeS000G016082F01LogY
  have hBridge8 : (q11EdgeS000G016082F01LogY ^ 2) = N3.frac (162672190605956951689) (288370624986843232546441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G016082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (288370624986843232546441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (162672190605956951689 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 288370624986843232546441 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G016082F01LogY ^ 2) * q11EdgeS000G016082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G016082F01LogY ^ 2) * q11EdgeS000G016082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G016082F01LogY ^ 2) * q11EdgeS000G016082F01LogH6)) = q11EdgeS000G016082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G016082F01LogY ^ 2) 5 0 q11EdgeS000G016082F01LogH6 q11EdgeS000G016082F01LogH5 q11EdgeS000G016082F01LogH6_exact hBridge32
theorem q11EdgeS000G016082F01LogH4_exact : hsum (q11EdgeS000G016082F01LogY ^ 2) 4 2 = q11EdgeS000G016082F01LogH4 := by
  have hBridge1 : q11EdgeS000G016082F01LogY = N3.frac (-12754300867) (537001513021) := rfl
  have hInt2 : (537001513021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (537001513021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (288370624986843232546441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12754300867 : Int) * (-12754300867 : Int) * (288370624986843232546441 : Int) = (162672190605956951689 : Int) * 537001513021 * 537001513021 := rfl
  have hBridge6 : (q11EdgeS000G016082F01LogY * q11EdgeS000G016082F01LogY) = N3.frac (162672190605956951689) (288370624986843232546441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082F01LogY ^ 2) = (q11EdgeS000G016082F01LogY * q11EdgeS000G016082F01LogY) := pow_two q11EdgeS000G016082F01LogY
  have hBridge8 : (q11EdgeS000G016082F01LogY ^ 2) = N3.frac (162672190605956951689) (288370624986843232546441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082F01LogH4 = N3.frac (288503720415520833688732) (2595335624881589092917969) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G016082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (288370624986843232546441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (288370624986843232546441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (162672190605956951689 : Int) * (1 : Int) * (288370624986843232546441 : Int) = (14788380964177904699 : Int) * 288370624986843232546441 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G016082F01LogY ^ 2) * q11EdgeS000G016082F01LogH5) = N3.frac (14788380964177904699) (288370624986843232546441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (288370624986843232546441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2595335624881589092917969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 288370624986843232546441 + (14788380964177904699 : Int) * 9) * (2595335624881589092917969 : Int) = (288503720415520833688732 : Int) * 9 * 288370624986843232546441 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G016082F01LogY ^ 2) * q11EdgeS000G016082F01LogH5)) = N3.frac (288503720415520833688732) (2595335624881589092917969) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2595335624881589092917969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2595335624881589092917969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (288503720415520833688732 : Int) * 2595335624881589092917969 = (288503720415520833688732 : Int) * 2595335624881589092917969 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G016082F01LogY ^ 2) * q11EdgeS000G016082F01LogH5)) = q11EdgeS000G016082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G016082F01LogY ^ 2) 4 1 q11EdgeS000G016082F01LogH5 q11EdgeS000G016082F01LogH4 q11EdgeS000G016082F01LogH5_exact hBridge32
theorem q11EdgeS000G016082F01LogH3_exact : hsum (q11EdgeS000G016082F01LogY ^ 2) 3 3 = q11EdgeS000G016082F01LogH3 := by
  have hBridge1 : q11EdgeS000G016082F01LogY = N3.frac (-12754300867) (537001513021) := rfl
  have hInt2 : (537001513021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (537001513021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (288370624986843232546441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12754300867 : Int) * (-12754300867 : Int) * (288370624986843232546441 : Int) = (162672190605956951689 : Int) * 537001513021 * 537001513021 := rfl
  have hBridge6 : (q11EdgeS000G016082F01LogY * q11EdgeS000G016082F01LogY) = N3.frac (162672190605956951689) (288370624986843232546441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082F01LogY ^ 2) = (q11EdgeS000G016082F01LogY * q11EdgeS000G016082F01LogY) := pow_two q11EdgeS000G016082F01LogY
  have hBridge8 : (q11EdgeS000G016082F01LogY ^ 2) = N3.frac (162672190605956951689) (288370624986843232546441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082F01LogH3 = N3.frac (748747076923108899670298367624811896220309576765) (5238929893384062193062034453027852850512971288303) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G016082F01LogH4 = N3.frac (288503720415520833688732) (2595335624881589092917969) := rfl
  have hInt19 : (288370624986843232546441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2595335624881589092917969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (748418556197723170437433493289693264358995898329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (162672190605956951689 : Int) * (288503720415520833688732 : Int) * (748418556197723170437433493289693264358995898329 : Int) = (46931532197961318980696333588375980187668348 : Int) * 288370624986843232546441 * 2595335624881589092917969 := rfl
  have hBridge23 : ((q11EdgeS000G016082F01LogY ^ 2) * q11EdgeS000G016082F01LogH4) = N3.frac (46931532197961318980696333588375980187668348) (748418556197723170437433493289693264358995898329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (748418556197723170437433493289693264358995898329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5238929893384062193062034453027852850512971288303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 748418556197723170437433493289693264358995898329 + (46931532197961318980696333588375980187668348 : Int) * 7) * (5238929893384062193062034453027852850512971288303 : Int) = (748747076923108899670298367624811896220309576765 : Int) * 7 * 748418556197723170437433493289693264358995898329 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G016082F01LogY ^ 2) * q11EdgeS000G016082F01LogH4)) = N3.frac (748747076923108899670298367624811896220309576765) (5238929893384062193062034453027852850512971288303) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5238929893384062193062034453027852850512971288303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5238929893384062193062034453027852850512971288303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (748747076923108899670298367624811896220309576765 : Int) * 5238929893384062193062034453027852850512971288303 = (748747076923108899670298367624811896220309576765 : Int) * 5238929893384062193062034453027852850512971288303 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G016082F01LogY ^ 2) * q11EdgeS000G016082F01LogH4)) = q11EdgeS000G016082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G016082F01LogY ^ 2) 3 2 q11EdgeS000G016082F01LogH4 q11EdgeS000G016082F01LogH3 q11EdgeS000G016082F01LogH4_exact hBridge32
theorem q11EdgeS000G016082F01LogH2_exact : hsum (q11EdgeS000G016082F01LogY ^ 2) 2 4 = q11EdgeS000G016082F01LogH2 := by
  have hBridge1 : q11EdgeS000G016082F01LogY = N3.frac (-12754300867) (537001513021) := rfl
  have hInt2 : (537001513021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (537001513021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (288370624986843232546441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12754300867 : Int) * (-12754300867 : Int) * (288370624986843232546441 : Int) = (162672190605956951689 : Int) * 537001513021 * 537001513021 := rfl
  have hBridge6 : (q11EdgeS000G016082F01LogY * q11EdgeS000G016082F01LogY) = N3.frac (162672190605956951689) (288370624986843232546441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082F01LogY ^ 2) = (q11EdgeS000G016082F01LogY * q11EdgeS000G016082F01LogY) := pow_two q11EdgeS000G016082F01LogY
  have hBridge8 : (q11EdgeS000G016082F01LogY ^ 2) = N3.frac (162672190605956951689) (288370624986843232546441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082F01LogH2 = N3.frac (215908927036211777536085422512666824538621454713668069431083846393872864) (1079109634012441426671011991207262143459267080049747424736639185033985445) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G016082F01LogH3 = N3.frac (748747076923108899670298367624811896220309576765) (5238929893384062193062034453027852850512971288303) := rfl
  have hInt19 : (288370624986843232546441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5238929893384062193062034453027852850512971288303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (215821926802488285334202398241452428691853416009949484947327837006797089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (162672190605956951689 : Int) * (748747076923108899670298367624811896220309576765 : Int) * (215821926802488285334202398241452428691853416009949484947327837006797089 : Int) = (17400046744698440376604854242879169353607740743716896751201877415155 : Int) * 288370624986843232546441 * 5238929893384062193062034453027852850512971288303 := rfl
  have hBridge23 : ((q11EdgeS000G016082F01LogY ^ 2) * q11EdgeS000G016082F01LogH3) = N3.frac (17400046744698440376604854242879169353607740743716896751201877415155) (215821926802488285334202398241452428691853416009949484947327837006797089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (215821926802488285334202398241452428691853416009949484947327837006797089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1079109634012441426671011991207262143459267080049747424736639185033985445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 215821926802488285334202398241452428691853416009949484947327837006797089 + (17400046744698440376604854242879169353607740743716896751201877415155 : Int) * 5) * (1079109634012441426671011991207262143459267080049747424736639185033985445 : Int) = (215908927036211777536085422512666824538621454713668069431083846393872864 : Int) * 5 * 215821926802488285334202398241452428691853416009949484947327837006797089 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G016082F01LogY ^ 2) * q11EdgeS000G016082F01LogH3)) = N3.frac (215908927036211777536085422512666824538621454713668069431083846393872864) (1079109634012441426671011991207262143459267080049747424736639185033985445) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1079109634012441426671011991207262143459267080049747424736639185033985445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1079109634012441426671011991207262143459267080049747424736639185033985445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (215908927036211777536085422512666824538621454713668069431083846393872864 : Int) * 1079109634012441426671011991207262143459267080049747424736639185033985445 = (215908927036211777536085422512666824538621454713668069431083846393872864 : Int) * 1079109634012441426671011991207262143459267080049747424736639185033985445 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G016082F01LogY ^ 2) * q11EdgeS000G016082F01LogH3)) = q11EdgeS000G016082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G016082F01LogY ^ 2) 2 3 q11EdgeS000G016082F01LogH3 q11EdgeS000G016082F01LogH2 q11EdgeS000G016082F01LogH3_exact hBridge32
theorem q11EdgeS000G016082F01LogH1_exact : hsum (q11EdgeS000G016082F01LogY ^ 2) 1 5 = q11EdgeS000G016082F01LogH1 := by
  have hBridge1 : q11EdgeS000G016082F01LogY = N3.frac (-12754300867) (537001513021) := rfl
  have hInt2 : (537001513021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (537001513021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (288370624986843232546441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12754300867 : Int) * (-12754300867 : Int) * (288370624986843232546441 : Int) = (162672190605956951689 : Int) * 537001513021 * 537001513021 := rfl
  have hBridge6 : (q11EdgeS000G016082F01LogY * q11EdgeS000G016082F01LogY) = N3.frac (162672190605956951689) (288370624986843232546441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082F01LogY ^ 2) = (q11EdgeS000G016082F01LogY * q11EdgeS000G016082F01LogY) := pow_two q11EdgeS000G016082F01LogY
  have hBridge8 : (q11EdgeS000G016082F01LogY ^ 2) = N3.frac (162672190605956951689) (288370624986843232546441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082F01LogH1 = N3.frac (103762962241296161452229741373083109806975390317767405513408851977491960966347905573887882917711) (311183519589491397473414543842025677386190985466481934475218509351347638678865759293914280551245) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G016082F01LogH2 = N3.frac (215908927036211777536085422512666824538621454713668069431083846393872864) (1079109634012441426671011991207262143459267080049747424736639185033985445) := rfl
  have hInt19 : (288370624986843232546441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1079109634012441426671011991207262143459267080049747424736639185033985445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (311183519589491397473414543842025677386190985466481934475218509351347638678865759293914280551245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (162672190605956951689 : Int) * (215908927036211777536085422512666824538621454713668069431083846393872864 : Int) * (311183519589491397473414543842025677386190985466481934475218509351347638678865759293914280551245 : Int) = (35122378132362294424893425741217344911728495606760688336015527042748073392652475916456067296 : Int) * 288370624986843232546441 * 1079109634012441426671011991207262143459267080049747424736639185033985445 := rfl
  have hBridge23 : ((q11EdgeS000G016082F01LogY ^ 2) * q11EdgeS000G016082F01LogH2) = N3.frac (35122378132362294424893425741217344911728495606760688336015527042748073392652475916456067296) (311183519589491397473414543842025677386190985466481934475218509351347638678865759293914280551245) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (311183519589491397473414543842025677386190985466481934475218509351347638678865759293914280551245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (311183519589491397473414543842025677386190985466481934475218509351347638678865759293914280551245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 311183519589491397473414543842025677386190985466481934475218509351347638678865759293914280551245 + (35122378132362294424893425741217344911728495606760688336015527042748073392652475916456067296 : Int) * 3) * (311183519589491397473414543842025677386190985466481934475218509351347638678865759293914280551245 : Int) = (103762962241296161452229741373083109806975390317767405513408851977491960966347905573887882917711 : Int) * 3 * 311183519589491397473414543842025677386190985466481934475218509351347638678865759293914280551245 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G016082F01LogY ^ 2) * q11EdgeS000G016082F01LogH2)) = N3.frac (103762962241296161452229741373083109806975390317767405513408851977491960966347905573887882917711) (311183519589491397473414543842025677386190985466481934475218509351347638678865759293914280551245) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (311183519589491397473414543842025677386190985466481934475218509351347638678865759293914280551245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (311183519589491397473414543842025677386190985466481934475218509351347638678865759293914280551245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (103762962241296161452229741373083109806975390317767405513408851977491960966347905573887882917711 : Int) * 311183519589491397473414543842025677386190985466481934475218509351347638678865759293914280551245 = (103762962241296161452229741373083109806975390317767405513408851977491960966347905573887882917711 : Int) * 311183519589491397473414543842025677386190985466481934475218509351347638678865759293914280551245 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G016082F01LogY ^ 2) * q11EdgeS000G016082F01LogH2)) = q11EdgeS000G016082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G016082F01LogY ^ 2) 1 4 q11EdgeS000G016082F01LogH2 q11EdgeS000G016082F01LogH1 q11EdgeS000G016082F01LogH2_exact hBridge32
theorem q11EdgeS000G016082F01LogH0_exact : hsum (q11EdgeS000G016082F01LogY ^ 2) 0 6 = q11EdgeS000G016082F01LogH0 := by
  have hBridge1 : q11EdgeS000G016082F01LogY = N3.frac (-12754300867) (537001513021) := rfl
  have hInt2 : (537001513021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (537001513021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (288370624986843232546441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12754300867 : Int) * (-12754300867 : Int) * (288370624986843232546441 : Int) = (162672190605956951689 : Int) * 537001513021 * 537001513021 := rfl
  have hBridge6 : (q11EdgeS000G016082F01LogY * q11EdgeS000G016082F01LogY) = N3.frac (162672190605956951689) (288370624986843232546441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082F01LogY ^ 2) = (q11EdgeS000G016082F01LogY * q11EdgeS000G016082F01LogY) := pow_two q11EdgeS000G016082F01LogY
  have hBridge8 : (q11EdgeS000G016082F01LogY ^ 2) = N3.frac (162672190605956951689) (288370624986843232546441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082F01LogH0 = N3.frac (89753065377998763362232997386940756217517866563016087261413001848842258245787279776108000208433365903197330695332332924) (89736186029627208518913012965262613259519017112502703972941522254424666237830059397699711508132075551351170802542869045) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G016082F01LogH1 = N3.frac (103762962241296161452229741373083109806975390317767405513408851977491960966347905573887882917711) (311183519589491397473414543842025677386190985466481934475218509351347638678865759293914280551245) := rfl
  have hInt19 : (288370624986843232546441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (311183519589491397473414543842025677386190985466481934475218509351347638678865759293914280551245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (89736186029627208518913012965262613259519017112502703972941522254424666237830059397699711508132075551351170802542869045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (162672190605956951689 : Int) * (103762962241296161452229741373083109806975390317767405513408851977491960966347905573887882917711 : Int) * (89736186029627208518913012965262613259519017112502703972941522254424666237830059397699711508132075551351170802542869045 : Int) = (16879348371554843319984421678142957998849450513383288471479594417592007957220378408288700301290351846159892789463879 : Int) * 288370624986843232546441 * 311183519589491397473414543842025677386190985466481934475218509351347638678865759293914280551245 := rfl
  have hBridge23 : ((q11EdgeS000G016082F01LogY ^ 2) * q11EdgeS000G016082F01LogH1) = N3.frac (16879348371554843319984421678142957998849450513383288471479594417592007957220378408288700301290351846159892789463879) (89736186029627208518913012965262613259519017112502703972941522254424666237830059397699711508132075551351170802542869045) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (89736186029627208518913012965262613259519017112502703972941522254424666237830059397699711508132075551351170802542869045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (89736186029627208518913012965262613259519017112502703972941522254424666237830059397699711508132075551351170802542869045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 89736186029627208518913012965262613259519017112502703972941522254424666237830059397699711508132075551351170802542869045 + (16879348371554843319984421678142957998849450513383288471479594417592007957220378408288700301290351846159892789463879 : Int) * 1) * (89736186029627208518913012965262613259519017112502703972941522254424666237830059397699711508132075551351170802542869045 : Int) = (89753065377998763362232997386940756217517866563016087261413001848842258245787279776108000208433365903197330695332332924 : Int) * 1 * 89736186029627208518913012965262613259519017112502703972941522254424666237830059397699711508132075551351170802542869045 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G016082F01LogY ^ 2) * q11EdgeS000G016082F01LogH1)) = N3.frac (89753065377998763362232997386940756217517866563016087261413001848842258245787279776108000208433365903197330695332332924) (89736186029627208518913012965262613259519017112502703972941522254424666237830059397699711508132075551351170802542869045) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (89736186029627208518913012965262613259519017112502703972941522254424666237830059397699711508132075551351170802542869045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (89736186029627208518913012965262613259519017112502703972941522254424666237830059397699711508132075551351170802542869045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (89753065377998763362232997386940756217517866563016087261413001848842258245787279776108000208433365903197330695332332924 : Int) * 89736186029627208518913012965262613259519017112502703972941522254424666237830059397699711508132075551351170802542869045 = (89753065377998763362232997386940756217517866563016087261413001848842258245787279776108000208433365903197330695332332924 : Int) * 89736186029627208518913012965262613259519017112502703972941522254424666237830059397699711508132075551351170802542869045 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G016082F01LogY ^ 2) * q11EdgeS000G016082F01LogH1)) = q11EdgeS000G016082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G016082F01LogY ^ 2) 0 5 q11EdgeS000G016082F01LogH1 q11EdgeS000G016082F01LogH0 q11EdgeS000G016082F01LogH1_exact hBridge32
theorem q11EdgeS000G016082F01LogP0_exact : (q11EdgeS000G016082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G016082F01LogP0 := by
  have hBridge1 : q11EdgeS000G016082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G016082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G016082F01LogP1_exact : (q11EdgeS000G016082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G016082F01LogP1 := by
  have hBridge1 : q11EdgeS000G016082F01LogP1 = N3.frac (162672190605956951689) (288370624986843232546441) := rfl
  have hBridge2 : q11EdgeS000G016082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G016082F01LogY = N3.frac (-12754300867) (537001513021) := rfl
  have hInt4 : (537001513021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (537001513021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (288370624986843232546441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12754300867 : Int) * (-12754300867 : Int) * (288370624986843232546441 : Int) = (162672190605956951689 : Int) * 537001513021 * 537001513021 := rfl
  have hBridge8 : (q11EdgeS000G016082F01LogY * q11EdgeS000G016082F01LogY) = N3.frac (162672190605956951689) (288370624986843232546441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082F01LogY ^ 2) = (q11EdgeS000G016082F01LogY * q11EdgeS000G016082F01LogY) := pow_two q11EdgeS000G016082F01LogY
  have hBridge10 : (q11EdgeS000G016082F01LogY ^ 2) = N3.frac (162672190605956951689) (288370624986843232546441) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (288370624986843232546441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (288370624986843232546441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (162672190605956951689 : Int) * (288370624986843232546441 : Int) = (162672190605956951689 : Int) * 1 * 288370624986843232546441 := rfl
  have hBridge15 : (q11EdgeS000G016082F01LogP0 * (q11EdgeS000G016082F01LogY ^ 2)) = N3.frac (162672190605956951689) (288370624986843232546441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (288370624986843232546441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (288370624986843232546441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (162672190605956951689 : Int) * 288370624986843232546441 = (162672190605956951689 : Int) * 288370624986843232546441 := rfl
  have hBridge19 : (q11EdgeS000G016082F01LogP0 * (q11EdgeS000G016082F01LogY ^ 2)) = q11EdgeS000G016082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082F01LogY ^ 2) 0 q11EdgeS000G016082F01LogP0 q11EdgeS000G016082F01LogP1 q11EdgeS000G016082F01LogP0_exact hBridge19
theorem q11EdgeS000G016082F01LogP2_exact : (q11EdgeS000G016082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G016082F01LogP2 := by
  have hBridge1 : q11EdgeS000G016082F01LogP2 = N3.frac (26462241596540789121131485120225079952721) (83157617355302574493048165921077029373221766481) := rfl
  have hBridge2 : q11EdgeS000G016082F01LogP1 = N3.frac (162672190605956951689) (288370624986843232546441) := rfl
  have hBridge3 : q11EdgeS000G016082F01LogY = N3.frac (-12754300867) (537001513021) := rfl
  have hInt4 : (537001513021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (537001513021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (288370624986843232546441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12754300867 : Int) * (-12754300867 : Int) * (288370624986843232546441 : Int) = (162672190605956951689 : Int) * 537001513021 * 537001513021 := rfl
  have hBridge8 : (q11EdgeS000G016082F01LogY * q11EdgeS000G016082F01LogY) = N3.frac (162672190605956951689) (288370624986843232546441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082F01LogY ^ 2) = (q11EdgeS000G016082F01LogY * q11EdgeS000G016082F01LogY) := pow_two q11EdgeS000G016082F01LogY
  have hBridge10 : (q11EdgeS000G016082F01LogY ^ 2) = N3.frac (162672190605956951689) (288370624986843232546441) := hBridge9.trans hBridge8
  have hInt11 : (288370624986843232546441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (288370624986843232546441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (83157617355302574493048165921077029373221766481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (162672190605956951689 : Int) * (162672190605956951689 : Int) * (83157617355302574493048165921077029373221766481 : Int) = (26462241596540789121131485120225079952721 : Int) * 288370624986843232546441 * 288370624986843232546441 := rfl
  have hBridge15 : (q11EdgeS000G016082F01LogP1 * (q11EdgeS000G016082F01LogY ^ 2)) = N3.frac (26462241596540789121131485120225079952721) (83157617355302574493048165921077029373221766481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (83157617355302574493048165921077029373221766481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (83157617355302574493048165921077029373221766481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (26462241596540789121131485120225079952721 : Int) * 83157617355302574493048165921077029373221766481 = (26462241596540789121131485120225079952721 : Int) * 83157617355302574493048165921077029373221766481 := rfl
  have hBridge19 : (q11EdgeS000G016082F01LogP1 * (q11EdgeS000G016082F01LogY ^ 2)) = q11EdgeS000G016082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082F01LogY ^ 2) 1 q11EdgeS000G016082F01LogP1 q11EdgeS000G016082F01LogP2 q11EdgeS000G016082F01LogP1_exact hBridge19
theorem q11EdgeS000G016082F01LogP3_exact : (q11EdgeS000G016082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G016082F01LogP3 := by
  have hBridge1 : q11EdgeS000G016082F01LogP3 = N3.frac (4304670808853365843360347145450835146847272658707121401095769) (23980214089165365037133599804605825410205935112216609438591981889644121) := rfl
  have hBridge2 : q11EdgeS000G016082F01LogP2 = N3.frac (26462241596540789121131485120225079952721) (83157617355302574493048165921077029373221766481) := rfl
  have hBridge3 : q11EdgeS000G016082F01LogY = N3.frac (-12754300867) (537001513021) := rfl
  have hInt4 : (537001513021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (537001513021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (288370624986843232546441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12754300867 : Int) * (-12754300867 : Int) * (288370624986843232546441 : Int) = (162672190605956951689 : Int) * 537001513021 * 537001513021 := rfl
  have hBridge8 : (q11EdgeS000G016082F01LogY * q11EdgeS000G016082F01LogY) = N3.frac (162672190605956951689) (288370624986843232546441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082F01LogY ^ 2) = (q11EdgeS000G016082F01LogY * q11EdgeS000G016082F01LogY) := pow_two q11EdgeS000G016082F01LogY
  have hBridge10 : (q11EdgeS000G016082F01LogY ^ 2) = N3.frac (162672190605956951689) (288370624986843232546441) := hBridge9.trans hBridge8
  have hInt11 : (83157617355302574493048165921077029373221766481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (288370624986843232546441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (23980214089165365037133599804605825410205935112216609438591981889644121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26462241596540789121131485120225079952721 : Int) * (162672190605956951689 : Int) * (23980214089165365037133599804605825410205935112216609438591981889644121 : Int) = (4304670808853365843360347145450835146847272658707121401095769 : Int) * 83157617355302574493048165921077029373221766481 * 288370624986843232546441 := rfl
  have hBridge15 : (q11EdgeS000G016082F01LogP2 * (q11EdgeS000G016082F01LogY ^ 2)) = N3.frac (4304670808853365843360347145450835146847272658707121401095769) (23980214089165365037133599804605825410205935112216609438591981889644121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (23980214089165365037133599804605825410205935112216609438591981889644121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (23980214089165365037133599804605825410205935112216609438591981889644121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4304670808853365843360347145450835146847272658707121401095769 : Int) * 23980214089165365037133599804605825410205935112216609438591981889644121 = (4304670808853365843360347145450835146847272658707121401095769 : Int) * 23980214089165365037133599804605825410205935112216609438591981889644121 := rfl
  have hBridge19 : (q11EdgeS000G016082F01LogP2 * (q11EdgeS000G016082F01LogY ^ 2)) = q11EdgeS000G016082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082F01LogY ^ 2) 2 q11EdgeS000G016082F01LogP2 q11EdgeS000G016082F01LogP3 q11EdgeS000G016082F01LogP2_exact hBridge19
theorem q11EdgeS000G016082F01LogP4_exact : (q11EdgeS000G016082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G016082F01LogP4 := by
  have hBridge1 : q11EdgeS000G016082F01LogP4 = N3.frac (700250230313693611968032189140884507300838208121846026025718891008156887595303841) (6915189324210919943853656529822792830804244121477376321671522430029947526197016873198095123361) := rfl
  have hBridge2 : q11EdgeS000G016082F01LogP3 = N3.frac (4304670808853365843360347145450835146847272658707121401095769) (23980214089165365037133599804605825410205935112216609438591981889644121) := rfl
  have hBridge3 : q11EdgeS000G016082F01LogY = N3.frac (-12754300867) (537001513021) := rfl
  have hInt4 : (537001513021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (537001513021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (288370624986843232546441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12754300867 : Int) * (-12754300867 : Int) * (288370624986843232546441 : Int) = (162672190605956951689 : Int) * 537001513021 * 537001513021 := rfl
  have hBridge8 : (q11EdgeS000G016082F01LogY * q11EdgeS000G016082F01LogY) = N3.frac (162672190605956951689) (288370624986843232546441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082F01LogY ^ 2) = (q11EdgeS000G016082F01LogY * q11EdgeS000G016082F01LogY) := pow_two q11EdgeS000G016082F01LogY
  have hBridge10 : (q11EdgeS000G016082F01LogY ^ 2) = N3.frac (162672190605956951689) (288370624986843232546441) := hBridge9.trans hBridge8
  have hInt11 : (23980214089165365037133599804605825410205935112216609438591981889644121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (288370624986843232546441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6915189324210919943853656529822792830804244121477376321671522430029947526197016873198095123361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4304670808853365843360347145450835146847272658707121401095769 : Int) * (162672190605956951689 : Int) * (6915189324210919943853656529822792830804244121477376321671522430029947526197016873198095123361 : Int) = (700250230313693611968032189140884507300838208121846026025718891008156887595303841 : Int) * 23980214089165365037133599804605825410205935112216609438591981889644121 * 288370624986843232546441 := rfl
  have hBridge15 : (q11EdgeS000G016082F01LogP3 * (q11EdgeS000G016082F01LogY ^ 2)) = N3.frac (700250230313693611968032189140884507300838208121846026025718891008156887595303841) (6915189324210919943853656529822792830804244121477376321671522430029947526197016873198095123361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6915189324210919943853656529822792830804244121477376321671522430029947526197016873198095123361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6915189324210919943853656529822792830804244121477376321671522430029947526197016873198095123361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (700250230313693611968032189140884507300838208121846026025718891008156887595303841 : Int) * 6915189324210919943853656529822792830804244121477376321671522430029947526197016873198095123361 = (700250230313693611968032189140884507300838208121846026025718891008156887595303841 : Int) * 6915189324210919943853656529822792830804244121477376321671522430029947526197016873198095123361 := rfl
  have hBridge19 : (q11EdgeS000G016082F01LogP3 * (q11EdgeS000G016082F01LogY ^ 2)) = q11EdgeS000G016082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082F01LogY ^ 2) 3 q11EdgeS000G016082F01LogP3 q11EdgeS000G016082F01LogP4 q11EdgeS000G016082F01LogP3_exact hBridge19
theorem q11EdgeS000G016082F01LogP5_exact : (q11EdgeS000G016082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G016082F01LogP5 := by
  have hBridge1 : q11EdgeS000G016082F01LogP5 = N3.frac (113911238937454421828255969540502694787338203956079065764495468142631367478836289172401922964113137449) (1994137467325049078198066954783613627989311491388948977176478272320548138618445764393326922402935012252248240056508201) := rfl
  have hBridge2 : q11EdgeS000G016082F01LogP4 = N3.frac (700250230313693611968032189140884507300838208121846026025718891008156887595303841) (6915189324210919943853656529822792830804244121477376321671522430029947526197016873198095123361) := rfl
  have hBridge3 : q11EdgeS000G016082F01LogY = N3.frac (-12754300867) (537001513021) := rfl
  have hInt4 : (537001513021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (537001513021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (288370624986843232546441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12754300867 : Int) * (-12754300867 : Int) * (288370624986843232546441 : Int) = (162672190605956951689 : Int) * 537001513021 * 537001513021 := rfl
  have hBridge8 : (q11EdgeS000G016082F01LogY * q11EdgeS000G016082F01LogY) = N3.frac (162672190605956951689) (288370624986843232546441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082F01LogY ^ 2) = (q11EdgeS000G016082F01LogY * q11EdgeS000G016082F01LogY) := pow_two q11EdgeS000G016082F01LogY
  have hBridge10 : (q11EdgeS000G016082F01LogY ^ 2) = N3.frac (162672190605956951689) (288370624986843232546441) := hBridge9.trans hBridge8
  have hInt11 : (6915189324210919943853656529822792830804244121477376321671522430029947526197016873198095123361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (288370624986843232546441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1994137467325049078198066954783613627989311491388948977176478272320548138618445764393326922402935012252248240056508201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (700250230313693611968032189140884507300838208121846026025718891008156887595303841 : Int) * (162672190605956951689 : Int) * (1994137467325049078198066954783613627989311491388948977176478272320548138618445764393326922402935012252248240056508201 : Int) = (113911238937454421828255969540502694787338203956079065764495468142631367478836289172401922964113137449 : Int) * 6915189324210919943853656529822792830804244121477376321671522430029947526197016873198095123361 * 288370624986843232546441 := rfl
  have hBridge15 : (q11EdgeS000G016082F01LogP4 * (q11EdgeS000G016082F01LogY ^ 2)) = N3.frac (113911238937454421828255969540502694787338203956079065764495468142631367478836289172401922964113137449) (1994137467325049078198066954783613627989311491388948977176478272320548138618445764393326922402935012252248240056508201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1994137467325049078198066954783613627989311491388948977176478272320548138618445764393326922402935012252248240056508201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1994137467325049078198066954783613627989311491388948977176478272320548138618445764393326922402935012252248240056508201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (113911238937454421828255969540502694787338203956079065764495468142631367478836289172401922964113137449 : Int) * 1994137467325049078198066954783613627989311491388948977176478272320548138618445764393326922402935012252248240056508201 = (113911238937454421828255969540502694787338203956079065764495468142631367478836289172401922964113137449 : Int) * 1994137467325049078198066954783613627989311491388948977176478272320548138618445764393326922402935012252248240056508201 := rfl
  have hBridge19 : (q11EdgeS000G016082F01LogP4 * (q11EdgeS000G016082F01LogY ^ 2)) = q11EdgeS000G016082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082F01LogY ^ 2) 4 q11EdgeS000G016082F01LogP4 q11EdgeS000G016082F01LogP5 q11EdgeS000G016082F01LogP4_exact hBridge19
theorem q11EdgeS000G016082F01LogP6_exact : (q11EdgeS000G016082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G016082F01LogP6 := by
  have hBridge1 : q11EdgeS000G016082F01LogP6 = N3.frac (18530190772594290933643407226150796651938136862227453624582333179157711151240991915857115376764761302255647419913909701361) (575050667762205077907625662014898720028870658225332271361660735897517115427317531719184344414757330192208020969747528697294620254064029862641) := rfl
  have hBridge2 : q11EdgeS000G016082F01LogP5 = N3.frac (113911238937454421828255969540502694787338203956079065764495468142631367478836289172401922964113137449) (1994137467325049078198066954783613627989311491388948977176478272320548138618445764393326922402935012252248240056508201) := rfl
  have hBridge3 : q11EdgeS000G016082F01LogY = N3.frac (-12754300867) (537001513021) := rfl
  have hInt4 : (537001513021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (537001513021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (288370624986843232546441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12754300867 : Int) * (-12754300867 : Int) * (288370624986843232546441 : Int) = (162672190605956951689 : Int) * 537001513021 * 537001513021 := rfl
  have hBridge8 : (q11EdgeS000G016082F01LogY * q11EdgeS000G016082F01LogY) = N3.frac (162672190605956951689) (288370624986843232546441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082F01LogY ^ 2) = (q11EdgeS000G016082F01LogY * q11EdgeS000G016082F01LogY) := pow_two q11EdgeS000G016082F01LogY
  have hBridge10 : (q11EdgeS000G016082F01LogY ^ 2) = N3.frac (162672190605956951689) (288370624986843232546441) := hBridge9.trans hBridge8
  have hInt11 : (1994137467325049078198066954783613627989311491388948977176478272320548138618445764393326922402935012252248240056508201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (288370624986843232546441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (575050667762205077907625662014898720028870658225332271361660735897517115427317531719184344414757330192208020969747528697294620254064029862641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (113911238937454421828255969540502694787338203956079065764495468142631367478836289172401922964113137449 : Int) * (162672190605956951689 : Int) * (575050667762205077907625662014898720028870658225332271361660735897517115427317531719184344414757330192208020969747528697294620254064029862641 : Int) = (18530190772594290933643407226150796651938136862227453624582333179157711151240991915857115376764761302255647419913909701361 : Int) * 1994137467325049078198066954783613627989311491388948977176478272320548138618445764393326922402935012252248240056508201 * 288370624986843232546441 := rfl
  have hBridge15 : (q11EdgeS000G016082F01LogP5 * (q11EdgeS000G016082F01LogY ^ 2)) = N3.frac (18530190772594290933643407226150796651938136862227453624582333179157711151240991915857115376764761302255647419913909701361) (575050667762205077907625662014898720028870658225332271361660735897517115427317531719184344414757330192208020969747528697294620254064029862641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (575050667762205077907625662014898720028870658225332271361660735897517115427317531719184344414757330192208020969747528697294620254064029862641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (575050667762205077907625662014898720028870658225332271361660735897517115427317531719184344414757330192208020969747528697294620254064029862641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18530190772594290933643407226150796651938136862227453624582333179157711151240991915857115376764761302255647419913909701361 : Int) * 575050667762205077907625662014898720028870658225332271361660735897517115427317531719184344414757330192208020969747528697294620254064029862641 = (18530190772594290933643407226150796651938136862227453624582333179157711151240991915857115376764761302255647419913909701361 : Int) * 575050667762205077907625662014898720028870658225332271361660735897517115427317531719184344414757330192208020969747528697294620254064029862641 := rfl
  have hBridge19 : (q11EdgeS000G016082F01LogP5 * (q11EdgeS000G016082F01LogY ^ 2)) = q11EdgeS000G016082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082F01LogY ^ 2) 5 q11EdgeS000G016082F01LogP5 q11EdgeS000G016082F01LogP6 q11EdgeS000G016082F01LogP5_exact hBridge19
def q11EdgeS000G016082F01LogPositive : QI := ⟨((1498127401965 : Rat) / 549755813888), ((749063700983 : Rat) / 274877906944)⟩
theorem q11EdgeS000G016082F01LogPositive_exact : logPos q11EdgeS000G016082F01LogArgument q11EdgeS000G016082F01LogK = q11EdgeS000G016082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G016082F01LogArgument q11EdgeS000G016082F01LogK q11EdgeS000G016082F01LogDown q11EdgeS000G016082F01LogUp q11EdgeS000G016082F01LogY q11EdgeS000G016082F01LogH0 q11EdgeS000G016082F01LogP6 q11EdgeS000G016082F01LogPositive
    q11EdgeS000G016082F01LogDown_exact q11EdgeS000G016082F01LogUp_exact q11EdgeS000G016082F01LogY_exact q11EdgeS000G016082F01LogH0_exact q11EdgeS000G016082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G016082F01LogDown = N3.frac (262123606077) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G016082F01LogUp = N3.frac (1048494424309) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G016082F01LogY = N3.frac (-12754300867) (537001513021) := rfl
  have hBridge7 : q11EdgeS000G016082F01LogH0 = N3.frac (89753065377998763362232997386940756217517866563016087261413001848842258245787279776108000208433365903197330695332332924) (89736186029627208518913012965262613259519017112502703972941522254424666237830059397699711508132075551351170802542869045) := rfl
  have hBridge8 : q11EdgeS000G016082F01LogP6 = N3.frac (18530190772594290933643407226150796651938136862227453624582333179157711151240991915857115376764761302255647419913909701361) (575050667762205077907625662014898720028870658225332271361660735897517115427317531719184344414757330192208020969747528697294620254064029862641) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (262123606077 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 262123606076 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G016082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (537001513021 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 537001513020 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-12754300867 : Int) * 1 < (0 : Int) * 537001513021 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12754300866 rfl
  have hBridge16 : q11EdgeS000G016082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G016082F01LogY) = N3.frac (12754300867) (537001513021) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-12754300867) (537001513021))
  have hInt18 : (537001513021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (89736186029627208518913012965262613259519017112502703972941522254424666237830059397699711508132075551351170802542869045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (48188467670643733707244948456631813034966088720136742609423265294580988681577677724439045046882130316576661501865319511379265334945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-12754300867 : Int) * (89753065377998763362232997386940756217517866563016087261413001848842258245787279776108000208433365903197330695332332924 : Int) * (48188467670643733707244948456631813034966088720136742609423265294580988681577677724439045046882130316576661501865319511379265334945 : Int) = (-1144737599566517310275856153628267221502723766092666391893187505125761417290482601545985832944057859450877952959562886665705845108 : Int) * 537001513021 * 89736186029627208518913012965262613259519017112502703972941522254424666237830059397699711508132075551351170802542869045 := rfl
  have hBridge22 : (q11EdgeS000G016082F01LogY * q11EdgeS000G016082F01LogH0) = N3.frac (-1144737599566517310275856153628267221502723766092666391893187505125761417290482601545985832944057859450877952959562886665705845108) (48188467670643733707244948456631813034966088720136742609423265294580988681577677724439045046882130316576661501865319511379265334945) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (48188467670643733707244948456631813034966088720136742609423265294580988681577677724439045046882130316576661501865319511379265334945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48188467670643733707244948456631813034966088720136742609423265294580988681577677724439045046882130316576661501865319511379265334945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1144737599566517310275856153628267221502723766092666391893187505125761417290482601545985832944057859450877952959562886665705845108 : Int) * (48188467670643733707244948456631813034966088720136742609423265294580988681577677724439045046882130316576661501865319511379265334945 : Int) = (-2289475199133034620551712307256534443005447532185332783786375010251522834580965203091971665888115718901755905919125773331411690216 : Int) * 1 * 48188467670643733707244948456631813034966088720136742609423265294580988681577677724439045046882130316576661501865319511379265334945 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G016082F01LogY * q11EdgeS000G016082F01LogH0)) = N3.frac (-2289475199133034620551712307256534443005447532185332783786375010251522834580965203091971665888115718901755905919125773331411690216) (48188467670643733707244948456631813034966088720136742609423265294580988681577677724439045046882130316576661501865319511379265334945) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (537001513021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (575050667762205077907625662014898720028870658225332271361660735897517115427317531719184344414757330192208020969747528697294620254064029862641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (308803078652040515075684161375687380099579820268915608471670363068254979381713015488601152242740657073766192005526518578822828185836015460450743802948461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12754300867 : Int) * (18530190772594290933643407226150796651938136862227453624582333179157711151240991915857115376764761302255647419913909701361 : Int) * (308803078652040515075684161375687380099579820268915608471670363068254979381713015488601152242740657073766192005526518578822828185836015460450743802948461 : Int) = (236339628236574764694218348253329170810555276212272271315212744579814061666008551318356397697989826732407252943454291569428313379987 : Int) * 537001513021 * 575050667762205077907625662014898720028870658225332271361660735897517115427317531719184344414757330192208020969747528697294620254064029862641 := rfl
  have hBridge32 : ((-q11EdgeS000G016082F01LogY) * q11EdgeS000G016082F01LogP6) = N3.frac (236339628236574764694218348253329170810555276212272271315212744579814061666008551318356397697989826732407252943454291569428313379987) (308803078652040515075684161375687380099579820268915608471670363068254979381713015488601152242740657073766192005526518578822828185836015460450743802948461) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (537001513021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (537001513021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (288370624986843232546441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-12754300867 : Int) * (-12754300867 : Int) * (288370624986843232546441 : Int) = (162672190605956951689 : Int) * 537001513021 * 537001513021 := rfl
  have hBridge37 : (q11EdgeS000G016082F01LogY * q11EdgeS000G016082F01LogY) = N3.frac (162672190605956951689) (288370624986843232546441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G016082F01LogY ^ 2) = (q11EdgeS000G016082F01LogY * q11EdgeS000G016082F01LogY) := pow_two q11EdgeS000G016082F01LogY
  have hBridge39 : (q11EdgeS000G016082F01LogY ^ 2) = N3.frac (162672190605956951689) (288370624986843232546441) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (288370624986843232546441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (288370624986843232546441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 288370624986843232546441 - (162672190605956951689 : Int) * 1) * (288370624986843232546441 : Int) = (288207952796237275594752 : Int) * 1 * 288370624986843232546441 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G016082F01LogY ^ 2)) = N3.frac (288207952796237275594752) (288370624986843232546441) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (308803078652040515075684161375687380099579820268915608471670363068254979381713015488601152242740657073766192005526518578822828185836015460450743802948461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (288370624986843232546441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (308628880349864338367946348976988512873995530960677200300335198953026699250036160021877389206197241725220374925310599313055794750032282543786886474760192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (288207952796237275594752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (236339628236574764694218348253329170810555276212272271315212744579814061666008551318356397697989826732407252943454291569428313379987 : Int) * 288370624986843232546441 * (308628880349864338367946348976988512873995530960677200300335198953026699250036160021877389206197241725220374925310599313055794750032282543786886474760192 : Int) = (236339628236574764694218348253329170810555276212272271315212744579814061666008551318356397697989826732407252943454291569428313379987 : Int) * 308803078652040515075684161375687380099579820268915608471670363068254979381713015488601152242740657073766192005526518578822828185836015460450743802948461 * (288207952796237275594752 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G016082F01LogY) * q11EdgeS000G016082F01LogP6) / ((1 : Rat) - (q11EdgeS000G016082F01LogY ^ 2))) = N3.frac (236339628236574764694218348253329170810555276212272271315212744579814061666008551318356397697989826732407252943454291569428313379987) (308628880349864338367946348976988512873995530960677200300335198953026699250036160021877389206197241725220374925310599313055794750032282543786886474760192) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (308628880349864338367946348976988512873995530960677200300335198953026699250036160021877389206197241725220374925310599313055794750032282543786886474760192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (154314440174932169183973174488494256436997765480338600150167599476513349625018080010938694603098620862610187462655299656527897375016141271893443237380096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (236339628236574764694218348253329170810555276212272271315212744579814061666008551318356397697989826732407252943454291569428313379987 : Int) * (154314440174932169183973174488494256436997765480338600150167599476513349625018080010938694603098620862610187462655299656527897375016141271893443237380096 : Int) = (236339628236574764694218348253329170810555276212272271315212744579814061666008551318356397697989826732407252943454291569428313379987 : Int) * 1 * 308628880349864338367946348976988512873995530960677200300335198953026699250036160021877389206197241725220374925310599313055794750032282543786886474760192 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G016082F01LogY) * q11EdgeS000G016082F01LogP6) / ((1 : Rat) - (q11EdgeS000G016082F01LogY ^ 2)))) = N3.frac (236339628236574764694218348253329170810555276212272271315212744579814061666008551318356397697989826732407252943454291569428313379987) (154314440174932169183973174488494256436997765480338600150167599476513349625018080010938694603098620862610187462655299656527897375016141271893443237380096) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS000G016082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS000G016082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G016082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G016082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1048494424309 : Int) * 274877906944 - (262123606077 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS000G016082F01LogUp - q11EdgeS000G016082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1048494424308 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (262123606077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (1048494424308 : Int) = (1 : Int) * 1099511627776 * (262123606077 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G016082F01LogUp - q11EdgeS000G016082F01LogDown) / q11EdgeS000G016082F01LogDown) = N3.frac (1) (1048494424308) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (48188467670643733707244948456631813034966088720136742609423265294580988681577677724439045046882130316576661501865319511379265334945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (154314440174932169183973174488494256436997765480338600150167599476513349625018080010938694603098620862610187462655299656527897375016141271893443237380096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (2314716602623982537759597617327413846554966482205079002252513992147700244375271200164080419046479312939152811939829494847918460625242119078401648560701440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-2289475199133034620551712307256534443005447532185332783786375010251522834580965203091971665888115718901755905919125773331411690216 : Int) * 154314440174932169183973174488494256436997765480338600150167599476513349625018080010938694603098620862610187462655299656527897375016141271893443237380096 - (236339628236574764694218348253329170810555276212272271315212744579814061666008551318356397697989826732407252943454291569428313379987 : Int) * 48188467670643733707244948456631813034966088720136742609423265294580988681577677724439045046882130316576661501865319511379265334945) * (2314716602623982537759597617327413846554966482205079002252513992147700244375271200164080419046479312939152811939829494847918460625242119078401648560701440 : Int) = (-109974160019981596442502747182069545002469686407521199609263337243365561594577937147120282685009028699275813629160619410106206327967581989064052530590877 : Int) * 48188467670643733707244948456631813034966088720136742609423265294580988681577677724439045046882130316576661501865319511379265334945 * 154314440174932169183973174488494256436997765480338600150167599476513349625018080010938694603098620862610187462655299656527897375016141271893443237380096 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G016082F01LogY * q11EdgeS000G016082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G016082F01LogY) * q11EdgeS000G016082F01LogP6) / ((1 : Rat) - (q11EdgeS000G016082F01LogY ^ 2))))) = N3.frac (-109974160019981596442502747182069545002469686407521199609263337243365561594577937147120282685009028699275813629160619410106206327967581989064052530590877) (2314716602623982537759597617327413846554966482205079002252513992147700244375271200164080419046479312939152811939829494847918460625242119078401648560701440) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G016082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2314716602623982537759597617327413846554966482205079002252513992147700244375271200164080419046479312939152811939829494847918460625242119078401648560701440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (220748577368162397170982133610478768020149849148281002259494208540697121083762283340843240646980220121302872842772435650626989424251758487548985344000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-109974160019981596442502747182069545002469686407521199609263337243365561594577937147120282685009028699275813629160619410106206327967581989064052530590877 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 2314716602623982537759597617327413846554966482205079002252513992147700244375271200164080419046479312939152811939829494847918460625242119078401648560701440) * (220748577368162397170982133610478768020149849148281002259494208540697121083762283340843240646980220121302872842772435650626989424251758487548985344000000000000000000000 : Int) = (601557062873502121572737066574211666861619955993164542603536557625615220937595951669252607392577407428567584520750611174631537151022425061164786576251950337625145159667 : Int) * 2314716602623982537759597617327413846554966482205079002252513992147700244375271200164080419046479312939152811939829494847918460625242119078401648560701440 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G016082F01LogY * q11EdgeS000G016082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G016082F01LogY) * q11EdgeS000G016082F01LogP6) / ((1 : Rat) - (q11EdgeS000G016082F01LogY ^ 2))))) + ((q11EdgeS000G016082F01LogK : Rat) * L2.lo)) = N3.frac (601557062873502121572737066574211666861619955993164542603536557625615220937595951669252607392577407428567584520750611174631537151022425061164786576251950337625145159667) (220748577368162397170982133610478768020149849148281002259494208540697121083762283340843240646980220121302872842772435650626989424251758487548985344000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (48188467670643733707244948456631813034966088720136742609423265294580988681577677724439045046882130316576661501865319511379265334945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (154314440174932169183973174488494256436997765480338600150167599476513349625018080010938694603098620862610187462655299656527897375016141271893443237380096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (2314716602623982537759597617327413846554966482205079002252513992147700244375271200164080419046479312939152811939829494847918460625242119078401648560701440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-2289475199133034620551712307256534443005447532185332783786375010251522834580965203091971665888115718901755905919125773331411690216 : Int) * 154314440174932169183973174488494256436997765480338600150167599476513349625018080010938694603098620862610187462655299656527897375016141271893443237380096 + (236339628236574764694218348253329170810555276212272271315212744579814061666008551318356397697989826732407252943454291569428313379987 : Int) * 48188467670643733707244948456631813034966088720136742609423265294580988681577677724439045046882130316576661501865319511379265334945) * (2314716602623982537759597617327413846554966482205079002252513992147700244375271200164080419046479312939152811939829494847918460625242119078401648560701440 : Int) = (-109974160019981596435412558334972302061643135959921324484946678956997393455121554809725860835028772159725121698220924608133988739663953241981203129191267 : Int) * 48188467670643733707244948456631813034966088720136742609423265294580988681577677724439045046882130316576661501865319511379265334945 * 154314440174932169183973174488494256436997765480338600150167599476513349625018080010938694603098620862610187462655299656527897375016141271893443237380096 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G016082F01LogY * q11EdgeS000G016082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G016082F01LogY) * q11EdgeS000G016082F01LogP6) / ((1 : Rat) - (q11EdgeS000G016082F01LogY ^ 2))))) = N3.frac (-109974160019981596435412558334972302061643135959921324484946678956997393455121554809725860835028772159725121698220924608133988739663953241981203129191267) (2314716602623982537759597617327413846554966482205079002252513992147700244375271200164080419046479312939152811939829494847918460625242119078401648560701440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (2314716602623982537759597617327413846554966482205079002252513992147700244375271200164080419046479312939152811939829494847918460625242119078401648560701440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1048494424308 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (2314716602623982537759597617327413846554966482205079002252513992147700244375271200164080419046479312939152811939829494847918460625242119078401648560701440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-109974160019981596435412558334972302061643135959921324484946678956997393455121554809725860835028772159725121698220924608133988739663953241981203129191267 : Int) * 1048494424308 + (1 : Int) * 2314716602623982537759597617327413846554966482205079002252513992147700244375271200164080419046479312939152811939829494847918460625242119078401648560701440) * (2314716602623982537759597617327413846554966482205079002252513992147700244375271200164080419046479312939152811939829494847918460625242119078401648560701440 : Int) = (-109974160017773938913388364889212836548230449972738755359378446358006005445929478517344823144254442576558939975804851137975334976485663701009520345631587 : Int) * 2314716602623982537759597617327413846554966482205079002252513992147700244375271200164080419046479312939152811939829494847918460625242119078401648560701440 * 1048494424308 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G016082F01LogY * q11EdgeS000G016082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G016082F01LogY) * q11EdgeS000G016082F01LogP6) / ((1 : Rat) - (q11EdgeS000G016082F01LogY ^ 2))))) + ((q11EdgeS000G016082F01LogUp - q11EdgeS000G016082F01LogDown) / q11EdgeS000G016082F01LogDown)) = N3.frac (-109974160017773938913388364889212836548230449972738755359378446358006005445929478517344823144254442576558939975804851137975334976485663701009520345631587) (2314716602623982537759597617327413846554966482205079002252513992147700244375271200164080419046479312939152811939829494847918460625242119078401648560701440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G016082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (2314716602623982537759597617327413846554966482205079002252513992147700244375271200164080419046479312939152811939829494847918460625242119078401648560701440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (220748577368162397170982133610478768020149849148281002259494208540697121083762283340843240646980220121302872842772435650626989424251758487548985344000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-109974160017773938913388364889212836548230449972738755359378446358006005445929478517344823144254442576558939975804851137975334976485663701009520345631587 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 2314716602623982537759597617327413846554966482205079002252513992147700244375271200164080419046479312939152811939829494847918460625242119078401648560701440) * (220748577368162397170982133610478768020149849148281002259494208540697121083762283340843240646980220121302872842772435650626989424251758487548985344000000000000000000000 : Int) = (601557062873712660202113787832694851543061990419290269268661904459242909551264251782774780369858565010218623198876153388442217788309682853394077159620276379448876257293 : Int) * 2314716602623982537759597617327413846554966482205079002252513992147700244375271200164080419046479312939152811939829494847918460625242119078401648560701440 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G016082F01LogY * q11EdgeS000G016082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G016082F01LogY) * q11EdgeS000G016082F01LogP6) / ((1 : Rat) - (q11EdgeS000G016082F01LogY ^ 2))))) + ((q11EdgeS000G016082F01LogUp - q11EdgeS000G016082F01LogDown) / q11EdgeS000G016082F01LogDown)) + ((q11EdgeS000G016082F01LogK : Rat) * L2.hi)) = N3.frac (601557062873712660202113787832694851543061990419290269268661904459242909551264251782774780369858565010218623198876153388442217788309682853394077159620276379448876257293) (220748577368162397170982133610478768020149849148281002259494208540697121083762283340843240646980220121302872842772435650626989424251758487548985344000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (220748577368162397170982133610478768020149849148281002259494208540697121083762283340843240646980220121302872842772435650626989424251758487548985344000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2996254803930 : Int) * 220748577368162397170982133610478768020149849148281002259494208540697121083762283340843240646980220121302872842772435650626989424251758487548985344000000000000000000000 ≤ (601557062873502121572737066574211666861619955993164542603536557625615220937595951669252607392577407428567584520750611174631537151022425061164786576251950337625145159667 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 124034908289717826064625667347954605328061045856274697186833208194372357900389357961510515723719214772119443988064631018047907611472422869252258896936132613750592110592 rfl
  have hInt115 : (601557062873502121572737066574211666861619955993164542603536557625615220937595951669252607392577407428567584520750611174631537151022425061164786576251950337625145159667 : Int) * 1099511627776 < ((2996254803930 : Int)+1) * 220748577368162397170982133610478768020149849148281002259494208540697121083762283340843240646980220121302872842772435650626989424251758487548985344000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 96713669078444571106356466262524162692088803292006305072661000346324763183372925379332724923261005349183428854707804632579081812779335618296726447063867386249407889407 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G016082F01LogY * q11EdgeS000G016082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G016082F01LogY) * q11EdgeS000G016082F01LogP6) / ((1 : Rat) - (q11EdgeS000G016082F01LogY ^ 2))))) + ((q11EdgeS000G016082F01LogK : Rat) * L2.lo))) = N3.frac (2996254803930) 1099511627776 := root129_rdn_cert (2996254803930 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (220748577368162397170982133610478768020149849148281002259494208540697121083762283340843240646980220121302872842772435650626989424251758487548985344000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2996254803932 : Int)-1) * 220748577368162397170982133610478768020149849148281002259494208540697121083762283340843240646980220121302872842772435650626989424251758487548985344000000000000000000000 < (601557062873712660202113787832694851543061990419290269268661904459242909551264251782774780369858565010218623198876153388442217788309682853394077159620276379448876257293 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 134776002017282192130313171554235128166438943510811843045886362412568697166277073539713114491436161237766815134876290765618774224587957526720072758837767430225021370367 rfl
  have hInt119 : (601557062873712660202113787832694851543061990419290269268661904459242909551264251782774780369858565010218623198876153388442217788309682853394077159620276379448876257293 : Int) * 1099511627776 ≤ (2996254803932 : Int) * 220748577368162397170982133610478768020149849148281002259494208540697121083762283340843240646980220121302872842772435650626989424251758487548985344000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 85972575350880205040668962056243639853710905637469159213607846128128423917485209801130126155544058883536057707896144885008215199663800960828912585162232569774978629632 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G016082F01LogY * q11EdgeS000G016082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G016082F01LogY) * q11EdgeS000G016082F01LogP6) / ((1 : Rat) - (q11EdgeS000G016082F01LogY ^ 2))))) + ((q11EdgeS000G016082F01LogUp - q11EdgeS000G016082F01LogDown) / q11EdgeS000G016082F01LogDown)) + ((q11EdgeS000G016082F01LogK : Rat) * L2.hi))) = N3.frac (2996254803932) 1099511627776 := root129_rup_cert (2996254803932 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G016082F01LogPositive.lo = N3.frac (1498127401965) (549755813888) := rfl
  have hBridge122 : q11EdgeS000G016082F01LogPositive.hi = N3.frac (749063700983) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2996254803930 : Int) * 549755813888 = (1498127401965 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G016082F01LogY * q11EdgeS000G016082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G016082F01LogY) * q11EdgeS000G016082F01LogP6) / ((1 : Rat) - (q11EdgeS000G016082F01LogY ^ 2))))) + ((q11EdgeS000G016082F01LogK : Rat) * L2.lo))) = q11EdgeS000G016082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2996254803932 : Int) * 274877906944 = (749063700983 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G016082F01LogY * q11EdgeS000G016082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G016082F01LogY) * q11EdgeS000G016082F01LogP6) / ((1 : Rat) - (q11EdgeS000G016082F01LogY ^ 2))))) + ((q11EdgeS000G016082F01LogUp - q11EdgeS000G016082F01LogDown) / q11EdgeS000G016082F01LogDown)) + ((q11EdgeS000G016082F01LogK : Rat) * L2.hi))) = q11EdgeS000G016082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G016082F01LogValue : QI := ⟨((1498127401965 : Rat) / 549755813888), ((749063700983 : Rat) / 274877906944)⟩
theorem q11EdgeS000G016082F01LogValue_exact : logI q11EdgeS000G016082F01LogArgument = q11EdgeS000G016082F01LogValue := by
  refine q11LogI082_exact q11EdgeS000G016082F01LogArgument q11EdgeS000G016082F01LogK q11EdgeS000G016082F01LogPositive q11EdgeS000G016082F01LogValue q11EdgeS000G016082F01LogK_exact q11EdgeS000G016082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G016082F01LogArgument = N3.frac (381562253426564139267030375788487181525824521) (25008009379714108465839870883494888025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25008009379714108465839870883494888025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25008009379714108465839870883494888024999999 rfl
  have hInt7 : (0 : Int) * 25008009379714108465839870883494888025000000 < (381562253426564139267030375788487181525824521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 381562253426564139267030375788487181525824520 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G016082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G016082F01LogPositive.lo = N3.frac (1498127401965) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G016082F01LogPositive.hi = N3.frac (749063700983) (274877906944) := rfl
  have hBridge11 : q11EdgeS000G016082F01LogValue.lo = N3.frac (1498127401965) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G016082F01LogValue.hi = N3.frac (749063700983) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1498127401965 : Int) * 549755813888 = (1498127401965 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G016082F01LogPositive.lo = q11EdgeS000G016082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (749063700983 : Int) * 274877906944 = (749063700983 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS000G016082F01LogPositive.hi = q11EdgeS000G016082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G016082F01AtanMagnitude : Rat := ((19533081019497787646461 : Rat) / 144911394650000000000)
def q11EdgeS000G016082F01AtanReduced : Rat := ((144911394650000000000 : Rat) / 19533081019497787646461)
def q11EdgeS000G016082F01AtanRatio : Rat := ((144911394650000000000 : Rat) / 19533081019497787646461)
def q11EdgeS000G016082F01AtanDown : Rat := ((2039255395 : Rat) / 274877906944)
def q11EdgeS000G016082F01AtanUp : Rat := ((8157021581 : Rat) / 1099511627776)
def q11EdgeS000G016082F01AtanIndex : Nat := 0
theorem q11EdgeS000G016082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G016082F01AtanArgument = q11EdgeS000G016082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS000G016082F01AtanArgument = N3.frac (19533081019497787646461) (144911394650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (144911394650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 144911394649999999999 rfl
  have hInt5 : (0 : Int) * 144911394650000000000 ≤ (19533081019497787646461 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19533081019497787646461 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G016082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G016082F01AtanMagnitude = N3.frac (19533081019497787646461) (144911394650000000000) := rfl
  have hInt8 : (144911394650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (144911394650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19533081019497787646461 : Int) * 144911394650000000000 = (19533081019497787646461 : Int) * 144911394650000000000 := rfl
  have hBridge11 : q11EdgeS000G016082F01AtanArgument = q11EdgeS000G016082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G016082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS000G016082F01AtanMagnitude = q11EdgeS000G016082F01AtanReduced := by
  have hBridge1 : q11EdgeS000G016082F01AtanMagnitude = N3.frac (19533081019497787646461) (144911394650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (144911394650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 144911394649999999999 rfl
  have hInt5 : (1 : Int) * 144911394650000000000 < (19533081019497787646461 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19388169624847787646460 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G016082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (144911394650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (19533081019497787646461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19533081019497787646461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 144911394650000000000 * (19533081019497787646461 : Int) = (144911394650000000000 : Int) * 1 * (19533081019497787646461 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G016082F01AtanMagnitude) = N3.frac (144911394650000000000) (19533081019497787646461) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G016082F01AtanReduced = N3.frac (144911394650000000000) (19533081019497787646461) := rfl
  have hInt14 : (19533081019497787646461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (19533081019497787646461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (144911394650000000000 : Int) * 19533081019497787646461 = (144911394650000000000 : Int) * 19533081019497787646461 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G016082F01AtanMagnitude) = q11EdgeS000G016082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G016082F01AtanIndex_exact : atIdx q11EdgeS000G016082F01AtanReduced = q11EdgeS000G016082F01AtanIndex := by
  have hBridge1 : q11EdgeS000G016082F01AtanReduced = N3.frac (144911394650000000000) (19533081019497787646461) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (19533081019497787646461 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19533081019497787646460 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (144911394650000000000 : Int) * 8 < (1 : Int) * 19533081019497787646461 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18373789862297787646460 rfl
  have hBridge13 : q11EdgeS000G016082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G016082F01AtanIndex]
theorem q11EdgeS000G016082F01AtanRatio_exact : (q11EdgeS000G016082F01AtanReduced - (q11EdgeS000G016082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS000G016082F01AtanReduced * ((q11EdgeS000G016082F01AtanIndex : Rat) / 4)) = q11EdgeS000G016082F01AtanRatio := by
  have hBridge1 : q11EdgeS000G016082F01AtanReduced = N3.frac (144911394650000000000) (19533081019497787646461) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G016082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G016082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G016082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G016082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (19533081019497787646461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19533081019497787646461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((144911394650000000000 : Int) * 1 - (0 : Int) * 19533081019497787646461) * (19533081019497787646461 : Int) = (144911394650000000000 : Int) * 19533081019497787646461 * 1 := rfl
  have hBridge16 : (q11EdgeS000G016082F01AtanReduced - ((q11EdgeS000G016082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (144911394650000000000) (19533081019497787646461) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (19533081019497787646461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (144911394650000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 19533081019497787646461 * 1 := rfl
  have hBridge22 : (q11EdgeS000G016082F01AtanReduced * ((q11EdgeS000G016082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G016082F01AtanReduced * ((q11EdgeS000G016082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (19533081019497787646461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19533081019497787646461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (144911394650000000000 : Int) * 1 * (19533081019497787646461 : Int) = (144911394650000000000 : Int) * 19533081019497787646461 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G016082F01AtanReduced - ((q11EdgeS000G016082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G016082F01AtanReduced * ((q11EdgeS000G016082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (144911394650000000000) (19533081019497787646461) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G016082F01AtanRatio = N3.frac (144911394650000000000) (19533081019497787646461) := rfl
  have hInt35 : (19533081019497787646461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (19533081019497787646461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (144911394650000000000 : Int) * 19533081019497787646461 = (144911394650000000000 : Int) * 19533081019497787646461 := rfl
  have hBridge38 : ((q11EdgeS000G016082F01AtanReduced - ((q11EdgeS000G016082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G016082F01AtanReduced * ((q11EdgeS000G016082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G016082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G016082F01AtanDown_exact : rdn q11EdgeS000G016082F01AtanRatio = q11EdgeS000G016082F01AtanDown := by
  have hBridge1 : q11EdgeS000G016082F01AtanRatio = N3.frac (144911394650000000000) (19533081019497787646461) := rfl
  have hInt2 : 0 < (19533081019497787646461 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (8157021580 : Int) * 19533081019497787646461 ≤ (144911394650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14979983203960212371620 rfl
  have hInt4 : (144911394650000000000 : Int) * 1099511627776 < ((8157021580 : Int)+1) * 19533081019497787646461 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4553097815537575274840 rfl
  have hBridge5 : (rdn q11EdgeS000G016082F01AtanRatio) = N3.frac (8157021580) 1099511627776 := root129_rdn_cert (8157021580 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G016082F01AtanDown = N3.frac (2039255395) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8157021580 : Int) * 274877906944 = (2039255395 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G016082F01AtanRatio) = q11EdgeS000G016082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G016082F01AtanUp_exact : rup q11EdgeS000G016082F01AtanRatio = q11EdgeS000G016082F01AtanUp := by
  have hBridge1 : q11EdgeS000G016082F01AtanRatio = N3.frac (144911394650000000000) (19533081019497787646461) := rfl
  have hInt2 : 0 < (19533081019497787646461 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((8157021581 : Int)-1) * 19533081019497787646461 < (144911394650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14979983203960212371619 rfl
  have hInt4 : (144911394650000000000 : Int) * 1099511627776 ≤ (8157021581 : Int) * 19533081019497787646461 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4553097815537575274841 rfl
  have hBridge5 : (rup q11EdgeS000G016082F01AtanRatio) = N3.frac (8157021581) 1099511627776 := root129_rup_cert (8157021581 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G016082F01AtanUp = N3.frac (8157021581) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8157021581 : Int) * 1099511627776 = (8157021581 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G016082F01AtanRatio) = q11EdgeS000G016082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G016082F01AtanH0 : Rat := ((1706568085076025351799753708549635687958232194268519406157275004815005937997727264822903133053352431361785540790817193 : Rat) / (693 * 2 ^ 380))
def q11EdgeS000G016082F01AtanH1 : Rat := ((7528636352913654499448769812048750628332804948481117037302026467717409432440377234582879446431 : Rat) / (693 * 2 ^ 304))
def q11EdgeS000G016082F01AtanH2 : Rat := ((298920137256733705472843939439816764089762674609483389225589414334227133 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS000G016082F01AtanH3 : Rat := ((565165893069077755934846027351910961521446733679 : Rat) / (693 * 2 ^ 152))
def q11EdgeS000G016082F01AtanH4 : Rat := ((831099073921963228156271 : Rat) / (99 * 2 ^ 76))
def q11EdgeS000G016082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G016082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G016082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G016082F01AtanP1 : Rat := ((4158562566036606025 : Rat) / (1 * 2 ^ 76))
def q11EdgeS000G016082F01AtanP2 : Rat := ((17293642615640961246511460301066300625 : Rat) / (1 * 2 ^ 152))
def q11EdgeS000G016082F01AtanP3 : Rat := ((71916694811819879049928475316423237341794744277336265625 : Rat) / (1 * 2 ^ 228))
def q11EdgeS000G016082F01AtanP4 : Rat := ((299070074917513147679879051216331337837765842743987988376242372022875390625 : Rat) / (1 * 2 ^ 304))
def q11EdgeS000G016082F01AtanP5 : Rat := ((1243701618173733480393557133017630613930633720069763872398717144939575732812081020871103515625 : Rat) / (1 * 2 ^ 380))
def q11EdgeS000G016082F01AtanP6 : Rat := ((5172010992656440308552949783076024851357703220633753074439222523425240224169924778718348149341154230820556640625 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS000G016082F01AtanH6_exact : hsum (-q11EdgeS000G016082F01AtanDown ^ 2) 6 0 = q11EdgeS000G016082F01AtanH6 := by
  have hBridge1 : q11EdgeS000G016082F01AtanDown = N3.frac (2039255395) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2039255395 : Int) * (2039255395 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (4158562566036606025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G016082F01AtanDown * q11EdgeS000G016082F01AtanDown) = N3.frac (4158562566036606025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082F01AtanDown ^ 2) = (q11EdgeS000G016082F01AtanDown * q11EdgeS000G016082F01AtanDown) := pow_two q11EdgeS000G016082F01AtanDown
  have hBridge8 : (q11EdgeS000G016082F01AtanDown ^ 2) = N3.frac (4158562566036606025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G016082F01AtanDown ^ 2)) = N3.frac (-4158562566036606025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4158562566036606025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G016082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G016082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G016082F01AtanH5_exact : hsum (-q11EdgeS000G016082F01AtanDown ^ 2) 5 1 = q11EdgeS000G016082F01AtanH5 := by
  have hBridge1 : q11EdgeS000G016082F01AtanDown = N3.frac (2039255395) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2039255395 : Int) * (2039255395 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (4158562566036606025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G016082F01AtanDown * q11EdgeS000G016082F01AtanDown) = N3.frac (4158562566036606025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082F01AtanDown ^ 2) = (q11EdgeS000G016082F01AtanDown * q11EdgeS000G016082F01AtanDown) := pow_two q11EdgeS000G016082F01AtanDown
  have hBridge8 : (q11EdgeS000G016082F01AtanDown ^ 2) = N3.frac (4158562566036606025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G016082F01AtanDown ^ 2)) = N3.frac (-4158562566036606025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4158562566036606025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G016082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G016082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4158562566036606025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G016082F01AtanDown ^ 2)) * q11EdgeS000G016082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G016082F01AtanDown ^ 2)) * q11EdgeS000G016082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G016082F01AtanDown ^ 2)) * q11EdgeS000G016082F01AtanH6)) = q11EdgeS000G016082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G016082F01AtanDown ^ 2) 5 0 q11EdgeS000G016082F01AtanH6 q11EdgeS000G016082F01AtanH5 q11EdgeS000G016082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_35090460426e461b : q11EdgeS000G016082F01AtanH4 = N3.frac (831099073921963228156271) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G016082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082F01AtanH4_exact : hsum (-q11EdgeS000G016082F01AtanDown ^ 2) 4 2 = q11EdgeS000G016082F01AtanH4 := by
  have hBridge1 : q11EdgeS000G016082F01AtanDown = N3.frac (2039255395) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2039255395 : Int) * (2039255395 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (4158562566036606025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G016082F01AtanDown * q11EdgeS000G016082F01AtanDown) = N3.frac (4158562566036606025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082F01AtanDown ^ 2) = (q11EdgeS000G016082F01AtanDown * q11EdgeS000G016082F01AtanDown) := pow_two q11EdgeS000G016082F01AtanDown
  have hBridge8 : (q11EdgeS000G016082F01AtanDown ^ 2) = N3.frac (4158562566036606025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G016082F01AtanDown ^ 2)) = N3.frac (-4158562566036606025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4158562566036606025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G016082F01AtanH4 = N3.frac (831099073921963228156271) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_35090460426e461b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G016082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4158562566036606025 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-4158562566036606025 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G016082F01AtanDown ^ 2)) * q11EdgeS000G016082F01AtanH5) = N3.frac (-4158562566036606025) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-4158562566036606025 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (831099073921963228156271 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G016082F01AtanDown ^ 2)) * q11EdgeS000G016082F01AtanH5)) = N3.frac (831099073921963228156271) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (831099073921963228156271 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (831099073921963228156271 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G016082F01AtanDown ^ 2)) * q11EdgeS000G016082F01AtanH5)) = q11EdgeS000G016082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G016082F01AtanDown ^ 2) 4 1 q11EdgeS000G016082F01AtanH5 q11EdgeS000G016082F01AtanH4 q11EdgeS000G016082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_1af6387ff508ba5e : q11EdgeS000G016082F01AtanH3 = N3.frac (565165893069077755934846027351910961521446733679) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G016082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082F01AtanH3_exact : hsum (-q11EdgeS000G016082F01AtanDown ^ 2) 3 3 = q11EdgeS000G016082F01AtanH3 := by
  have hBridge1 : q11EdgeS000G016082F01AtanDown = N3.frac (2039255395) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2039255395 : Int) * (2039255395 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (4158562566036606025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G016082F01AtanDown * q11EdgeS000G016082F01AtanDown) = N3.frac (4158562566036606025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082F01AtanDown ^ 2) = (q11EdgeS000G016082F01AtanDown * q11EdgeS000G016082F01AtanDown) := pow_two q11EdgeS000G016082F01AtanDown
  have hBridge8 : (q11EdgeS000G016082F01AtanDown ^ 2) = N3.frac (4158562566036606025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G016082F01AtanDown ^ 2)) = N3.frac (-4158562566036606025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4158562566036606025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G016082F01AtanH3 = N3.frac (565165893069077755934846027351910961521446733679) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_1af6387ff508ba5e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G016082F01AtanH4 = N3.frac (831099073921963228156271) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_35090460426e461b
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4158562566036606025 : Int) * (831099073921963228156271 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-3456177497479566319316650012730355160132775 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G016082F01AtanDown ^ 2)) * q11EdgeS000G016082F01AtanH4) = N3.frac (-3456177497479566319316650012730355160132775) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-3456177497479566319316650012730355160132775 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (565165893069077755934846027351910961521446733679 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G016082F01AtanDown ^ 2)) * q11EdgeS000G016082F01AtanH4)) = N3.frac (565165893069077755934846027351910961521446733679) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (565165893069077755934846027351910961521446733679 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (565165893069077755934846027351910961521446733679 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G016082F01AtanDown ^ 2)) * q11EdgeS000G016082F01AtanH4)) = q11EdgeS000G016082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G016082F01AtanDown ^ 2) 3 2 q11EdgeS000G016082F01AtanH4 q11EdgeS000G016082F01AtanH3 q11EdgeS000G016082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_47e5b9d8dccbd735 : q11EdgeS000G016082F01AtanH2 = N3.frac (298920137256733705472843939439816764089762674609483389225589414334227133) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G016082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082F01AtanH2_exact : hsum (-q11EdgeS000G016082F01AtanDown ^ 2) 2 4 = q11EdgeS000G016082F01AtanH2 := by
  have hBridge1 : q11EdgeS000G016082F01AtanDown = N3.frac (2039255395) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2039255395 : Int) * (2039255395 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (4158562566036606025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G016082F01AtanDown * q11EdgeS000G016082F01AtanDown) = N3.frac (4158562566036606025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082F01AtanDown ^ 2) = (q11EdgeS000G016082F01AtanDown * q11EdgeS000G016082F01AtanDown) := pow_two q11EdgeS000G016082F01AtanDown
  have hBridge8 : (q11EdgeS000G016082F01AtanDown ^ 2) = N3.frac (4158562566036606025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G016082F01AtanDown ^ 2)) = N3.frac (-4158562566036606025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4158562566036606025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G016082F01AtanH2 = N3.frac (298920137256733705472843939439816764089762674609483389225589414334227133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_47e5b9d8dccbd735
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G016082F01AtanH3 = N3.frac (565165893069077755934846027351910961521446733679) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_1af6387ff508ba5e
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-4158562566036606025 : Int) * (565165893069077755934846027351910961521446733679 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-2350277726517714084784769011380163905196549529295688977483221815975 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G016082F01AtanDown ^ 2)) * q11EdgeS000G016082F01AtanH3) = N3.frac (-2350277726517714084784769011380163905196549529295688977483221815975) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-2350277726517714084784769011380163905196549529295688977483221815975 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298920137256733705472843939439816764089762674609483389225589414334227133 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G016082F01AtanDown ^ 2)) * q11EdgeS000G016082F01AtanH3)) = N3.frac (298920137256733705472843939439816764089762674609483389225589414334227133) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298920137256733705472843939439816764089762674609483389225589414334227133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298920137256733705472843939439816764089762674609483389225589414334227133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G016082F01AtanDown ^ 2)) * q11EdgeS000G016082F01AtanH3)) = q11EdgeS000G016082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G016082F01AtanDown ^ 2) 2 3 q11EdgeS000G016082F01AtanH3 q11EdgeS000G016082F01AtanH2 q11EdgeS000G016082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_dfec1127c0ce296c : q11EdgeS000G016082F01AtanH1 = N3.frac (7528636352913654499448769812048750628332804948481117037302026467717409432440377234582879446431) (((693 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G016082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082F01AtanH1_exact : hsum (-q11EdgeS000G016082F01AtanDown ^ 2) 1 5 = q11EdgeS000G016082F01AtanH1 := by
  have hBridge1 : q11EdgeS000G016082F01AtanDown = N3.frac (2039255395) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2039255395 : Int) * (2039255395 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (4158562566036606025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G016082F01AtanDown * q11EdgeS000G016082F01AtanDown) = N3.frac (4158562566036606025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082F01AtanDown ^ 2) = (q11EdgeS000G016082F01AtanDown * q11EdgeS000G016082F01AtanDown) := pow_two q11EdgeS000G016082F01AtanDown
  have hBridge8 : (q11EdgeS000G016082F01AtanDown ^ 2) = N3.frac (4158562566036606025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G016082F01AtanDown ^ 2)) = N3.frac (-4158562566036606025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4158562566036606025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G016082F01AtanH1 = N3.frac (7528636352913654499448769812048750628332804948481117037302026467717409432440377234582879446431) (((693 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_dfec1127c0ce296c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G016082F01AtanH2 = N3.frac (298920137256733705472843939439816764089762674609483389225589414334227133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_47e5b9d8dccbd735
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-4158562566036606025 : Int) * (298920137256733705472843939439816764089762674609483389225589414334227133 : Int) * (((693 * 2 ^ 304 : Nat) : Int) : Int) = (-248615618606075399405452312311054913422234508183345049148633096383851484915231470957255265 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G016082F01AtanDown ^ 2)) * q11EdgeS000G016082F01AtanH2) = N3.frac (-248615618606075399405452312311054913422234508183345049148633096383851484915231470957255265) (((693 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 304 : Nat) : Int) + (-248615618606075399405452312311054913422234508183345049148633096383851484915231470957255265 : Int) * 3) * (((693 * 2 ^ 304 : Nat) : Int) : Int) = (7528636352913654499448769812048750628332804948481117037302026467717409432440377234582879446431 : Int) * 3 * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G016082F01AtanDown ^ 2)) * q11EdgeS000G016082F01AtanH2)) = N3.frac (7528636352913654499448769812048750628332804948481117037302026467717409432440377234582879446431) (((693 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (7528636352913654499448769812048750628332804948481117037302026467717409432440377234582879446431 : Int) * ((693 * 2 ^ 304 : Nat) : Int) = (7528636352913654499448769812048750628332804948481117037302026467717409432440377234582879446431 : Int) * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G016082F01AtanDown ^ 2)) * q11EdgeS000G016082F01AtanH2)) = q11EdgeS000G016082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G016082F01AtanDown ^ 2) 1 4 q11EdgeS000G016082F01AtanH2 q11EdgeS000G016082F01AtanH1 q11EdgeS000G016082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b09bf85cc3ff77b8 : q11EdgeS000G016082F01AtanH0 = N3.frac (1706568085076025351799753708549635687958232194268519406157275004815005937997727264822903133053352431361785540790817193) (((693 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G016082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082F01AtanH0_exact : hsum (-q11EdgeS000G016082F01AtanDown ^ 2) 0 6 = q11EdgeS000G016082F01AtanH0 := by
  have hBridge1 : q11EdgeS000G016082F01AtanDown = N3.frac (2039255395) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2039255395 : Int) * (2039255395 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (4158562566036606025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G016082F01AtanDown * q11EdgeS000G016082F01AtanDown) = N3.frac (4158562566036606025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082F01AtanDown ^ 2) = (q11EdgeS000G016082F01AtanDown * q11EdgeS000G016082F01AtanDown) := pow_two q11EdgeS000G016082F01AtanDown
  have hBridge8 : (q11EdgeS000G016082F01AtanDown ^ 2) = N3.frac (4158562566036606025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G016082F01AtanDown ^ 2)) = N3.frac (-4158562566036606025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4158562566036606025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G016082F01AtanH0 = N3.frac (1706568085076025351799753708549635687958232194268519406157275004815005937997727264822903133053352431361785540790817193) (((693 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_b09bf85cc3ff77b8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G016082F01AtanH1 = N3.frac (7528636352913654499448769812048750628332804948481117037302026467717409432440377234582879446431) (((693 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_dfec1127c0ce296c
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-4158562566036606025 : Int) * (7528636352913654499448769812048750628332804948481117037302026467717409432440377234582879446431 : Int) * (((693 * 2 ^ 380 : Nat) : Int) : Int) = (-31308305310529082082215787834584974284012883515252648235453256386886230245669783977274111350477330651534039346775 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G016082F01AtanDown ^ 2)) * q11EdgeS000G016082F01AtanH1) = N3.frac (-31308305310529082082215787834584974284012883515252648235453256386886230245669783977274111350477330651534039346775) (((693 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 380 : Nat) : Int) + (-31308305310529082082215787834584974284012883515252648235453256386886230245669783977274111350477330651534039346775 : Int) * 1) * (((693 * 2 ^ 380 : Nat) : Int) : Int) = (1706568085076025351799753708549635687958232194268519406157275004815005937997727264822903133053352431361785540790817193 : Int) * 1 * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G016082F01AtanDown ^ 2)) * q11EdgeS000G016082F01AtanH1)) = N3.frac (1706568085076025351799753708549635687958232194268519406157275004815005937997727264822903133053352431361785540790817193) (((693 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1706568085076025351799753708549635687958232194268519406157275004815005937997727264822903133053352431361785540790817193 : Int) * ((693 * 2 ^ 380 : Nat) : Int) = (1706568085076025351799753708549635687958232194268519406157275004815005937997727264822903133053352431361785540790817193 : Int) * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G016082F01AtanDown ^ 2)) * q11EdgeS000G016082F01AtanH1)) = q11EdgeS000G016082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G016082F01AtanDown ^ 2) 0 5 q11EdgeS000G016082F01AtanH1 q11EdgeS000G016082F01AtanH0 q11EdgeS000G016082F01AtanH1_exact hBridge33
theorem q11EdgeS000G016082F01AtanP0_exact : (q11EdgeS000G016082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G016082F01AtanP0 := by
  have hBridge1 : q11EdgeS000G016082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G016082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_7b6452876ce31bbf : q11EdgeS000G016082F01AtanP1 = N3.frac (4158562566036606025) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G016082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082F01AtanP1_exact : (q11EdgeS000G016082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G016082F01AtanP1 := by
  have hBridge1 : q11EdgeS000G016082F01AtanP1 = N3.frac (4158562566036606025) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_7b6452876ce31bbf
  have hBridge2 : q11EdgeS000G016082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G016082F01AtanDown = N3.frac (2039255395) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2039255395 : Int) * (2039255395 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (4158562566036606025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G016082F01AtanDown * q11EdgeS000G016082F01AtanDown) = N3.frac (4158562566036606025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082F01AtanDown ^ 2) = (q11EdgeS000G016082F01AtanDown * q11EdgeS000G016082F01AtanDown) := pow_two q11EdgeS000G016082F01AtanDown
  have hBridge10 : (q11EdgeS000G016082F01AtanDown ^ 2) = N3.frac (4158562566036606025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4158562566036606025 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (4158562566036606025 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G016082F01AtanP0 * (q11EdgeS000G016082F01AtanDown ^ 2)) = N3.frac (4158562566036606025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4158562566036606025 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (4158562566036606025 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G016082F01AtanP0 * (q11EdgeS000G016082F01AtanDown ^ 2)) = q11EdgeS000G016082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082F01AtanDown ^ 2) 0 q11EdgeS000G016082F01AtanP0 q11EdgeS000G016082F01AtanP1 q11EdgeS000G016082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_005ea3ca6814e371 : q11EdgeS000G016082F01AtanP2 = N3.frac (17293642615640961246511460301066300625) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G016082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082F01AtanP2_exact : (q11EdgeS000G016082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G016082F01AtanP2 := by
  have hBridge1 : q11EdgeS000G016082F01AtanP2 = N3.frac (17293642615640961246511460301066300625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_005ea3ca6814e371
  have hBridge2 : q11EdgeS000G016082F01AtanP1 = N3.frac (4158562566036606025) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_7b6452876ce31bbf
  have hBridge3 : q11EdgeS000G016082F01AtanDown = N3.frac (2039255395) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2039255395 : Int) * (2039255395 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (4158562566036606025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G016082F01AtanDown * q11EdgeS000G016082F01AtanDown) = N3.frac (4158562566036606025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082F01AtanDown ^ 2) = (q11EdgeS000G016082F01AtanDown * q11EdgeS000G016082F01AtanDown) := pow_two q11EdgeS000G016082F01AtanDown
  have hBridge10 : (q11EdgeS000G016082F01AtanDown ^ 2) = N3.frac (4158562566036606025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4158562566036606025 : Int) * (4158562566036606025 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (17293642615640961246511460301066300625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G016082F01AtanP1 * (q11EdgeS000G016082F01AtanDown ^ 2)) = N3.frac (17293642615640961246511460301066300625) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17293642615640961246511460301066300625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (17293642615640961246511460301066300625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G016082F01AtanP1 * (q11EdgeS000G016082F01AtanDown ^ 2)) = q11EdgeS000G016082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082F01AtanDown ^ 2) 1 q11EdgeS000G016082F01AtanP1 q11EdgeS000G016082F01AtanP2 q11EdgeS000G016082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_c05752c3fdfeaf17 : q11EdgeS000G016082F01AtanP3 = N3.frac (71916694811819879049928475316423237341794744277336265625) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G016082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082F01AtanP3_exact : (q11EdgeS000G016082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G016082F01AtanP3 := by
  have hBridge1 : q11EdgeS000G016082F01AtanP3 = N3.frac (71916694811819879049928475316423237341794744277336265625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_c05752c3fdfeaf17
  have hBridge2 : q11EdgeS000G016082F01AtanP2 = N3.frac (17293642615640961246511460301066300625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_005ea3ca6814e371
  have hBridge3 : q11EdgeS000G016082F01AtanDown = N3.frac (2039255395) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2039255395 : Int) * (2039255395 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (4158562566036606025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G016082F01AtanDown * q11EdgeS000G016082F01AtanDown) = N3.frac (4158562566036606025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082F01AtanDown ^ 2) = (q11EdgeS000G016082F01AtanDown * q11EdgeS000G016082F01AtanDown) := pow_two q11EdgeS000G016082F01AtanDown
  have hBridge10 : (q11EdgeS000G016082F01AtanDown ^ 2) = N3.frac (4158562566036606025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17293642615640961246511460301066300625 : Int) * (4158562566036606025 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (71916694811819879049928475316423237341794744277336265625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G016082F01AtanP2 * (q11EdgeS000G016082F01AtanDown ^ 2)) = N3.frac (71916694811819879049928475316423237341794744277336265625) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (71916694811819879049928475316423237341794744277336265625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (71916694811819879049928475316423237341794744277336265625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G016082F01AtanP2 * (q11EdgeS000G016082F01AtanDown ^ 2)) = q11EdgeS000G016082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082F01AtanDown ^ 2) 2 q11EdgeS000G016082F01AtanP2 q11EdgeS000G016082F01AtanP3 q11EdgeS000G016082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b94ddedb134bf7c0 : q11EdgeS000G016082F01AtanP4 = N3.frac (299070074917513147679879051216331337837765842743987988376242372022875390625) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G016082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082F01AtanP4_exact : (q11EdgeS000G016082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G016082F01AtanP4 := by
  have hBridge1 : q11EdgeS000G016082F01AtanP4 = N3.frac (299070074917513147679879051216331337837765842743987988376242372022875390625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_b94ddedb134bf7c0
  have hBridge2 : q11EdgeS000G016082F01AtanP3 = N3.frac (71916694811819879049928475316423237341794744277336265625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_c05752c3fdfeaf17
  have hBridge3 : q11EdgeS000G016082F01AtanDown = N3.frac (2039255395) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2039255395 : Int) * (2039255395 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (4158562566036606025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G016082F01AtanDown * q11EdgeS000G016082F01AtanDown) = N3.frac (4158562566036606025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082F01AtanDown ^ 2) = (q11EdgeS000G016082F01AtanDown * q11EdgeS000G016082F01AtanDown) := pow_two q11EdgeS000G016082F01AtanDown
  have hBridge10 : (q11EdgeS000G016082F01AtanDown ^ 2) = N3.frac (4158562566036606025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (71916694811819879049928475316423237341794744277336265625 : Int) * (4158562566036606025 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (299070074917513147679879051216331337837765842743987988376242372022875390625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G016082F01AtanP3 * (q11EdgeS000G016082F01AtanDown ^ 2)) = N3.frac (299070074917513147679879051216331337837765842743987988376242372022875390625) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (299070074917513147679879051216331337837765842743987988376242372022875390625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (299070074917513147679879051216331337837765842743987988376242372022875390625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G016082F01AtanP3 * (q11EdgeS000G016082F01AtanDown ^ 2)) = q11EdgeS000G016082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082F01AtanDown ^ 2) 3 q11EdgeS000G016082F01AtanP3 q11EdgeS000G016082F01AtanP4 q11EdgeS000G016082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_8fd3489b0260db59 : q11EdgeS000G016082F01AtanP5 = N3.frac (1243701618173733480393557133017630613930633720069763872398717144939575732812081020871103515625) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G016082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082F01AtanP5_exact : (q11EdgeS000G016082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G016082F01AtanP5 := by
  have hBridge1 : q11EdgeS000G016082F01AtanP5 = N3.frac (1243701618173733480393557133017630613930633720069763872398717144939575732812081020871103515625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_8fd3489b0260db59
  have hBridge2 : q11EdgeS000G016082F01AtanP4 = N3.frac (299070074917513147679879051216331337837765842743987988376242372022875390625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_b94ddedb134bf7c0
  have hBridge3 : q11EdgeS000G016082F01AtanDown = N3.frac (2039255395) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2039255395 : Int) * (2039255395 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (4158562566036606025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G016082F01AtanDown * q11EdgeS000G016082F01AtanDown) = N3.frac (4158562566036606025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082F01AtanDown ^ 2) = (q11EdgeS000G016082F01AtanDown * q11EdgeS000G016082F01AtanDown) := pow_two q11EdgeS000G016082F01AtanDown
  have hBridge10 : (q11EdgeS000G016082F01AtanDown ^ 2) = N3.frac (4158562566036606025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (299070074917513147679879051216331337837765842743987988376242372022875390625 : Int) * (4158562566036606025 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (1243701618173733480393557133017630613930633720069763872398717144939575732812081020871103515625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G016082F01AtanP4 * (q11EdgeS000G016082F01AtanDown ^ 2)) = N3.frac (1243701618173733480393557133017630613930633720069763872398717144939575732812081020871103515625) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1243701618173733480393557133017630613930633720069763872398717144939575732812081020871103515625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (1243701618173733480393557133017630613930633720069763872398717144939575732812081020871103515625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G016082F01AtanP4 * (q11EdgeS000G016082F01AtanDown ^ 2)) = q11EdgeS000G016082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082F01AtanDown ^ 2) 4 q11EdgeS000G016082F01AtanP4 q11EdgeS000G016082F01AtanP5 q11EdgeS000G016082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_6df159792e44372a : q11EdgeS000G016082F01AtanP6 = N3.frac (5172010992656440308552949783076024851357703220633753074439222523425240224169924778718348149341154230820556640625) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS000G016082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082F01AtanP6_exact : (q11EdgeS000G016082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G016082F01AtanP6 := by
  have hBridge1 : q11EdgeS000G016082F01AtanP6 = N3.frac (5172010992656440308552949783076024851357703220633753074439222523425240224169924778718348149341154230820556640625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_6df159792e44372a
  have hBridge2 : q11EdgeS000G016082F01AtanP5 = N3.frac (1243701618173733480393557133017630613930633720069763872398717144939575732812081020871103515625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_8fd3489b0260db59
  have hBridge3 : q11EdgeS000G016082F01AtanDown = N3.frac (2039255395) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2039255395 : Int) * (2039255395 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (4158562566036606025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G016082F01AtanDown * q11EdgeS000G016082F01AtanDown) = N3.frac (4158562566036606025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082F01AtanDown ^ 2) = (q11EdgeS000G016082F01AtanDown * q11EdgeS000G016082F01AtanDown) := pow_two q11EdgeS000G016082F01AtanDown
  have hBridge10 : (q11EdgeS000G016082F01AtanDown ^ 2) = N3.frac (4158562566036606025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1243701618173733480393557133017630613930633720069763872398717144939575732812081020871103515625 : Int) * (4158562566036606025 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (5172010992656440308552949783076024851357703220633753074439222523425240224169924778718348149341154230820556640625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G016082F01AtanP5 * (q11EdgeS000G016082F01AtanDown ^ 2)) = N3.frac (5172010992656440308552949783076024851357703220633753074439222523425240224169924778718348149341154230820556640625) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5172010992656440308552949783076024851357703220633753074439222523425240224169924778718348149341154230820556640625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (5172010992656440308552949783076024851357703220633753074439222523425240224169924778718348149341154230820556640625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G016082F01AtanP5 * (q11EdgeS000G016082F01AtanDown ^ 2)) = q11EdgeS000G016082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082F01AtanDown ^ 2) 5 q11EdgeS000G016082F01AtanP5 q11EdgeS000G016082F01AtanP6 q11EdgeS000G016082F01AtanP5_exact hBridge19
def q11EdgeS000G016082F01AtanSeries : QI := ⟨((3418363654576032953905962750964787279316172759359097532255064659935439890340661205388452509827309735884232961711921466869837637885364613473428906709105 : Rat) / (9009 * 2 ^ 494)), ((3418363654995110718205426604108367332379703336825508192221098393233683726759388682312880317740634585885578406708047370086141408262433293070532917325711 : Rat) / (9009 * 2 ^ 494))⟩
def q11EdgeS000G016082F01AtanShifted : QI := ⟨((3418363654576032953905962750964787279316172759359097532255064659935439890340661205388452509827309735884232961711921466869837637885364613473428906709105 : Rat) / (9009 * 2 ^ 494)), ((3418363654995110718205426604108367332379703336825508192221098393233683726759388682312880317740634585885578406708047370086141408262433293070532917325711 : Rat) / (9009 * 2 ^ 494))⟩
def q11EdgeS000G016082F01AtanPositive : QI := ⟨((68700269882382909616799339582127126164118296823363036798646173411873398050452474399729352526462635531241709938595281775496818692670268505897661205006218529175176977313 : Rat) / (859165191650390625 * 2 ^ 494)), ((68700269882422875987057992100122171995814702959594830986146389180531167997166329395395876886889152892234146064154749464541152883740256427154717274381155633653785322591 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS000G016082F01AtanValue : QI := ⟨((1718951954241 : Rat) / 1099511627776), ((1718951954243 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_072e6b1613a75ff0 : q11EdgeS000G016082F01AtanSeries.lo = N3.frac (3418363654576032953905962750964787279316172759359097532255064659935439890340661205388452509827309735884232961711921466869837637885364613473428906709105) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G016082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8ea075e6829c6083 : q11EdgeS000G016082F01AtanSeries.hi = N3.frac (3418363654995110718205426604108367332379703336825508192221098393233683726759388682312880317740634585885578406708047370086141408262433293070532917325711) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G016082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082F01AtanSeries_exact : atser q11EdgeS000G016082F01AtanRatio = q11EdgeS000G016082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G016082F01AtanRatio q11EdgeS000G016082F01AtanDown q11EdgeS000G016082F01AtanUp q11EdgeS000G016082F01AtanH0 q11EdgeS000G016082F01AtanP6 q11EdgeS000G016082F01AtanSeries
    q11EdgeS000G016082F01AtanDown_exact q11EdgeS000G016082F01AtanUp_exact q11EdgeS000G016082F01AtanH0_exact q11EdgeS000G016082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G016082F01AtanDown = N3.frac (2039255395) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G016082F01AtanUp = N3.frac (8157021581) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G016082F01AtanH0 = N3.frac (1706568085076025351799753708549635687958232194268519406157275004815005937997727264822903133053352431361785540790817193) (((693 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_b09bf85cc3ff77b8
  have hBridge7 : q11EdgeS000G016082F01AtanP6 = N3.frac (5172010992656440308552949783076024851357703220633753074439222523425240224169924778718348149341154230820556640625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_6df159792e44372a
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (2039255395 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2039255395 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G016082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (2039255395 : Int) * (1706568085076025351799753708549635687958232194268519406157275004815005937997727264822903133053352431361785540790817193 : Int) * (((693 * 2 ^ 418 : Nat) : Int) : Int) = (3480128174426103683814420709831102201953361536824766277668419272067651836018900822528698933641451768490888360890666527284006235 : Int) * 274877906944 * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G016082F01AtanDown * q11EdgeS000G016082F01AtanH0) = N3.frac (3480128174426103683814420709831102201953361536824766277668419272067651836018900822528698933641451768490888360890666527284006235) (((693 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (2039255395 : Int) * (5172010992656440308552949783076024851357703220633753074439222523425240224169924778718348149341154230820556640625 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (10547051319773951280712067488301863373285269367486256276148021130500435006309528501745572649032214460727895406297607421875 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G016082F01AtanDown * q11EdgeS000G016082F01AtanP6) = N3.frac (10547051319773951280712067488301863373285269367486256276148021130500435006309528501745572649032214460727895406297607421875) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (10547051319773951280712067488301863373285269367486256276148021130500435006309528501745572649032214460727895406297607421875 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (10547051319773951280712067488301863373285269367486256276148021130500435006309528501745572649032214460727895406297607421875 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G016082F01AtanDown * q11EdgeS000G016082F01AtanP6) / (13 : Rat)) = N3.frac (10547051319773951280712067488301863373285269367486256276148021130500435006309528501745572649032214460727895406297607421875) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((3480128174426103683814420709831102201953361536824766277668419272067651836018900822528698933641451768490888360890666527284006235 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (10547051319773951280712067488301863373285269367486256276148021130500435006309528501745572649032214460727895406297607421875 : Int) * ((693 * 2 ^ 418 : Nat) : Int)) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (3418363654576032953905962750964787279316172759359097532255064659935439890340661205388452509827309735884232961711921466869837637885364613473428906709105 : Int) * ((693 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G016082F01AtanDown * q11EdgeS000G016082F01AtanH0) - ((q11EdgeS000G016082F01AtanDown * q11EdgeS000G016082F01AtanP6) / (13 : Rat))) = N3.frac (3418363654576032953905962750964787279316172759359097532255064659935439890340661205388452509827309735884232961711921466869837637885364613473428906709105) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((3480128174426103683814420709831102201953361536824766277668419272067651836018900822528698933641451768490888360890666527284006235 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (10547051319773951280712067488301863373285269367486256276148021130500435006309528501745572649032214460727895406297607421875 : Int) * ((693 * 2 ^ 418 : Nat) : Int)) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (3418363654576032953905962765583000408522869234426023071041447295308823233676612404129609796700912654629239465131285158428486880454227646601912793427855 : Int) * ((693 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G016082F01AtanDown * q11EdgeS000G016082F01AtanH0) + ((q11EdgeS000G016082F01AtanDown * q11EdgeS000G016082F01AtanP6) / (13 : Rat))) = N3.frac (3418363654576032953905962765583000408522869234426023071041447295308823233676612404129609796700912654629239465131285158428486880454227646601912793427855) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((8157021581 : Int) * 274877906944 - (2039255395 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS000G016082F01AtanUp - q11EdgeS000G016082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((3418363654576032953905962765583000408522869234426023071041447295308823233676612404129609796700912654629239465131285158428486880454227646601912793427855 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 494 : Nat) : Int)) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (3418363654995110718205426604108367332379703336825508192221098393233683726759388682312880317740634585885578406708047370086141408262433293070532917325711 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G016082F01AtanDown * q11EdgeS000G016082F01AtanH0) + ((q11EdgeS000G016082F01AtanDown * q11EdgeS000G016082F01AtanP6) / (13 : Rat))) + (q11EdgeS000G016082F01AtanUp - q11EdgeS000G016082F01AtanDown)) = N3.frac (3418363654995110718205426604108367332379703336825508192221098393233683726759388682312880317740634585885578406708047370086141408262433293070532917325711) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G016082F01AtanSeries.lo = N3.frac (3418363654576032953905962750964787279316172759359097532255064659935439890340661205388452509827309735884232961711921466869837637885364613473428906709105) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_072e6b1613a75ff0
  have hBridge52 : q11EdgeS000G016082F01AtanSeries.hi = N3.frac (3418363654995110718205426604108367332379703336825508192221098393233683726759388682312880317740634585885578406708047370086141408262433293070532917325711) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8ea075e6829c6083
  have hInt53 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (3418363654576032953905962750964787279316172759359097532255064659935439890340661205388452509827309735884232961711921466869837637885364613473428906709105 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (3418363654576032953905962750964787279316172759359097532255064659935439890340661205388452509827309735884232961711921466869837637885364613473428906709105 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G016082F01AtanDown * q11EdgeS000G016082F01AtanH0) - ((q11EdgeS000G016082F01AtanDown * q11EdgeS000G016082F01AtanP6) / (13 : Rat))) = q11EdgeS000G016082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (3418363654995110718205426604108367332379703336825508192221098393233683726759388682312880317740634585885578406708047370086141408262433293070532917325711 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (3418363654995110718205426604108367332379703336825508192221098393233683726759388682312880317740634585885578406708047370086141408262433293070532917325711 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G016082F01AtanDown * q11EdgeS000G016082F01AtanH0) + ((q11EdgeS000G016082F01AtanDown * q11EdgeS000G016082F01AtanP6) / (13 : Rat))) + (q11EdgeS000G016082F01AtanUp - q11EdgeS000G016082F01AtanDown)) = q11EdgeS000G016082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_417fa4e5bc5dd587 : q11EdgeS000G016082F01AtanShifted.lo = N3.frac (3418363654576032953905962750964787279316172759359097532255064659935439890340661205388452509827309735884232961711921466869837637885364613473428906709105) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G016082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b346f58f11abde5b : q11EdgeS000G016082F01AtanShifted.hi = N3.frac (3418363654995110718205426604108367332379703336825508192221098393233683726759388682312880317740634585885578406708047370086141408262433293070532917325711) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G016082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082F01AtanShifted_exact : atanS q11EdgeS000G016082F01AtanReduced = q11EdgeS000G016082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G016082F01AtanReduced q11EdgeS000G016082F01AtanRatio q11EdgeS000G016082F01AtanIndex q11EdgeS000G016082F01AtanSeries q11EdgeS000G016082F01AtanShifted
    q11EdgeS000G016082F01AtanIndex_exact q11EdgeS000G016082F01AtanRatio_exact q11EdgeS000G016082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G016082F01AtanSeries.lo = N3.frac (3418363654576032953905962750964787279316172759359097532255064659935439890340661205388452509827309735884232961711921466869837637885364613473428906709105) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_072e6b1613a75ff0
  have hBridge5 : q11EdgeS000G016082F01AtanSeries.hi = N3.frac (3418363654995110718205426604108367332379703336825508192221098393233683726759388682312880317740634585885578406708047370086141408262433293070532917325711) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8ea075e6829c6083
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) + (3418363654576032953905962750964787279316172759359097532255064659935439890340661205388452509827309735884232961711921466869837637885364613473428906709105 : Int) * 1) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (3418363654576032953905962750964787279316172759359097532255064659935439890340661205388452509827309735884232961711921466869837637885364613473428906709105 : Int) * 1 * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G016082F01AtanSeries.lo) = N3.frac (3418363654576032953905962750964787279316172759359097532255064659935439890340661205388452509827309735884232961711921466869837637885364613473428906709105) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) + (3418363654995110718205426604108367332379703336825508192221098393233683726759388682312880317740634585885578406708047370086141408262433293070532917325711 : Int) * 1) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (3418363654995110718205426604108367332379703336825508192221098393233683726759388682312880317740634585885578406708047370086141408262433293070532917325711 : Int) * 1 * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G016082F01AtanSeries.hi) = N3.frac (3418363654995110718205426604108367332379703336825508192221098393233683726759388682312880317740634585885578406708047370086141408262433293070532917325711) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G016082F01AtanShifted.lo = N3.frac (3418363654576032953905962750964787279316172759359097532255064659935439890340661205388452509827309735884232961711921466869837637885364613473428906709105) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_417fa4e5bc5dd587
  have hBridge17 : q11EdgeS000G016082F01AtanShifted.hi = N3.frac (3418363654995110718205426604108367332379703336825508192221098393233683726759388682312880317740634585885578406708047370086141408262433293070532917325711) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b346f58f11abde5b
  have hInt18 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (3418363654576032953905962750964787279316172759359097532255064659935439890340661205388452509827309735884232961711921466869837637885364613473428906709105 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (3418363654576032953905962750964787279316172759359097532255064659935439890340661205388452509827309735884232961711921466869837637885364613473428906709105 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G016082F01AtanSeries.lo) = q11EdgeS000G016082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (3418363654995110718205426604108367332379703336825508192221098393233683726759388682312880317740634585885578406708047370086141408262433293070532917325711 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (3418363654995110718205426604108367332379703336825508192221098393233683726759388682312880317740634585885578406708047370086141408262433293070532917325711 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G016082F01AtanSeries.hi) = q11EdgeS000G016082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G016082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_94fc7eee2be0313b : q11EdgeS000G016082F01AtanPositive.lo = N3.frac (68700269882382909616799339582127126164118296823363036798646173411873398050452474399729352526462635531241709938595281775496818692670268505897661205006218529175176977313) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G016082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_57029c4f61767131 : q11EdgeS000G016082F01AtanPositive.hi = N3.frac (68700269882422875987057992100122171995814702959594830986146389180531167997166329395395876886889152892234146064154749464541152883740256427154717274381155633653785322591) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G016082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082F01AtanPositive_exact : atanP q11EdgeS000G016082F01AtanMagnitude = q11EdgeS000G016082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G016082F01AtanMagnitude q11EdgeS000G016082F01AtanReduced q11EdgeS000G016082F01AtanShifted q11EdgeS000G016082F01AtanPositive
    q11EdgeS000G016082F01AtanReduced_exact q11EdgeS000G016082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G016082F01AtanMagnitude = N3.frac (19533081019497787646461) (144911394650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (144911394650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 144911394649999999999 rfl
  have hInt7 : (1 : Int) * 144911394650000000000 < (19533081019497787646461 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19388169624847787646460 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G016082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G016082F01AtanShifted.lo = N3.frac (3418363654576032953905962750964787279316172759359097532255064659935439890340661205388452509827309735884232961711921466869837637885364613473428906709105) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_417fa4e5bc5dd587
  have hBridge24 : q11EdgeS000G016082F01AtanShifted.hi = N3.frac (3418363654995110718205426604108367332379703336825508192221098393233683726759388682312880317740634585885578406708047370086141408262433293070532917325711) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b346f58f11abde5b
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) - (3418363654995110718205426604108367332379703336825508192221098393233683726759388682312880317740634585885578406708047370086141408262433293070532917325711 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (68700269882382909616799339582127126164118296823363036798646173411873398050452474399729352526462635531241709938595281775496818692670268505897661205006218529175176977313 : Int) * 100000000000000000000 * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G016082F01AtanShifted.hi) = N3.frac (68700269882382909616799339582127126164118296823363036798646173411873398050452474399729352526462635531241709938595281775496818692670268505897661205006218529175176977313) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) - (3418363654576032953905962750964787279316172759359097532255064659935439890340661205388452509827309735884232961711921466869837637885364613473428906709105 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (68700269882422875987057992100122171995814702959594830986146389180531167997166329395395876886889152892234146064154749464541152883740256427154717274381155633653785322591 : Int) * 200000000000000000000 * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G016082F01AtanShifted.lo) = N3.frac (68700269882422875987057992100122171995814702959594830986146389180531167997166329395395876886889152892234146064154749464541152883740256427154717274381155633653785322591) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G016082F01AtanPositive.lo = N3.frac (68700269882382909616799339582127126164118296823363036798646173411873398050452474399729352526462635531241709938595281775496818692670268505897661205006218529175176977313) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_94fc7eee2be0313b
  have hBridge46 : q11EdgeS000G016082F01AtanPositive.hi = N3.frac (68700269882422875987057992100122171995814702959594830986146389180531167997166329395395876886889152892234146064154749464541152883740256427154717274381155633653785322591) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_57029c4f61767131
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (68700269882382909616799339582127126164118296823363036798646173411873398050452474399729352526462635531241709938595281775496818692670268505897661205006218529175176977313 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (68700269882382909616799339582127126164118296823363036798646173411873398050452474399729352526462635531241709938595281775496818692670268505897661205006218529175176977313 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G016082F01AtanShifted.hi) = q11EdgeS000G016082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (68700269882422875987057992100122171995814702959594830986146389180531167997166329395395876886889152892234146064154749464541152883740256427154717274381155633653785322591 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (68700269882422875987057992100122171995814702959594830986146389180531167997166329395395876886889152892234146064154749464541152883740256427154717274381155633653785322591 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G016082F01AtanShifted.lo) = q11EdgeS000G016082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G016082F01AtanValue_exact : atanI q11EdgeS000G016082F01AtanArgument = q11EdgeS000G016082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G016082F01AtanArgument q11EdgeS000G016082F01AtanMagnitude q11EdgeS000G016082F01AtanPositive q11EdgeS000G016082F01AtanValue
    q11EdgeS000G016082F01AtanMagnitude_exact q11EdgeS000G016082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G016082F01AtanArgument = N3.frac (19533081019497787646461) (144911394650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (144911394650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 144911394649999999999 rfl
  have hInt7 : (0 : Int) * 144911394650000000000 ≤ (19533081019497787646461 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19533081019497787646461 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G016082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G016082F01AtanPositive.lo = N3.frac (68700269882382909616799339582127126164118296823363036798646173411873398050452474399729352526462635531241709938595281775496818692670268505897661205006218529175176977313) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_94fc7eee2be0313b
  have hBridge10 : q11EdgeS000G016082F01AtanPositive.hi = N3.frac (68700269882422875987057992100122171995814702959594830986146389180531167997166329395395876886889152892234146064154749464541152883740256427154717274381155633653785322591) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_57029c4f61767131
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1718951954241 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (68700269882382909616799339582127126164118296823363036798646173411873398050452474399729352526462635531241709938595281775496818692670268505897661205006218529175176977313 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 40146909188231591509120434698926505284939831972137004260650530172622357681640269683921907155273542631511995226662858077909520904077179564715934166171384978296052645888 rfl
  have hInt13 : (68700269882382909616799339582127126164118296823363036798646173411873398050452474399729352526462635531241709938595281775496818692670268505897661205006218529175176977313 : Int) * 1099511627776 < ((1718951954241 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3796579389575867885437080056083862290824419070470378705115321466854164185589837303052839223631143568767506058450817337192183491070801938915891139428615021703947354111 rfl
  have hBridge14 : (rdn q11EdgeS000G016082F01AtanPositive.lo) = N3.frac (1718951954241) 1099511627776 := root129_rdn_cert (1718951954241 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1718951954243 : Int)-1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) < (68700269882422875987057992100122171995814702959594830986146389180531167997166329395395876886889152892234146064154749464541152883740256427154717274381155633653785322591 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 40146909429813476323656894256155384006590418872907213443012355314629324191739788301864581995886107668829531410762070916302438950933429025221587463466226466087675887615 rfl
  have hInt17 : (68700269882422875987057992100122171995814702959594830986146389180531167997166329395395876886889152892234146064154749464541152883740256427154717274381155633653785322591 : Int) * 1099511627776 ≤ (1718951954243 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3796579147993983070900620498854983569173832169700169522753496324847197675490318685110164383018578531449969874351604498799265444214552478410237842133773533912324112384 rfl
  have hBridge18 : (rup q11EdgeS000G016082F01AtanPositive.hi) = N3.frac (1718951954243) 1099511627776 := root129_rup_cert (1718951954243 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G016082F01AtanValue.lo = N3.frac (1718951954241) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G016082F01AtanValue.hi = N3.frac (1718951954243) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1718951954241 : Int) * 1099511627776 = (1718951954241 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G016082F01AtanPositive.lo) = q11EdgeS000G016082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1718951954243 : Int) * 1099511627776 = (1718951954243 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G016082F01AtanPositive.hi) = q11EdgeS000G016082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G016082F01 : EV := ⟨⟨((401700154667 : Rat) / 274877906944), ((1606800618673 : Rat) / 1099511627776)⟩, ⟨((1498127401965 : Rat) / 1099511627776), ((749063700983 : Rat) / 549755813888)⟩, ⟨((1718951954241 : Rat) / 1099511627776), ((1718951954243 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G016082F01AtU_exact : edge q11EdgeS000G016082F01U q11EdgeS000G016082Y = q11EdgeS000G016082F01 := by
  refine q11Edge082_exact q11EdgeS000G016082F01U q11EdgeS000G016082Y q11EdgeS000G016082F01LogArgument q11EdgeS000G016082F01AtanArgument q11EdgeS000G016082F01LogValue q11EdgeS000G016082F01AtanValue q11EdgeS000G016082F01
    q11EdgeS000G016082F01LogArgument_exact q11EdgeS000G016082F01AtanArgument_exact q11EdgeS000G016082F01LogValue_exact q11EdgeS000G016082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G016082F01U = N3.frac (19533081019497787646461) (5000800873831521445000) := rfl
  have hBridge5 : q11EdgeS000G016082Y = N3.frac (28982278930000000) (1000160174766304289) := rfl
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
  have hInt17 : 0 < (5000800873831521445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5000800873831521444999 rfl
  have hInt18 : (0 : Int) * 5000800873831521445000 ≤ (19533081019497787646461 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19533081019497787646461 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G016082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000160174766304289 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000160174766304288 rfl
  have hInt22 : (0 : Int) * 1000160174766304289 ≤ (28982278930000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28982278930000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G016082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G016082F01LogValue.lo = N3.frac (1498127401965) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G016082F01LogValue.hi = N3.frac (749063700983) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1498127401965 : Int) * (1099511627776 : Int) = (1498127401965 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082F01LogValue.lo) = N3.frac (1498127401965) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (749063700983 : Int) * (549755813888 : Int) = (749063700983 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082F01LogValue.hi) = N3.frac (749063700983) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G016082F01AtanValue.lo = N3.frac (1718951954241) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G016082F01AtanValue.hi = N3.frac (1718951954243) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1498127401965 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (398615774189 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082F01LogValue.lo) - (1 : Rat)) = N3.frac (398615774189) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5000800873831521445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5498438708970139345970601656320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (19533081019497787646461 : Int) * (398615774189 : Int) * (5498438708970139345970601656320000 : Int) = (7786194212883572026666771740995129 : Int) * 5000800873831521445000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G016082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082F01LogValue.lo) - (1 : Rat))) = N3.frac (7786194212883572026666771740995129) (5498438708970139345970601656320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000160174766304289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8591310482765842728079065088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (28982278930000000 : Int) * (1718951954241 : Int) * (8591310482765842728079065088 : Int) = (389212070352197331579140625 : Int) * 1000160174766304289 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G016082Y * q11EdgeS000G016082F01AtanValue.lo) = N3.frac (389212070352197331579140625) (8591310482765842728079065088) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5498438708970139345970601656320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8591310482765842728079065088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5498438708970139345970601656320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((7786194212883572026666771740995129 : Int) * 8591310482765842728079065088 + (389212070352197331579140625 : Int) * 5498438708970139345970601656320000) * (5498438708970139345970601656320000 : Int) = (8035289937908978318877421740995129 : Int) * 5498438708970139345970601656320000 * 8591310482765842728079065088 := rfl
  have hBridge57 : ((q11EdgeS000G016082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G016082Y * q11EdgeS000G016082F01AtanValue.lo)) = N3.frac (8035289937908978318877421740995129) (5498438708970139345970601656320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((749063700983 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (199307887095 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082F01LogValue.hi) - (1 : Rat)) = N3.frac (199307887095) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5000800873831521445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (549843870897013934597060165632000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (19533081019497787646461 : Int) * (199307887095 : Int) * (549843870897013934597060165632000 : Int) = (778619421290310510768626952864159 : Int) * 5000800873831521445000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS000G016082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082F01LogValue.hi) - (1 : Rat))) = N3.frac (778619421290310510768626952864159) (549843870897013934597060165632000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000160174766304289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8591310482765842728079065088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (28982278930000000 : Int) * (1718951954243 : Int) * (8591310482765842728079065088 : Int) = (389212070352650179687421875 : Int) * 1000160174766304289 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G016082Y * q11EdgeS000G016082F01AtanValue.hi) = N3.frac (389212070352650179687421875) (8591310482765842728079065088) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (549843870897013934597060165632000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8591310482765842728079065088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (549843870897013934597060165632000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((778619421290310510768626952864159 : Int) * 8591310482765842728079065088 + (389212070352650179687421875 : Int) * 549843870897013934597060165632000) * (549843870897013934597060165632000 : Int) = (803528993792880122268621952864159 : Int) * 549843870897013934597060165632000 * 8591310482765842728079065088 := rfl
  have hBridge77 : ((q11EdgeS000G016082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G016082Y * q11EdgeS000G016082F01AtanValue.hi)) = N3.frac (803528993792880122268621952864159) (549843870897013934597060165632000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5498438708970139345970601656320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1606800618668 : Int) * 5498438708970139345970601656320000 ≤ (8035289937908978318877421740995129 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1115618870274333140444644695343104 rfl
  have hInt80 : (8035289937908978318877421740995129 : Int) * 1099511627776 < ((1606800618668 : Int)+1) * 5498438708970139345970601656320000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4382819838695806205525956960976895 rfl
  have hBridge81 : (rdn ((q11EdgeS000G016082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G016082Y * q11EdgeS000G016082F01AtanValue.lo))) = N3.frac (1606800618668) 1099511627776 := root129_rdn_cert (1606800618668 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (549843870897013934597060165632000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1606800618673 : Int)-1) * 549843870897013934597060165632000 < (803528993792880122268621952864159 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91737726845210152135015618576383 rfl
  have hInt84 : (803528993792880122268621952864159 : Int) * 1099511627776 ≤ (1606800618673 : Int) * 549843870897013934597060165632000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 458106144051803782462044547055616 rfl
  have hBridge85 : (rup ((q11EdgeS000G016082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G016082Y * q11EdgeS000G016082F01AtanValue.hi))) = N3.frac (1606800618673) 1099511627776 := root129_rup_cert (1606800618673 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G016082F01.g.lo = N3.frac (401700154667) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1606800618668 : Int) * 274877906944 = (401700154667 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G016082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G016082Y * q11EdgeS000G016082F01AtanValue.lo))) = q11EdgeS000G016082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G016082F01.g.hi = N3.frac (1606800618673) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1606800618673 : Int) * 1099511627776 = (1606800618673 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G016082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G016082Y * q11EdgeS000G016082F01AtanValue.hi))) = q11EdgeS000G016082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G016082F01.l.lo = N3.frac (1498127401965) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1498127401965 : Int) * 1099511627776 = (1498127401965 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082F01LogValue.lo) = q11EdgeS000G016082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G016082F01.l.hi = N3.frac (749063700983) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (749063700983 : Int) * 549755813888 = (749063700983 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082F01LogValue.hi) = q11EdgeS000G016082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G016082F01.a.lo = N3.frac (1718951954241) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1718951954241 : Int) * 1099511627776 = (1718951954241 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G016082F01AtanValue.lo = q11EdgeS000G016082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G016082F01.a.hi = N3.frac (1718951954243) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1718951954243 : Int) * 1099511627776 = (1718951954243 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G016082F01AtanValue.hi = q11EdgeS000G016082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G016082F01_exact : edge (q11EdgeS000G016082X + frequencyEdge 1) q11EdgeS000G016082Y = q11EdgeS000G016082F01 := by
  rw [q11EdgeS000G016082F01U_exact]
  exact q11EdgeS000G016082F01AtU_exact

end Li2Lean.P0.Q11Data
end
