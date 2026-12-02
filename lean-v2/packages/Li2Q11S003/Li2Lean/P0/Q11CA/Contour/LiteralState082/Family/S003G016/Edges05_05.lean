/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G016.Coordinates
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
def q11EdgeS003G016082P05U : Rat := ((59195622384242202757 : Rat) / 39671834876860902500)
def q11EdgeS003G016082P05LogArgument : Rat := ((3628942530854134763728295712551498401049 : Rat) / 1573854482496917099025412333114506250000)
def q11EdgeS003G016082P05AtanArgument : Rat := ((59195622384242202757 : Rat) / 11172323903125000000)
theorem q11EdgeS003G016082P05U_exact : q11EdgeS003G016082X - pinnedEdge 5 = q11EdgeS003G016082P05U := by
  have hBridge1 : q11EdgeS003G016082X = N3.frac (187816955802990984889) (79343669753721805000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (79343669753721805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (39671834876860902500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187816955802990984889 : Int) * 32 - (28 : Int) * 79343669753721805000) * (39671834876860902500 : Int) = (59195622384242202757 : Int) * 79343669753721805000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G016082X - pinnedEdge 5) = N3.frac (59195622384242202757) (39671834876860902500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G016082P05U = N3.frac (59195622384242202757) (39671834876860902500) := rfl
  have hInt9 : (39671834876860902500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (39671834876860902500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (59195622384242202757 : Int) * 39671834876860902500 = (59195622384242202757 : Int) * 39671834876860902500 := rfl
  have hBridge12 : (q11EdgeS003G016082X - pinnedEdge 5) = q11EdgeS003G016082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G016082P05LogArgument_exact : q11EdgeS003G016082P05U ^ 2 + q11EdgeS003G016082Y ^ 2 = q11EdgeS003G016082P05LogArgument := by
  have hBridge1 : q11EdgeS003G016082P05U = N3.frac (59195622384242202757) (39671834876860902500) := rfl
  have hInt2 : (39671834876860902500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (39671834876860902500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1573854482496917099025412333114506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (59195622384242202757 : Int) * (59195622384242202757 : Int) * (1573854482496917099025412333114506250000 : Int) = (3504121709457796529343530087551498401049 : Int) * 39671834876860902500 * 39671834876860902500 := rfl
  have hBridge6 : (q11EdgeS003G016082P05U * q11EdgeS003G016082P05U) = N3.frac (3504121709457796529343530087551498401049) (1573854482496917099025412333114506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P05U ^ 2) = (q11EdgeS003G016082P05U * q11EdgeS003G016082P05U) := pow_two q11EdgeS003G016082P05U
  have hBridge8 : (q11EdgeS003G016082P05U ^ 2) = N3.frac (3504121709457796529343530087551498401049) (1573854482496917099025412333114506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082Y = N3.frac (4468929561250000) (15868733950744361) := rfl
  have hInt10 : (15868733950744361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15868733950744361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (251816717199506735844065973298321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4468929561250000 : Int) * (4468929561250000 : Int) * (251816717199506735844065973298321 : Int) = (19971331423414117501562500000000 : Int) * 15868733950744361 * 15868733950744361 := rfl
  have hBridge14 : (q11EdgeS003G016082Y * q11EdgeS003G016082Y) = N3.frac (19971331423414117501562500000000) (251816717199506735844065973298321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G016082Y ^ 2) = (q11EdgeS003G016082Y * q11EdgeS003G016082Y) := pow_two q11EdgeS003G016082Y
  have hBridge16 : (q11EdgeS003G016082Y ^ 2) = N3.frac (19971331423414117501562500000000) (251816717199506735844065973298321) := hBridge15.trans hBridge14
  have hInt17 : (1573854482496917099025412333114506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (251816717199506735844065973298321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1573854482496917099025412333114506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((3504121709457796529343530087551498401049 : Int) * 251816717199506735844065973298321 + (19971331423414117501562500000000 : Int) * 1573854482496917099025412333114506250000) * (1573854482496917099025412333114506250000 : Int) = (3628942530854134763728295712551498401049 : Int) * 1573854482496917099025412333114506250000 * 251816717199506735844065973298321 := rfl
  have hBridge21 : ((q11EdgeS003G016082P05U ^ 2) + (q11EdgeS003G016082Y ^ 2)) = N3.frac (3628942530854134763728295712551498401049) (1573854482496917099025412333114506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G016082P05LogArgument = N3.frac (3628942530854134763728295712551498401049) (1573854482496917099025412333114506250000) := rfl
  have hInt23 : (1573854482496917099025412333114506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1573854482496917099025412333114506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3628942530854134763728295712551498401049 : Int) * 1573854482496917099025412333114506250000 = (3628942530854134763728295712551498401049 : Int) * 1573854482496917099025412333114506250000 := rfl
  have hBridge26 : ((q11EdgeS003G016082P05U ^ 2) + (q11EdgeS003G016082Y ^ 2)) = q11EdgeS003G016082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G016082P05AtanArgument_exact : q11EdgeS003G016082P05U / q11EdgeS003G016082Y = q11EdgeS003G016082P05AtanArgument := by
  have hBridge1 : q11EdgeS003G016082P05U = N3.frac (59195622384242202757) (39671834876860902500) := rfl
  have hBridge2 : q11EdgeS003G016082Y = N3.frac (4468929561250000) (15868733950744361) := rfl
  have hInt3 : (39671834876860902500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15868733950744361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11172323903125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4468929561250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (59195622384242202757 : Int) * 15868733950744361 * (11172323903125000000 : Int) = (59195622384242202757 : Int) * 39671834876860902500 * (4468929561250000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G016082P05U / q11EdgeS003G016082Y) = N3.frac (59195622384242202757) (11172323903125000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G016082P05AtanArgument = N3.frac (59195622384242202757) (11172323903125000000) := rfl
  have hInt10 : (11172323903125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (11172323903125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (59195622384242202757 : Int) * 11172323903125000000 = (59195622384242202757 : Int) * 11172323903125000000 := rfl
  have hBridge13 : (q11EdgeS003G016082P05U / q11EdgeS003G016082Y) = q11EdgeS003G016082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G016082P05LogK : Int := 1
def q11EdgeS003G016082P05LogDown : Rat := ((316902273493 : Rat) / 274877906944)
def q11EdgeS003G016082P05LogUp : Rat := ((1267609093973 : Rat) / 1099511627776)
def q11EdgeS003G016082P05LogY : Rat := ((42024366549 : Rat) / 591780180437)
theorem q11EdgeS003G016082P05LogK_exact : logRed q11EdgeS003G016082P05LogArgument = q11EdgeS003G016082P05LogK := by
  have hBridge1 : q11EdgeS003G016082P05LogArgument = N3.frac (3628942530854134763728295712551498401049) (1573854482496917099025412333114506250000) := rfl
  have hInt2 : (1573854482496917099025412333114506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-563533280810788558895745987655672128551 : Int) * 3628942530854134763728295712551498401049 + (1299376729570068559155045489542992346621 : Int) * 1573854482496917099025412333114506250000 = 1 := rfl
  have hBridge4 : q11EdgeS003G016082P05LogArgument.num = (3628942530854134763728295712551498401049 : Int) ∧ q11EdgeS003G016082P05LogArgument.den = (1573854482496917099025412333114506250000 : Nat) := N3.canonical hInt2 (-563533280810788558895745987655672128551) (1299376729570068559155045489542992346621) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 131 ≤ 3628942530854134763728295712551498401049 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (3628942530854134763728295712551498401049 : Nat) < 2 ^ (131 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 3628942530854134763728295712551498401049 = 131 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 130 ≤ 1573854482496917099025412333114506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1573854482496917099025412333114506250000 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1573854482496917099025412333114506250000 = 130 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1573854482496917099025412333114506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3147708964993834198050824666229012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3628942530854134763728295712551498401049 : Int) * 1 * (3147708964993834198050824666229012500000 : Int) = (3628942530854134763728295712551498401049 : Int) * 1573854482496917099025412333114506250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G016082P05LogArgument / pow2z (1 : Int)) = N3.frac (3628942530854134763728295712551498401049) (3147708964993834198050824666229012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3147708964993834198050824666229012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3147708964993834198050824666229012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (3628942530854134763728295712551498401049 : Int) * 3 ≤ (4 : Int) * 3147708964993834198050824666229012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1704008267412932501018411527261554796853 rfl
  have hBridge42 : (q11EdgeS003G016082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (3147708964993834198050824666229012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3147708964993834198050824666229012499999 rfl
  have hInt45 : (2 : Int) * 3147708964993834198050824666229012500000 ≤ (3628942530854134763728295712551498401049 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4591409662574735895083237805196470203147 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G016082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (131 : Int) - 130 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G016082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G016082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 3628942530854134763728295712551498401049 : Int) - (Nat.log2 1573854482496917099025412333114506250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G016082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS003G016082P05LogDown_exact : rdn (q11EdgeS003G016082P05LogArgument / pow2z q11EdgeS003G016082P05LogK) = q11EdgeS003G016082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G016082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G016082P05LogK]
  have hBridge8 : pow2z q11EdgeS003G016082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082P05LogArgument = N3.frac (3628942530854134763728295712551498401049) (1573854482496917099025412333114506250000) := rfl
  have hInt10 : (1573854482496917099025412333114506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3147708964993834198050824666229012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3628942530854134763728295712551498401049 : Int) * 1 * (3147708964993834198050824666229012500000 : Int) = (3628942530854134763728295712551498401049 : Int) * 1573854482496917099025412333114506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G016082P05LogArgument / pow2z q11EdgeS003G016082P05LogK) = N3.frac (3628942530854134763728295712551498401049) (3147708964993834198050824666229012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3147708964993834198050824666229012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1267609093972 : Int) * 3147708964993834198050824666229012500000 ≤ (3628942530854134763728295712551498401049 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1610785329372517931791960179984605937024 rfl
  have hInt18 : (3628942530854134763728295712551498401049 : Int) * 1099511627776 < ((1267609093972 : Int)+1) * 3147708964993834198050824666229012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1536923635621316266258864486244406562975 rfl
  have hBridge19 : (rdn (q11EdgeS003G016082P05LogArgument / pow2z q11EdgeS003G016082P05LogK)) = N3.frac (1267609093972) 1099511627776 := root129_rdn_cert (1267609093972 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G016082P05LogDown = N3.frac (316902273493) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1267609093972 : Int) * 274877906944 = (316902273493 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G016082P05LogArgument / pow2z q11EdgeS003G016082P05LogK)) = q11EdgeS003G016082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G016082P05LogUp_exact : rup (q11EdgeS003G016082P05LogArgument / pow2z q11EdgeS003G016082P05LogK) = q11EdgeS003G016082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G016082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G016082P05LogK]
  have hBridge8 : pow2z q11EdgeS003G016082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082P05LogArgument = N3.frac (3628942530854134763728295712551498401049) (1573854482496917099025412333114506250000) := rfl
  have hInt10 : (1573854482496917099025412333114506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3147708964993834198050824666229012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3628942530854134763728295712551498401049 : Int) * 1 * (3147708964993834198050824666229012500000 : Int) = (3628942530854134763728295712551498401049 : Int) * 1573854482496917099025412333114506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G016082P05LogArgument / pow2z q11EdgeS003G016082P05LogK) = N3.frac (3628942530854134763728295712551498401049) (3147708964993834198050824666229012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3147708964993834198050824666229012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1267609093973 : Int)-1) * 3147708964993834198050824666229012500000 < (3628942530854134763728295712551498401049 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1610785329372517931791960179984605937023 rfl
  have hInt18 : (3628942530854134763728295712551498401049 : Int) * 1099511627776 ≤ (1267609093973 : Int) * 3147708964993834198050824666229012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1536923635621316266258864486244406562976 rfl
  have hBridge19 : (rup (q11EdgeS003G016082P05LogArgument / pow2z q11EdgeS003G016082P05LogK)) = N3.frac (1267609093973) 1099511627776 := root129_rup_cert (1267609093973 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G016082P05LogUp = N3.frac (1267609093973) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1267609093973 : Int) * 1099511627776 = (1267609093973 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G016082P05LogArgument / pow2z q11EdgeS003G016082P05LogK)) = q11EdgeS003G016082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G016082P05LogY_exact : logCoordinate q11EdgeS003G016082P05LogDown = q11EdgeS003G016082P05LogY := by
  have hBridge1 : q11EdgeS003G016082P05LogDown = N3.frac (316902273493) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((316902273493 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (42024366549 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS003G016082P05LogDown - (1 : Rat)) = N3.frac (42024366549) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((316902273493 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (591780180437 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS003G016082P05LogDown + (1 : Rat)) = N3.frac (591780180437) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (591780180437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (591780180437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (42024366549 : Int) * 274877906944 * (591780180437 : Int) = (42024366549 : Int) * 274877906944 * (591780180437 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G016082P05LogDown - (1 : Rat)) / (q11EdgeS003G016082P05LogDown + (1 : Rat))) = N3.frac (42024366549) (591780180437) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G016082P05LogDown = ((q11EdgeS003G016082P05LogDown - (1 : Rat)) / (q11EdgeS003G016082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G016082P05LogDown = N3.frac (42024366549) (591780180437) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G016082P05LogY = N3.frac (42024366549) (591780180437) := rfl
  have hInt23 : (591780180437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (591780180437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42024366549 : Int) * 591780180437 = (42024366549 : Int) * 591780180437 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G016082P05LogDown = q11EdgeS003G016082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G016082P05LogH0 : Rat := ((184673185421689701516535682259821687717455554318568195684738436785441894865151363258260661593708281525398090868127647748 : Rat) / 184362336555168105075031994921237255574763349699406612416681221158847195124570344717430340209492070642913615116488404715)
def q11EdgeS003G016082P05LogH1 : Rat := ((528041664167935385978814003401351622209780278865575687021143430494855639726076276968674081998499 : Rat) / 1579329059706613590074735712172674334832478133686066186238336973727608564090758851247448442549705)
def q11EdgeS003G016082P05LogH2 : Rat := ((301736763568707264576679961688221330502994666526627812038957570728377888 : Rat) / 1503247671852008609052455368913157610497791757985012517493799608391412315)
def q11EdgeS003G016082P05LogH3 : Rat := ((123125710923863141392091737970831020304617620085 : Rat) / 858498822284041541733296093125188685533407232727)
def q11EdgeS003G016082P05LogH4 : Rat := ((351648729817557585831388 : Rat) / 3151834037622434497598721)
def q11EdgeS003G016082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G016082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G016082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G016082P05LogP1 : Rat := ((1766047383844710169401 : Rat) / 350203781958048277510969)
def q11EdgeS003G016082P05LogP2 : Rat := ((3118923361984745057841780725455466116698801 : Rat) / 122642688897720220247613727589312669361915318961)
def q11EdgeS003G016082P05LogP3 : Rat := ((5508166443845306976774530919637795558496073561605842827603588201 : Rat) / 42949933481485960258641581968947360299936907371000357642679988811183209)
def q11EdgeS003G016082P05LogP4 : Rat := ((9727682937934225053033775121868973339680568733028911706216066008282135811142154837601 : Rat) / 15041229140062986572140340115930231760309315558914916059412733083120081562769131916642366119521)
def q11EdgeS003G016082P05LogP5 : Rat := ((17179549003409562283424971378131024827608118356404861111805824157670367337481985601958014204345112354447001 : Rat) / 5267495330147660145000914140606778730707524277125903211905177747395634146416295563355152577414059161226103289042525849)
def q11EdgeS003G016082P05LogP6 : Rat := ((30339897573103455296721047062213367775199977981785656733464754080905306538252892609143936056076310038254018615439687170386416401 : Rat) / 1844696786064068698927367159346775258188388001985078863736272517208281047522799606005996951797635114394737420036646281153800709861182563537681)
theorem q11EdgeS003G016082P05LogH6_exact : hsum (q11EdgeS003G016082P05LogY ^ 2) 6 0 = q11EdgeS003G016082P05LogH6 := by
  have hBridge1 : q11EdgeS003G016082P05LogY = N3.frac (42024366549) (591780180437) := rfl
  have hInt2 : (591780180437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (591780180437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (350203781958048277510969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (42024366549 : Int) * (42024366549 : Int) * (350203781958048277510969 : Int) = (1766047383844710169401 : Int) * 591780180437 * 591780180437 := rfl
  have hBridge6 : (q11EdgeS003G016082P05LogY * q11EdgeS003G016082P05LogY) = N3.frac (1766047383844710169401) (350203781958048277510969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P05LogY ^ 2) = (q11EdgeS003G016082P05LogY * q11EdgeS003G016082P05LogY) := pow_two q11EdgeS003G016082P05LogY
  have hBridge8 : (q11EdgeS003G016082P05LogY ^ 2) = N3.frac (1766047383844710169401) (350203781958048277510969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G016082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G016082P05LogH5_exact : hsum (q11EdgeS003G016082P05LogY ^ 2) 5 1 = q11EdgeS003G016082P05LogH5 := by
  have hBridge1 : q11EdgeS003G016082P05LogY = N3.frac (42024366549) (591780180437) := rfl
  have hInt2 : (591780180437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (591780180437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (350203781958048277510969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (42024366549 : Int) * (42024366549 : Int) * (350203781958048277510969 : Int) = (1766047383844710169401 : Int) * 591780180437 * 591780180437 := rfl
  have hBridge6 : (q11EdgeS003G016082P05LogY * q11EdgeS003G016082P05LogY) = N3.frac (1766047383844710169401) (350203781958048277510969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P05LogY ^ 2) = (q11EdgeS003G016082P05LogY * q11EdgeS003G016082P05LogY) := pow_two q11EdgeS003G016082P05LogY
  have hBridge8 : (q11EdgeS003G016082P05LogY ^ 2) = N3.frac (1766047383844710169401) (350203781958048277510969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G016082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (350203781958048277510969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1766047383844710169401 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 350203781958048277510969 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G016082P05LogY ^ 2) * q11EdgeS003G016082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G016082P05LogY ^ 2) * q11EdgeS003G016082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G016082P05LogY ^ 2) * q11EdgeS003G016082P05LogH6)) = q11EdgeS003G016082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G016082P05LogY ^ 2) 5 0 q11EdgeS003G016082P05LogH6 q11EdgeS003G016082P05LogH5 q11EdgeS003G016082P05LogH6_exact hBridge32
theorem q11EdgeS003G016082P05LogH4_exact : hsum (q11EdgeS003G016082P05LogY ^ 2) 4 2 = q11EdgeS003G016082P05LogH4 := by
  have hBridge1 : q11EdgeS003G016082P05LogY = N3.frac (42024366549) (591780180437) := rfl
  have hInt2 : (591780180437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (591780180437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (350203781958048277510969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (42024366549 : Int) * (42024366549 : Int) * (350203781958048277510969 : Int) = (1766047383844710169401 : Int) * 591780180437 * 591780180437 := rfl
  have hBridge6 : (q11EdgeS003G016082P05LogY * q11EdgeS003G016082P05LogY) = N3.frac (1766047383844710169401) (350203781958048277510969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P05LogY ^ 2) = (q11EdgeS003G016082P05LogY * q11EdgeS003G016082P05LogY) := pow_two q11EdgeS003G016082P05LogY
  have hBridge8 : (q11EdgeS003G016082P05LogY ^ 2) = N3.frac (1766047383844710169401) (350203781958048277510969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082P05LogH4 = N3.frac (351648729817557585831388) (3151834037622434497598721) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G016082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (350203781958048277510969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (350203781958048277510969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1766047383844710169401 : Int) * (1 : Int) * (350203781958048277510969 : Int) = (160549762167700924491 : Int) * 350203781958048277510969 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G016082P05LogY ^ 2) * q11EdgeS003G016082P05LogH5) = N3.frac (160549762167700924491) (350203781958048277510969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (350203781958048277510969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3151834037622434497598721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 350203781958048277510969 + (160549762167700924491 : Int) * 9) * (3151834037622434497598721 : Int) = (351648729817557585831388 : Int) * 9 * 350203781958048277510969 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G016082P05LogY ^ 2) * q11EdgeS003G016082P05LogH5)) = N3.frac (351648729817557585831388) (3151834037622434497598721) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3151834037622434497598721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3151834037622434497598721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (351648729817557585831388 : Int) * 3151834037622434497598721 = (351648729817557585831388 : Int) * 3151834037622434497598721 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G016082P05LogY ^ 2) * q11EdgeS003G016082P05LogH5)) = q11EdgeS003G016082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G016082P05LogY ^ 2) 4 1 q11EdgeS003G016082P05LogH5 q11EdgeS003G016082P05LogH4 q11EdgeS003G016082P05LogH5_exact hBridge32
theorem q11EdgeS003G016082P05LogH3_exact : hsum (q11EdgeS003G016082P05LogY ^ 2) 3 3 = q11EdgeS003G016082P05LogH3 := by
  have hBridge1 : q11EdgeS003G016082P05LogY = N3.frac (42024366549) (591780180437) := rfl
  have hInt2 : (591780180437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (591780180437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (350203781958048277510969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (42024366549 : Int) * (42024366549 : Int) * (350203781958048277510969 : Int) = (1766047383844710169401 : Int) * 591780180437 * 591780180437 := rfl
  have hBridge6 : (q11EdgeS003G016082P05LogY * q11EdgeS003G016082P05LogY) = N3.frac (1766047383844710169401) (350203781958048277510969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P05LogY ^ 2) = (q11EdgeS003G016082P05LogY * q11EdgeS003G016082P05LogY) := pow_two q11EdgeS003G016082P05LogY
  have hBridge8 : (q11EdgeS003G016082P05LogY ^ 2) = N3.frac (1766047383844710169401) (350203781958048277510969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082P05LogH3 = N3.frac (123125710923863141392091737970831020304617620085) (858498822284041541733296093125188685533407232727) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G016082P05LogH4 = N3.frac (351648729817557585831388) (3151834037622434497598721) := rfl
  have hInt19 : (350203781958048277510969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3151834037622434497598721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (122642688897720220247613727589312669361915318961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1766047383844710169401 : Int) * (351648729817557585831388 : Int) * (122642688897720220247613727589312669361915318961 : Int) = (69003146591845877782572911645478706100328732 : Int) * 350203781958048277510969 * 3151834037622434497598721 := rfl
  have hBridge23 : ((q11EdgeS003G016082P05LogY ^ 2) * q11EdgeS003G016082P05LogH4) = N3.frac (69003146591845877782572911645478706100328732) (122642688897720220247613727589312669361915318961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (122642688897720220247613727589312669361915318961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (858498822284041541733296093125188685533407232727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 122642688897720220247613727589312669361915318961 + (69003146591845877782572911645478706100328732 : Int) * 7) * (858498822284041541733296093125188685533407232727 : Int) = (123125710923863141392091737970831020304617620085 : Int) * 7 * 122642688897720220247613727589312669361915318961 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G016082P05LogY ^ 2) * q11EdgeS003G016082P05LogH4)) = N3.frac (123125710923863141392091737970831020304617620085) (858498822284041541733296093125188685533407232727) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (858498822284041541733296093125188685533407232727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (858498822284041541733296093125188685533407232727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (123125710923863141392091737970831020304617620085 : Int) * 858498822284041541733296093125188685533407232727 = (123125710923863141392091737970831020304617620085 : Int) * 858498822284041541733296093125188685533407232727 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G016082P05LogY ^ 2) * q11EdgeS003G016082P05LogH4)) = q11EdgeS003G016082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G016082P05LogY ^ 2) 3 2 q11EdgeS003G016082P05LogH4 q11EdgeS003G016082P05LogH3 q11EdgeS003G016082P05LogH4_exact hBridge32
theorem q11EdgeS003G016082P05LogH2_exact : hsum (q11EdgeS003G016082P05LogY ^ 2) 2 4 = q11EdgeS003G016082P05LogH2 := by
  have hBridge1 : q11EdgeS003G016082P05LogY = N3.frac (42024366549) (591780180437) := rfl
  have hInt2 : (591780180437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (591780180437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (350203781958048277510969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (42024366549 : Int) * (42024366549 : Int) * (350203781958048277510969 : Int) = (1766047383844710169401 : Int) * 591780180437 * 591780180437 := rfl
  have hBridge6 : (q11EdgeS003G016082P05LogY * q11EdgeS003G016082P05LogY) = N3.frac (1766047383844710169401) (350203781958048277510969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P05LogY ^ 2) = (q11EdgeS003G016082P05LogY * q11EdgeS003G016082P05LogY) := pow_two q11EdgeS003G016082P05LogY
  have hBridge8 : (q11EdgeS003G016082P05LogY ^ 2) = N3.frac (1766047383844710169401) (350203781958048277510969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082P05LogH2 = N3.frac (301736763568707264576679961688221330502994666526627812038957570728377888) (1503247671852008609052455368913157610497791757985012517493799608391412315) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G016082P05LogH3 = N3.frac (123125710923863141392091737970831020304617620085) (858498822284041541733296093125188685533407232727) := rfl
  have hInt19 : (350203781958048277510969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (858498822284041541733296093125188685533407232727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (300649534370401721810491073782631522099558351597002503498759921678282463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1766047383844710169401 : Int) * (123125710923863141392091737970831020304617620085 : Int) * (300649534370401721810491073782631522099558351597002503498759921678282463 : Int) = (217445839661108553237777581117961680687262985925061708039529810019085 : Int) * 350203781958048277510969 * 858498822284041541733296093125188685533407232727 := rfl
  have hBridge23 : ((q11EdgeS003G016082P05LogY ^ 2) * q11EdgeS003G016082P05LogH3) = N3.frac (217445839661108553237777581117961680687262985925061708039529810019085) (300649534370401721810491073782631522099558351597002503498759921678282463) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (300649534370401721810491073782631522099558351597002503498759921678282463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1503247671852008609052455368913157610497791757985012517493799608391412315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 300649534370401721810491073782631522099558351597002503498759921678282463 + (217445839661108553237777581117961680687262985925061708039529810019085 : Int) * 5) * (1503247671852008609052455368913157610497791757985012517493799608391412315 : Int) = (301736763568707264576679961688221330502994666526627812038957570728377888 : Int) * 5 * 300649534370401721810491073782631522099558351597002503498759921678282463 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G016082P05LogY ^ 2) * q11EdgeS003G016082P05LogH3)) = N3.frac (301736763568707264576679961688221330502994666526627812038957570728377888) (1503247671852008609052455368913157610497791757985012517493799608391412315) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1503247671852008609052455368913157610497791757985012517493799608391412315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1503247671852008609052455368913157610497791757985012517493799608391412315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (301736763568707264576679961688221330502994666526627812038957570728377888 : Int) * 1503247671852008609052455368913157610497791757985012517493799608391412315 = (301736763568707264576679961688221330502994666526627812038957570728377888 : Int) * 1503247671852008609052455368913157610497791757985012517493799608391412315 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G016082P05LogY ^ 2) * q11EdgeS003G016082P05LogH3)) = q11EdgeS003G016082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G016082P05LogY ^ 2) 2 3 q11EdgeS003G016082P05LogH3 q11EdgeS003G016082P05LogH2 q11EdgeS003G016082P05LogH3_exact hBridge32
theorem q11EdgeS003G016082P05LogH1_exact : hsum (q11EdgeS003G016082P05LogY ^ 2) 1 5 = q11EdgeS003G016082P05LogH1 := by
  have hBridge1 : q11EdgeS003G016082P05LogY = N3.frac (42024366549) (591780180437) := rfl
  have hInt2 : (591780180437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (591780180437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (350203781958048277510969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (42024366549 : Int) * (42024366549 : Int) * (350203781958048277510969 : Int) = (1766047383844710169401 : Int) * 591780180437 * 591780180437 := rfl
  have hBridge6 : (q11EdgeS003G016082P05LogY * q11EdgeS003G016082P05LogY) = N3.frac (1766047383844710169401) (350203781958048277510969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P05LogY ^ 2) = (q11EdgeS003G016082P05LogY * q11EdgeS003G016082P05LogY) := pow_two q11EdgeS003G016082P05LogY
  have hBridge8 : (q11EdgeS003G016082P05LogY ^ 2) = N3.frac (1766047383844710169401) (350203781958048277510969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082P05LogH1 = N3.frac (528041664167935385978814003401351622209780278865575687021143430494855639726076276968674081998499) (1579329059706613590074735712172674334832478133686066186238336973727608564090758851247448442549705) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G016082P05LogH2 = N3.frac (301736763568707264576679961688221330502994666526627812038957570728377888) (1503247671852008609052455368913157610497791757985012517493799608391412315) := rfl
  have hInt19 : (350203781958048277510969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1503247671852008609052455368913157610497791757985012517493799608391412315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (526443019902204530024911904057558111610826044562022062079445657909202854696919617082482814183235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1766047383844710169401 : Int) * (301736763568707264576679961688221330502994666526627812038957570728377888 : Int) * (526443019902204530024911904057558111610826044562022062079445657909202854696919617082482814183235 : Int) = (532881421910285317967366447931170199651411434517874980565924195217595009718886628730422605088 : Int) * 350203781958048277510969 * 1503247671852008609052455368913157610497791757985012517493799608391412315 := rfl
  have hBridge23 : ((q11EdgeS003G016082P05LogY ^ 2) * q11EdgeS003G016082P05LogH2) = N3.frac (532881421910285317967366447931170199651411434517874980565924195217595009718886628730422605088) (526443019902204530024911904057558111610826044562022062079445657909202854696919617082482814183235) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (526443019902204530024911904057558111610826044562022062079445657909202854696919617082482814183235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1579329059706613590074735712172674334832478133686066186238336973727608564090758851247448442549705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 526443019902204530024911904057558111610826044562022062079445657909202854696919617082482814183235 + (532881421910285317967366447931170199651411434517874980565924195217595009718886628730422605088 : Int) * 3) * (1579329059706613590074735712172674334832478133686066186238336973727608564090758851247448442549705 : Int) = (528041664167935385978814003401351622209780278865575687021143430494855639726076276968674081998499 : Int) * 3 * 526443019902204530024911904057558111610826044562022062079445657909202854696919617082482814183235 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G016082P05LogY ^ 2) * q11EdgeS003G016082P05LogH2)) = N3.frac (528041664167935385978814003401351622209780278865575687021143430494855639726076276968674081998499) (1579329059706613590074735712172674334832478133686066186238336973727608564090758851247448442549705) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1579329059706613590074735712172674334832478133686066186238336973727608564090758851247448442549705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1579329059706613590074735712172674334832478133686066186238336973727608564090758851247448442549705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (528041664167935385978814003401351622209780278865575687021143430494855639726076276968674081998499 : Int) * 1579329059706613590074735712172674334832478133686066186238336973727608564090758851247448442549705 = (528041664167935385978814003401351622209780278865575687021143430494855639726076276968674081998499 : Int) * 1579329059706613590074735712172674334832478133686066186238336973727608564090758851247448442549705 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G016082P05LogY ^ 2) * q11EdgeS003G016082P05LogH2)) = q11EdgeS003G016082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G016082P05LogY ^ 2) 1 4 q11EdgeS003G016082P05LogH2 q11EdgeS003G016082P05LogH1 q11EdgeS003G016082P05LogH2_exact hBridge32
theorem q11EdgeS003G016082P05LogH0_exact : hsum (q11EdgeS003G016082P05LogY ^ 2) 0 6 = q11EdgeS003G016082P05LogH0 := by
  have hBridge1 : q11EdgeS003G016082P05LogY = N3.frac (42024366549) (591780180437) := rfl
  have hInt2 : (591780180437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (591780180437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (350203781958048277510969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (42024366549 : Int) * (42024366549 : Int) * (350203781958048277510969 : Int) = (1766047383844710169401 : Int) * 591780180437 * 591780180437 := rfl
  have hBridge6 : (q11EdgeS003G016082P05LogY * q11EdgeS003G016082P05LogY) = N3.frac (1766047383844710169401) (350203781958048277510969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P05LogY ^ 2) = (q11EdgeS003G016082P05LogY * q11EdgeS003G016082P05LogY) := pow_two q11EdgeS003G016082P05LogY
  have hBridge8 : (q11EdgeS003G016082P05LogY ^ 2) = N3.frac (1766047383844710169401) (350203781958048277510969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082P05LogH0 = N3.frac (184673185421689701516535682259821687717455554318568195684738436785441894865151363258260661593708281525398090868127647748) (184362336555168105075031994921237255574763349699406612416681221158847195124570344717430340209492070642913615116488404715) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G016082P05LogH1 = N3.frac (528041664167935385978814003401351622209780278865575687021143430494855639726076276968674081998499) (1579329059706613590074735712172674334832478133686066186238336973727608564090758851247448442549705) := rfl
  have hInt19 : (350203781958048277510969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1579329059706613590074735712172674334832478133686066186238336973727608564090758851247448442549705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (184362336555168105075031994921237255574763349699406612416681221158847195124570344717430340209492070642913615116488404715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1766047383844710169401 : Int) * (528041664167935385978814003401351622209780278865575687021143430494855639726076276968674081998499 : Int) * (184362336555168105075031994921237255574763349699406612416681221158847195124570344717430340209492070642913615116488404715 : Int) = (310848866521596441503687338584432142692204619161583268057215626594699740581018540830321384216210882484475751639243033 : Int) * 350203781958048277510969 * 1579329059706613590074735712172674334832478133686066186238336973727608564090758851247448442549705 := rfl
  have hBridge23 : ((q11EdgeS003G016082P05LogY ^ 2) * q11EdgeS003G016082P05LogH1) = N3.frac (310848866521596441503687338584432142692204619161583268057215626594699740581018540830321384216210882484475751639243033) (184362336555168105075031994921237255574763349699406612416681221158847195124570344717430340209492070642913615116488404715) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (184362336555168105075031994921237255574763349699406612416681221158847195124570344717430340209492070642913615116488404715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (184362336555168105075031994921237255574763349699406612416681221158847195124570344717430340209492070642913615116488404715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 184362336555168105075031994921237255574763349699406612416681221158847195124570344717430340209492070642913615116488404715 + (310848866521596441503687338584432142692204619161583268057215626594699740581018540830321384216210882484475751639243033 : Int) * 1) * (184362336555168105075031994921237255574763349699406612416681221158847195124570344717430340209492070642913615116488404715 : Int) = (184673185421689701516535682259821687717455554318568195684738436785441894865151363258260661593708281525398090868127647748 : Int) * 1 * 184362336555168105075031994921237255574763349699406612416681221158847195124570344717430340209492070642913615116488404715 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G016082P05LogY ^ 2) * q11EdgeS003G016082P05LogH1)) = N3.frac (184673185421689701516535682259821687717455554318568195684738436785441894865151363258260661593708281525398090868127647748) (184362336555168105075031994921237255574763349699406612416681221158847195124570344717430340209492070642913615116488404715) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (184362336555168105075031994921237255574763349699406612416681221158847195124570344717430340209492070642913615116488404715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (184362336555168105075031994921237255574763349699406612416681221158847195124570344717430340209492070642913615116488404715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (184673185421689701516535682259821687717455554318568195684738436785441894865151363258260661593708281525398090868127647748 : Int) * 184362336555168105075031994921237255574763349699406612416681221158847195124570344717430340209492070642913615116488404715 = (184673185421689701516535682259821687717455554318568195684738436785441894865151363258260661593708281525398090868127647748 : Int) * 184362336555168105075031994921237255574763349699406612416681221158847195124570344717430340209492070642913615116488404715 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G016082P05LogY ^ 2) * q11EdgeS003G016082P05LogH1)) = q11EdgeS003G016082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G016082P05LogY ^ 2) 0 5 q11EdgeS003G016082P05LogH1 q11EdgeS003G016082P05LogH0 q11EdgeS003G016082P05LogH1_exact hBridge32
theorem q11EdgeS003G016082P05LogP0_exact : (q11EdgeS003G016082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G016082P05LogP0 := by
  have hBridge1 : q11EdgeS003G016082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G016082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G016082P05LogP1_exact : (q11EdgeS003G016082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G016082P05LogP1 := by
  have hBridge1 : q11EdgeS003G016082P05LogP1 = N3.frac (1766047383844710169401) (350203781958048277510969) := rfl
  have hBridge2 : q11EdgeS003G016082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G016082P05LogY = N3.frac (42024366549) (591780180437) := rfl
  have hInt4 : (591780180437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (591780180437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (350203781958048277510969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (42024366549 : Int) * (42024366549 : Int) * (350203781958048277510969 : Int) = (1766047383844710169401 : Int) * 591780180437 * 591780180437 := rfl
  have hBridge8 : (q11EdgeS003G016082P05LogY * q11EdgeS003G016082P05LogY) = N3.frac (1766047383844710169401) (350203781958048277510969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082P05LogY ^ 2) = (q11EdgeS003G016082P05LogY * q11EdgeS003G016082P05LogY) := pow_two q11EdgeS003G016082P05LogY
  have hBridge10 : (q11EdgeS003G016082P05LogY ^ 2) = N3.frac (1766047383844710169401) (350203781958048277510969) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (350203781958048277510969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (350203781958048277510969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1766047383844710169401 : Int) * (350203781958048277510969 : Int) = (1766047383844710169401 : Int) * 1 * 350203781958048277510969 := rfl
  have hBridge15 : (q11EdgeS003G016082P05LogP0 * (q11EdgeS003G016082P05LogY ^ 2)) = N3.frac (1766047383844710169401) (350203781958048277510969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (350203781958048277510969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (350203781958048277510969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1766047383844710169401 : Int) * 350203781958048277510969 = (1766047383844710169401 : Int) * 350203781958048277510969 := rfl
  have hBridge19 : (q11EdgeS003G016082P05LogP0 * (q11EdgeS003G016082P05LogY ^ 2)) = q11EdgeS003G016082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082P05LogY ^ 2) 0 q11EdgeS003G016082P05LogP0 q11EdgeS003G016082P05LogP1 q11EdgeS003G016082P05LogP0_exact hBridge19
theorem q11EdgeS003G016082P05LogP2_exact : (q11EdgeS003G016082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G016082P05LogP2 := by
  have hBridge1 : q11EdgeS003G016082P05LogP2 = N3.frac (3118923361984745057841780725455466116698801) (122642688897720220247613727589312669361915318961) := rfl
  have hBridge2 : q11EdgeS003G016082P05LogP1 = N3.frac (1766047383844710169401) (350203781958048277510969) := rfl
  have hBridge3 : q11EdgeS003G016082P05LogY = N3.frac (42024366549) (591780180437) := rfl
  have hInt4 : (591780180437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (591780180437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (350203781958048277510969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (42024366549 : Int) * (42024366549 : Int) * (350203781958048277510969 : Int) = (1766047383844710169401 : Int) * 591780180437 * 591780180437 := rfl
  have hBridge8 : (q11EdgeS003G016082P05LogY * q11EdgeS003G016082P05LogY) = N3.frac (1766047383844710169401) (350203781958048277510969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082P05LogY ^ 2) = (q11EdgeS003G016082P05LogY * q11EdgeS003G016082P05LogY) := pow_two q11EdgeS003G016082P05LogY
  have hBridge10 : (q11EdgeS003G016082P05LogY ^ 2) = N3.frac (1766047383844710169401) (350203781958048277510969) := hBridge9.trans hBridge8
  have hInt11 : (350203781958048277510969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (350203781958048277510969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (122642688897720220247613727589312669361915318961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1766047383844710169401 : Int) * (1766047383844710169401 : Int) * (122642688897720220247613727589312669361915318961 : Int) = (3118923361984745057841780725455466116698801 : Int) * 350203781958048277510969 * 350203781958048277510969 := rfl
  have hBridge15 : (q11EdgeS003G016082P05LogP1 * (q11EdgeS003G016082P05LogY ^ 2)) = N3.frac (3118923361984745057841780725455466116698801) (122642688897720220247613727589312669361915318961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (122642688897720220247613727589312669361915318961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (122642688897720220247613727589312669361915318961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3118923361984745057841780725455466116698801 : Int) * 122642688897720220247613727589312669361915318961 = (3118923361984745057841780725455466116698801 : Int) * 122642688897720220247613727589312669361915318961 := rfl
  have hBridge19 : (q11EdgeS003G016082P05LogP1 * (q11EdgeS003G016082P05LogY ^ 2)) = q11EdgeS003G016082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082P05LogY ^ 2) 1 q11EdgeS003G016082P05LogP1 q11EdgeS003G016082P05LogP2 q11EdgeS003G016082P05LogP1_exact hBridge19
theorem q11EdgeS003G016082P05LogP3_exact : (q11EdgeS003G016082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G016082P05LogP3 := by
  have hBridge1 : q11EdgeS003G016082P05LogP3 = N3.frac (5508166443845306976774530919637795558496073561605842827603588201) (42949933481485960258641581968947360299936907371000357642679988811183209) := rfl
  have hBridge2 : q11EdgeS003G016082P05LogP2 = N3.frac (3118923361984745057841780725455466116698801) (122642688897720220247613727589312669361915318961) := rfl
  have hBridge3 : q11EdgeS003G016082P05LogY = N3.frac (42024366549) (591780180437) := rfl
  have hInt4 : (591780180437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (591780180437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (350203781958048277510969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (42024366549 : Int) * (42024366549 : Int) * (350203781958048277510969 : Int) = (1766047383844710169401 : Int) * 591780180437 * 591780180437 := rfl
  have hBridge8 : (q11EdgeS003G016082P05LogY * q11EdgeS003G016082P05LogY) = N3.frac (1766047383844710169401) (350203781958048277510969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082P05LogY ^ 2) = (q11EdgeS003G016082P05LogY * q11EdgeS003G016082P05LogY) := pow_two q11EdgeS003G016082P05LogY
  have hBridge10 : (q11EdgeS003G016082P05LogY ^ 2) = N3.frac (1766047383844710169401) (350203781958048277510969) := hBridge9.trans hBridge8
  have hInt11 : (122642688897720220247613727589312669361915318961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (350203781958048277510969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (42949933481485960258641581968947360299936907371000357642679988811183209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3118923361984745057841780725455466116698801 : Int) * (1766047383844710169401 : Int) * (42949933481485960258641581968947360299936907371000357642679988811183209 : Int) = (5508166443845306976774530919637795558496073561605842827603588201 : Int) * 122642688897720220247613727589312669361915318961 * 350203781958048277510969 := rfl
  have hBridge15 : (q11EdgeS003G016082P05LogP2 * (q11EdgeS003G016082P05LogY ^ 2)) = N3.frac (5508166443845306976774530919637795558496073561605842827603588201) (42949933481485960258641581968947360299936907371000357642679988811183209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (42949933481485960258641581968947360299936907371000357642679988811183209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (42949933481485960258641581968947360299936907371000357642679988811183209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5508166443845306976774530919637795558496073561605842827603588201 : Int) * 42949933481485960258641581968947360299936907371000357642679988811183209 = (5508166443845306976774530919637795558496073561605842827603588201 : Int) * 42949933481485960258641581968947360299936907371000357642679988811183209 := rfl
  have hBridge19 : (q11EdgeS003G016082P05LogP2 * (q11EdgeS003G016082P05LogY ^ 2)) = q11EdgeS003G016082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082P05LogY ^ 2) 2 q11EdgeS003G016082P05LogP2 q11EdgeS003G016082P05LogP3 q11EdgeS003G016082P05LogP2_exact hBridge19
theorem q11EdgeS003G016082P05LogP4_exact : (q11EdgeS003G016082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G016082P05LogP4 := by
  have hBridge1 : q11EdgeS003G016082P05LogP4 = N3.frac (9727682937934225053033775121868973339680568733028911706216066008282135811142154837601) (15041229140062986572140340115930231760309315558914916059412733083120081562769131916642366119521) := rfl
  have hBridge2 : q11EdgeS003G016082P05LogP3 = N3.frac (5508166443845306976774530919637795558496073561605842827603588201) (42949933481485960258641581968947360299936907371000357642679988811183209) := rfl
  have hBridge3 : q11EdgeS003G016082P05LogY = N3.frac (42024366549) (591780180437) := rfl
  have hInt4 : (591780180437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (591780180437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (350203781958048277510969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (42024366549 : Int) * (42024366549 : Int) * (350203781958048277510969 : Int) = (1766047383844710169401 : Int) * 591780180437 * 591780180437 := rfl
  have hBridge8 : (q11EdgeS003G016082P05LogY * q11EdgeS003G016082P05LogY) = N3.frac (1766047383844710169401) (350203781958048277510969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082P05LogY ^ 2) = (q11EdgeS003G016082P05LogY * q11EdgeS003G016082P05LogY) := pow_two q11EdgeS003G016082P05LogY
  have hBridge10 : (q11EdgeS003G016082P05LogY ^ 2) = N3.frac (1766047383844710169401) (350203781958048277510969) := hBridge9.trans hBridge8
  have hInt11 : (42949933481485960258641581968947360299936907371000357642679988811183209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (350203781958048277510969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15041229140062986572140340115930231760309315558914916059412733083120081562769131916642366119521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5508166443845306976774530919637795558496073561605842827603588201 : Int) * (1766047383844710169401 : Int) * (15041229140062986572140340115930231760309315558914916059412733083120081562769131916642366119521 : Int) = (9727682937934225053033775121868973339680568733028911706216066008282135811142154837601 : Int) * 42949933481485960258641581968947360299936907371000357642679988811183209 * 350203781958048277510969 := rfl
  have hBridge15 : (q11EdgeS003G016082P05LogP3 * (q11EdgeS003G016082P05LogY ^ 2)) = N3.frac (9727682937934225053033775121868973339680568733028911706216066008282135811142154837601) (15041229140062986572140340115930231760309315558914916059412733083120081562769131916642366119521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15041229140062986572140340115930231760309315558914916059412733083120081562769131916642366119521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15041229140062986572140340115930231760309315558914916059412733083120081562769131916642366119521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9727682937934225053033775121868973339680568733028911706216066008282135811142154837601 : Int) * 15041229140062986572140340115930231760309315558914916059412733083120081562769131916642366119521 = (9727682937934225053033775121868973339680568733028911706216066008282135811142154837601 : Int) * 15041229140062986572140340115930231760309315558914916059412733083120081562769131916642366119521 := rfl
  have hBridge19 : (q11EdgeS003G016082P05LogP3 * (q11EdgeS003G016082P05LogY ^ 2)) = q11EdgeS003G016082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082P05LogY ^ 2) 3 q11EdgeS003G016082P05LogP3 q11EdgeS003G016082P05LogP4 q11EdgeS003G016082P05LogP3_exact hBridge19
theorem q11EdgeS003G016082P05LogP5_exact : (q11EdgeS003G016082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G016082P05LogP5 := by
  have hBridge1 : q11EdgeS003G016082P05LogP5 = N3.frac (17179549003409562283424971378131024827608118356404861111805824157670367337481985601958014204345112354447001) (5267495330147660145000914140606778730707524277125903211905177747395634146416295563355152577414059161226103289042525849) := rfl
  have hBridge2 : q11EdgeS003G016082P05LogP4 = N3.frac (9727682937934225053033775121868973339680568733028911706216066008282135811142154837601) (15041229140062986572140340115930231760309315558914916059412733083120081562769131916642366119521) := rfl
  have hBridge3 : q11EdgeS003G016082P05LogY = N3.frac (42024366549) (591780180437) := rfl
  have hInt4 : (591780180437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (591780180437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (350203781958048277510969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (42024366549 : Int) * (42024366549 : Int) * (350203781958048277510969 : Int) = (1766047383844710169401 : Int) * 591780180437 * 591780180437 := rfl
  have hBridge8 : (q11EdgeS003G016082P05LogY * q11EdgeS003G016082P05LogY) = N3.frac (1766047383844710169401) (350203781958048277510969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082P05LogY ^ 2) = (q11EdgeS003G016082P05LogY * q11EdgeS003G016082P05LogY) := pow_two q11EdgeS003G016082P05LogY
  have hBridge10 : (q11EdgeS003G016082P05LogY ^ 2) = N3.frac (1766047383844710169401) (350203781958048277510969) := hBridge9.trans hBridge8
  have hInt11 : (15041229140062986572140340115930231760309315558914916059412733083120081562769131916642366119521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (350203781958048277510969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5267495330147660145000914140606778730707524277125903211905177747395634146416295563355152577414059161226103289042525849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9727682937934225053033775121868973339680568733028911706216066008282135811142154837601 : Int) * (1766047383844710169401 : Int) * (5267495330147660145000914140606778730707524277125903211905177747395634146416295563355152577414059161226103289042525849 : Int) = (17179549003409562283424971378131024827608118356404861111805824157670367337481985601958014204345112354447001 : Int) * 15041229140062986572140340115930231760309315558914916059412733083120081562769131916642366119521 * 350203781958048277510969 := rfl
  have hBridge15 : (q11EdgeS003G016082P05LogP4 * (q11EdgeS003G016082P05LogY ^ 2)) = N3.frac (17179549003409562283424971378131024827608118356404861111805824157670367337481985601958014204345112354447001) (5267495330147660145000914140606778730707524277125903211905177747395634146416295563355152577414059161226103289042525849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5267495330147660145000914140606778730707524277125903211905177747395634146416295563355152577414059161226103289042525849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5267495330147660145000914140606778730707524277125903211905177747395634146416295563355152577414059161226103289042525849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17179549003409562283424971378131024827608118356404861111805824157670367337481985601958014204345112354447001 : Int) * 5267495330147660145000914140606778730707524277125903211905177747395634146416295563355152577414059161226103289042525849 = (17179549003409562283424971378131024827608118356404861111805824157670367337481985601958014204345112354447001 : Int) * 5267495330147660145000914140606778730707524277125903211905177747395634146416295563355152577414059161226103289042525849 := rfl
  have hBridge19 : (q11EdgeS003G016082P05LogP4 * (q11EdgeS003G016082P05LogY ^ 2)) = q11EdgeS003G016082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082P05LogY ^ 2) 4 q11EdgeS003G016082P05LogP4 q11EdgeS003G016082P05LogP5 q11EdgeS003G016082P05LogP4_exact hBridge19
theorem q11EdgeS003G016082P05LogP6_exact : (q11EdgeS003G016082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G016082P05LogP6 := by
  have hBridge1 : q11EdgeS003G016082P05LogP6 = N3.frac (30339897573103455296721047062213367775199977981785656733464754080905306538252892609143936056076310038254018615439687170386416401) (1844696786064068698927367159346775258188388001985078863736272517208281047522799606005996951797635114394737420036646281153800709861182563537681) := rfl
  have hBridge2 : q11EdgeS003G016082P05LogP5 = N3.frac (17179549003409562283424971378131024827608118356404861111805824157670367337481985601958014204345112354447001) (5267495330147660145000914140606778730707524277125903211905177747395634146416295563355152577414059161226103289042525849) := rfl
  have hBridge3 : q11EdgeS003G016082P05LogY = N3.frac (42024366549) (591780180437) := rfl
  have hInt4 : (591780180437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (591780180437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (350203781958048277510969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (42024366549 : Int) * (42024366549 : Int) * (350203781958048277510969 : Int) = (1766047383844710169401 : Int) * 591780180437 * 591780180437 := rfl
  have hBridge8 : (q11EdgeS003G016082P05LogY * q11EdgeS003G016082P05LogY) = N3.frac (1766047383844710169401) (350203781958048277510969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082P05LogY ^ 2) = (q11EdgeS003G016082P05LogY * q11EdgeS003G016082P05LogY) := pow_two q11EdgeS003G016082P05LogY
  have hBridge10 : (q11EdgeS003G016082P05LogY ^ 2) = N3.frac (1766047383844710169401) (350203781958048277510969) := hBridge9.trans hBridge8
  have hInt11 : (5267495330147660145000914140606778730707524277125903211905177747395634146416295563355152577414059161226103289042525849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (350203781958048277510969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1844696786064068698927367159346775258188388001985078863736272517208281047522799606005996951797635114394737420036646281153800709861182563537681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17179549003409562283424971378131024827608118356404861111805824157670367337481985601958014204345112354447001 : Int) * (1766047383844710169401 : Int) * (1844696786064068698927367159346775258188388001985078863736272517208281047522799606005996951797635114394737420036646281153800709861182563537681 : Int) = (30339897573103455296721047062213367775199977981785656733464754080905306538252892609143936056076310038254018615439687170386416401 : Int) * 5267495330147660145000914140606778730707524277125903211905177747395634146416295563355152577414059161226103289042525849 * 350203781958048277510969 := rfl
  have hBridge15 : (q11EdgeS003G016082P05LogP5 * (q11EdgeS003G016082P05LogY ^ 2)) = N3.frac (30339897573103455296721047062213367775199977981785656733464754080905306538252892609143936056076310038254018615439687170386416401) (1844696786064068698927367159346775258188388001985078863736272517208281047522799606005996951797635114394737420036646281153800709861182563537681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1844696786064068698927367159346775258188388001985078863736272517208281047522799606005996951797635114394737420036646281153800709861182563537681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1844696786064068698927367159346775258188388001985078863736272517208281047522799606005996951797635114394737420036646281153800709861182563537681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30339897573103455296721047062213367775199977981785656733464754080905306538252892609143936056076310038254018615439687170386416401 : Int) * 1844696786064068698927367159346775258188388001985078863736272517208281047522799606005996951797635114394737420036646281153800709861182563537681 = (30339897573103455296721047062213367775199977981785656733464754080905306538252892609143936056076310038254018615439687170386416401 : Int) * 1844696786064068698927367159346775258188388001985078863736272517208281047522799606005996951797635114394737420036646281153800709861182563537681 := rfl
  have hBridge19 : (q11EdgeS003G016082P05LogP5 * (q11EdgeS003G016082P05LogY ^ 2)) = q11EdgeS003G016082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082P05LogY ^ 2) 5 q11EdgeS003G016082P05LogP5 q11EdgeS003G016082P05LogP6 q11EdgeS003G016082P05LogP5_exact hBridge19
def q11EdgeS003G016082P05LogPositive : QI := ⟨((918546963975 : Rat) / 1099511627776), ((114818370497 : Rat) / 137438953472)⟩
theorem q11EdgeS003G016082P05LogPositive_exact : logPos q11EdgeS003G016082P05LogArgument q11EdgeS003G016082P05LogK = q11EdgeS003G016082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G016082P05LogArgument q11EdgeS003G016082P05LogK q11EdgeS003G016082P05LogDown q11EdgeS003G016082P05LogUp q11EdgeS003G016082P05LogY q11EdgeS003G016082P05LogH0 q11EdgeS003G016082P05LogP6 q11EdgeS003G016082P05LogPositive
    q11EdgeS003G016082P05LogDown_exact q11EdgeS003G016082P05LogUp_exact q11EdgeS003G016082P05LogY_exact q11EdgeS003G016082P05LogH0_exact q11EdgeS003G016082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G016082P05LogDown = N3.frac (316902273493) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G016082P05LogUp = N3.frac (1267609093973) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G016082P05LogY = N3.frac (42024366549) (591780180437) := rfl
  have hBridge7 : q11EdgeS003G016082P05LogH0 = N3.frac (184673185421689701516535682259821687717455554318568195684738436785441894865151363258260661593708281525398090868127647748) (184362336555168105075031994921237255574763349699406612416681221158847195124570344717430340209492070642913615116488404715) := rfl
  have hBridge8 : q11EdgeS003G016082P05LogP6 = N3.frac (30339897573103455296721047062213367775199977981785656733464754080905306538252892609143936056076310038254018615439687170386416401) (1844696786064068698927367159346775258188388001985078863736272517208281047522799606005996951797635114394737420036646281153800709861182563537681) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (316902273493 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 316902273492 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G016082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (591780180437 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 591780180436 rfl
  have hInt15 : (0 : Int) * 591780180437 ≤ (42024366549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42024366549 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G016082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (591780180437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (184362336555168105075031994921237255574763349699406612416681221158847195124570344717430340209492070642913615116488404715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (109101976792404302226169809378037850707320139228689374807774537686092095369729585288980216508151513945184169749039478916060981560455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (42024366549 : Int) * (184673185421689701516535682259821687717455554318568195684738436785441894865151363258260661593708281525398090868127647748 : Int) * (109101976792404302226169809378037850707320139228689374807774537686092095369729585288980216508151513945184169749039478916060981560455 : Int) = (7760773635932531151469296695924543260018163360299489772309008112660675456754241815932196995001243335000214223787005890283106381652 : Int) * 591780180437 * 184362336555168105075031994921237255574763349699406612416681221158847195124570344717430340209492070642913615116488404715 := rfl
  have hBridge21 : (q11EdgeS003G016082P05LogY * q11EdgeS003G016082P05LogH0) = N3.frac (7760773635932531151469296695924543260018163360299489772309008112660675456754241815932196995001243335000214223787005890283106381652) (109101976792404302226169809378037850707320139228689374807774537686092095369729585288980216508151513945184169749039478916060981560455) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (109101976792404302226169809378037850707320139228689374807774537686092095369729585288980216508151513945184169749039478916060981560455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (109101976792404302226169809378037850707320139228689374807774537686092095369729585288980216508151513945184169749039478916060981560455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (7760773635932531151469296695924543260018163360299489772309008112660675456754241815932196995001243335000214223787005890283106381652 : Int) * (109101976792404302226169809378037850707320139228689374807774537686092095369729585288980216508151513945184169749039478916060981560455 : Int) = (15521547271865062302938593391849086520036326720598979544618016225321350913508483631864393990002486670000428447574011780566212763304 : Int) * 1 * 109101976792404302226169809378037850707320139228689374807774537686092095369729585288980216508151513945184169749039478916060981560455 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G016082P05LogY * q11EdgeS003G016082P05LogH0)) = N3.frac (15521547271865062302938593391849086520036326720598979544618016225321350913508483631864393990002486670000428447574011780566212763304) (109101976792404302226169809378037850707320139228689374807774537686092095369729585288980216508151513945184169749039478916060981560455) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (591780180437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1844696786064068698927367159346775258188388001985078863736272517208281047522799606005996951797635114394737420036646281153800709861182563537681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1091654996908548561693601165915582793344811513552895884163526286215320745813649722713621385038876499506404846472522395413541216629989302672527079228546597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (42024366549 : Int) * (30339897573103455296721047062213367775199977981785656733464754080905306538252892609143936056076310038254018615439687170386416401 : Int) * (1091654996908548561693601165915582793344811513552895884163526286215320745813649722713621385038876499506404846472522395413541216629989302672527079228546597 : Int) = (1275014976671215128887840839545534174632748506483289684117812820268108203722745849066197757921168271762955090267506884450211380806169370149 : Int) * 591780180437 * 1844696786064068698927367159346775258188388001985078863736272517208281047522799606005996951797635114394737420036646281153800709861182563537681 := rfl
  have hBridge31 : (q11EdgeS003G016082P05LogY * q11EdgeS003G016082P05LogP6) = N3.frac (1275014976671215128887840839545534174632748506483289684117812820268108203722745849066197757921168271762955090267506884450211380806169370149) (1091654996908548561693601165915582793344811513552895884163526286215320745813649722713621385038876499506404846472522395413541216629989302672527079228546597) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (591780180437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (591780180437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (350203781958048277510969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (42024366549 : Int) * (42024366549 : Int) * (350203781958048277510969 : Int) = (1766047383844710169401 : Int) * 591780180437 * 591780180437 := rfl
  have hBridge36 : (q11EdgeS003G016082P05LogY * q11EdgeS003G016082P05LogY) = N3.frac (1766047383844710169401) (350203781958048277510969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G016082P05LogY ^ 2) = (q11EdgeS003G016082P05LogY * q11EdgeS003G016082P05LogY) := pow_two q11EdgeS003G016082P05LogY
  have hBridge38 : (q11EdgeS003G016082P05LogY ^ 2) = N3.frac (1766047383844710169401) (350203781958048277510969) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (350203781958048277510969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (350203781958048277510969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 350203781958048277510969 - (1766047383844710169401 : Int) * 1) * (350203781958048277510969 : Int) = (348437734574203567341568 : Int) * 1 * 350203781958048277510969 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G016082P05LogY ^ 2)) = N3.frac (348437734574203567341568) (350203781958048277510969) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (1091654996908548561693601165915582793344811513552895884163526286215320745813649722713621385038876499506404846472522395413541216629989302672527079228546597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (350203781958048277510969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1086149875174648221650093620923890173201619466062953231267018244569388122040354560886229095444019061346532879887370107631819849457261432711588699789328384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (348437734574203567341568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1275014976671215128887840839545534174632748506483289684117812820268108203722745849066197757921168271762955090267506884450211380806169370149 : Int) * 350203781958048277510969 * (1086149875174648221650093620923890173201619466062953231267018244569388122040354560886229095444019061346532879887370107631819849457261432711588699789328384 : Int) = (1275014976671215128887840839545534174632748506483289684117812820268108203722745849066197757921168271762955090267506884450211380806169370149 : Int) * 1091654996908548561693601165915582793344811513552895884163526286215320745813649722713621385038876499506404846472522395413541216629989302672527079228546597 * (348437734574203567341568 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G016082P05LogY * q11EdgeS003G016082P05LogP6) / ((1 : Rat) - (q11EdgeS003G016082P05LogY ^ 2))) = N3.frac (1275014976671215128887840839545534174632748506483289684117812820268108203722745849066197757921168271762955090267506884450211380806169370149) (1086149875174648221650093620923890173201619466062953231267018244569388122040354560886229095444019061346532879887370107631819849457261432711588699789328384) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1086149875174648221650093620923890173201619466062953231267018244569388122040354560886229095444019061346532879887370107631819849457261432711588699789328384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (543074937587324110825046810461945086600809733031476615633509122284694061020177280443114547722009530673266439943685053815909924728630716355794349894664192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (1275014976671215128887840839545534174632748506483289684117812820268108203722745849066197757921168271762955090267506884450211380806169370149 : Int) * (543074937587324110825046810461945086600809733031476615633509122284694061020177280443114547722009530673266439943685053815909924728630716355794349894664192 : Int) = (1275014976671215128887840839545534174632748506483289684117812820268108203722745849066197757921168271762955090267506884450211380806169370149 : Int) * 1 * 1086149875174648221650093620923890173201619466062953231267018244569388122040354560886229095444019061346532879887370107631819849457261432711588699789328384 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G016082P05LogY * q11EdgeS003G016082P05LogP6) / ((1 : Rat) - (q11EdgeS003G016082P05LogY ^ 2)))) = N3.frac (1275014976671215128887840839545534174632748506483289684117812820268108203722745849066197757921168271762955090267506884450211380806169370149) (543074937587324110825046810461945086600809733031476615633509122284694061020177280443114547722009530673266439943685053815909924728630716355794349894664192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS003G016082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G016082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS003G016082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G016082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1267609093973 : Int) * 274877906944 - (316902273493 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS003G016082P05LogUp - q11EdgeS003G016082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1267609093972 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (316902273493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1267609093972 : Int) = (1 : Int) * 1099511627776 * (316902273493 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G016082P05LogUp - q11EdgeS003G016082P05LogDown) / q11EdgeS003G016082P05LogDown) = N3.frac (1) (1267609093972) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (109101976792404302226169809378037850707320139228689374807774537686092095369729585288980216508151513945184169749039478916060981560455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (543074937587324110825046810461945086600809733031476615633509122284694061020177280443114547722009530673266439943685053815909924728630716355794349894664192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (19007622815556343878876638366168078031028340656101681547172819279964292135706204815509009170270333573564325398028976883556847365502075072452802246313246720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((15521547271865062302938593391849086520036326720598979544618016225321350913508483631864393990002486670000428447574011780566212763304 : Int) * 543074937587324110825046810461945086600809733031476615633509122284694061020177280443114547722009530673266439943685053815909924728630716355794349894664192 - (1275014976671215128887840839545534174632748506483289684117812820268108203722745849066197757921168271762955090267506884450211380806169370149 : Int) * 109101976792404302226169809378037850707320139228689374807774537686092095369729585288980216508151513945184169749039478916060981560455) * (19007622815556343878876638366168078031028340656101681547172819279964292135706204815509009170270333573564325398028976883556847365502075072452802246313246720 : Int) = (2704146384247491412861039706562614068202569382990259909932357057614784750681894620367251009976583051169274048342085164138727045803856651286933617324155121 : Int) * 109101976792404302226169809378037850707320139228689374807774537686092095369729585288980216508151513945184169749039478916060981560455 * 543074937587324110825046810461945086600809733031476615633509122284694061020177280443114547722009530673266439943685053815909924728630716355794349894664192 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G016082P05LogY * q11EdgeS003G016082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G016082P05LogY * q11EdgeS003G016082P05LogP6) / ((1 : Rat) - (q11EdgeS003G016082P05LogY ^ 2))))) = N3.frac (2704146384247491412861039706562614068202569382990259909932357057614784750681894620367251009976583051169274048342085164138727045803856651286933617324155121) (19007622815556343878876638366168078031028340656101681547172819279964292135706204815509009170270333573564325398028976883556847365502075072452802246313246720) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G016082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (19007622815556343878876638366168078031028340656101681547172819279964292135706204815509009170270333573564325398028976883556847365502075072452802246313246720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1812708169513353717696822964302833369353136125192802576749116828915051663942928773451710621859582288128311672022721947055515991735656268353729462272000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((2704146384247491412861039706562614068202569382990259909932357057614784750681894620367251009976583051169274048342085164138727045803856651286933617324155121 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 19007622815556343878876638366168078031028340656101681547172819279964292135706204815509009170270333573564325398028976883556847365502075072452802246313246720) * (1812708169513353717696822964302833369353136125192802576749116828915051663942928773451710621859582288128311672022721947055515991735656268353729462272000000000000000000000 : Int) = (1514361052322126440272614369602838325667058373123059711741463716232046882489648485696709784524018492273599731156685597020487910259936194371317853494071438651355093206049 : Int) * 19007622815556343878876638366168078031028340656101681547172819279964292135706204815509009170270333573564325398028976883556847365502075072452802246313246720 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G016082P05LogY * q11EdgeS003G016082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G016082P05LogY * q11EdgeS003G016082P05LogP6) / ((1 : Rat) - (q11EdgeS003G016082P05LogY ^ 2))))) + ((q11EdgeS003G016082P05LogK : Rat) * L2.lo)) = N3.frac (1514361052322126440272614369602838325667058373123059711741463716232046882489648485696709784524018492273599731156685597020487910259936194371317853494071438651355093206049) (1812708169513353717696822964302833369353136125192802576749116828915051663942928773451710621859582288128311672022721947055515991735656268353729462272000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (109101976792404302226169809378037850707320139228689374807774537686092095369729585288980216508151513945184169749039478916060981560455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (543074937587324110825046810461945086600809733031476615633509122284694061020177280443114547722009530673266439943685053815909924728630716355794349894664192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (19007622815556343878876638366168078031028340656101681547172819279964292135706204815509009170270333573564325398028976883556847365502075072452802246313246720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((15521547271865062302938593391849086520036326720598979544618016225321350913508483631864393990002486670000428447574011780566212763304 : Int) * 543074937587324110825046810461945086600809733031476615633509122284694061020177280443114547722009530673266439943685053815909924728630716355794349894664192 + (1275014976671215128887840839545534174632748506483289684117812820268108203722745849066197757921168271762955090267506884450211380806169370149 : Int) * 109101976792404302226169809378037850707320139228689374807774537686092095369729585288980216508151513945184169749039478916060981560455) * (19007622815556343878876638366168078031028340656101681547172819279964292135706204815509009170270333573564325398028976883556847365502075072452802246313246720 : Int) = (2704146384247580663909406691621636217061337570382484202327810887892672997579313387941511602186017685012328530121108570995045771285768166083590049180065551 : Int) * 109101976792404302226169809378037850707320139228689374807774537686092095369729585288980216508151513945184169749039478916060981560455 * 543074937587324110825046810461945086600809733031476615633509122284694061020177280443114547722009530673266439943685053815909924728630716355794349894664192 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G016082P05LogY * q11EdgeS003G016082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G016082P05LogY * q11EdgeS003G016082P05LogP6) / ((1 : Rat) - (q11EdgeS003G016082P05LogY ^ 2))))) = N3.frac (2704146384247580663909406691621636217061337570382484202327810887892672997579313387941511602186017685012328530121108570995045771285768166083590049180065551) (19007622815556343878876638366168078031028340656101681547172819279964292135706204815509009170270333573564325398028976883556847365502075072452802246313246720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (19007622815556343878876638366168078031028340656101681547172819279964292135706204815509009170270333573564325398028976883556847365502075072452802246313246720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1267609093972 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (19007622815556343878876638366168078031028340656101681547172819279964292135706204815509009170270333573564325398028976883556847365502075072452802246313246720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((2704146384247580663909406691621636217061337570382484202327810887892672997579313387941511602186017685012328530121108570995045771285768166083590049180065551 : Int) * 1267609093972 + (1 : Int) * 19007622815556343878876638366168078031028340656101681547172819279964292135706204815509009170270333573564325398028976883556847365502075072452802246313246720) * (19007622815556343878876638366168078031028340656101681547172819279964292135706204815509009170270333573564325398028976883556847365502075072452802246313246720 : Int) = (2704146384262575525421481170318311395513216823804502457233071288844419491208218509978538853295771692663320852354947097259654958145203796321792073880215311 : Int) * 19007622815556343878876638366168078031028340656101681547172819279964292135706204815509009170270333573564325398028976883556847365502075072452802246313246720 * 1267609093972 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G016082P05LogY * q11EdgeS003G016082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G016082P05LogY * q11EdgeS003G016082P05LogP6) / ((1 : Rat) - (q11EdgeS003G016082P05LogY ^ 2))))) + ((q11EdgeS003G016082P05LogUp - q11EdgeS003G016082P05LogDown) / q11EdgeS003G016082P05LogDown)) = N3.frac (2704146384262575525421481170318311395513216823804502457233071288844419491208218509978538853295771692663320852354947097259654958145203796321792073880215311) (19007622815556343878876638366168078031028340656101681547172819279964292135706204815509009170270333573564325398028976883556847365502075072452802246313246720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G016082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (19007622815556343878876638366168078031028340656101681547172819279964292135706204815509009170270333573564325398028976883556847365502075072452802246313246720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1812708169513353717696822964302833369353136125192802576749116828915051663942928773451710621859582288128311672022721947055515991735656268353729462272000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((2704146384262575525421481170318311395513216823804502457233071288844419491208218509978538853295771692663320852354947097259654958145203796321792073880215311 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 19007622815556343878876638366168078031028340656101681547172819279964292135706204815509009170270333573564325398028976883556847365502075072452802246313246720) * (1812708169513353717696822964302833369353136125192802576749116828915051663942928773451710621859582288128311672022721947055515991735656268353729462272000000000000000000000 : Int) = (1514361052323564973347894472005644957822431381772924921829406084919269975720229455401457188189074229417073910728136046648792605173740832463207740724139861452606771887071 : Int) * 19007622815556343878876638366168078031028340656101681547172819279964292135706204815509009170270333573564325398028976883556847365502075072452802246313246720 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G016082P05LogY * q11EdgeS003G016082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G016082P05LogY * q11EdgeS003G016082P05LogP6) / ((1 : Rat) - (q11EdgeS003G016082P05LogY ^ 2))))) + ((q11EdgeS003G016082P05LogUp - q11EdgeS003G016082P05LogDown) / q11EdgeS003G016082P05LogDown)) + ((q11EdgeS003G016082P05LogK : Rat) * L2.hi)) = N3.frac (1514361052323564973347894472005644957822431381772924921829406084919269975720229455401457188189074229417073910728136046648792605173740832463207740724139861452606771887071) (1812708169513353717696822964302833369353136125192802576749116828915051663942928773451710621859582288128311672022721947055515991735656268353729462272000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1812708169513353717696822964302833369353136125192802576749116828915051663942928773451710621859582288128311672022721947055515991735656268353729462272000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (918546963975 : Int) * 1812708169513353717696822964302833369353136125192802576749116828915051663942928773451710621859582288128311672022721947055515991735656268353729462272000000000000000000000 ≤ (1514361052322126440272614369602838325667058373123059711741463716232046882489648485696709784524018492273599731156685597020487910259936194371317853494071438651355093206049 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 106836435134703353717468174302755413401434024043921844639822007490395454703455650091206286526547976136172401606132845782800300610353123101871025981560679171134559617024 rfl
  have hInt114 : (1514361052322126440272614369602838325667058373123059711741463716232046882489648485696709784524018492273599731156685597020487910259936194371317853494071438651355093206049 : Int) * 1099511627776 < ((918546963975 : Int)+1) * 1812708169513353717696822964302833369353136125192802576749116828915051663942928773451710621859582288128311672022721947055515991735656268353729462272000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1705871734378650363979354790000077955951702101148880732109294821424656209239473123360504335333034311992139270416589101272715691125303145251858436290439320828865440382975 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G016082P05LogY * q11EdgeS003G016082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G016082P05LogY * q11EdgeS003G016082P05LogP6) / ((1 : Rat) - (q11EdgeS003G016082P05LogY ^ 2))))) + ((q11EdgeS003G016082P05LogK : Rat) * L2.lo))) = N3.frac (918546963975) 1099511627776 := root129_rdn_cert (918546963975 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1812708169513353717696822964302833369353136125192802576749116828915051663942928773451710621859582288128311672022721947055515991735656268353729462272000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((918546963976 : Int)-1) * 1812708169513353717696822964302833369353136125192802576749116828915051663942928773451710621859582288128311672022721947055515991735656268353729462272000000000000000000000 < (1514361052323564973347894472005644957822431381772924921829406084919269975720229455401457188189074229417073910728136046648792605173740832463207740724139861452606771887071 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1688520278345543893771357126425395498469259210829651750405617458704283956938815568766388122915427612567782369750522113763205942282777695587478392042787635994150458884095 rfl
  have hInt118 : (1514361052323564973347894472005644957822431381772924921829406084919269975720229455401457188189074229417073910728136046648792605173740832463207740724139861452606771887071 : Int) * 1099511627776 ≤ (918546963976 : Int) * 1812708169513353717696822964302833369353136125192802576749116828915051663942928773451710621859582288128311672022721947055515991735656268353729462272000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 124187891167809823925465837877437870883876914363150826343499370210767707004113204685322498944154675560529302272199833292310049452878572766251070229212364005849541115904 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G016082P05LogY * q11EdgeS003G016082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G016082P05LogY * q11EdgeS003G016082P05LogP6) / ((1 : Rat) - (q11EdgeS003G016082P05LogY ^ 2))))) + ((q11EdgeS003G016082P05LogUp - q11EdgeS003G016082P05LogDown) / q11EdgeS003G016082P05LogDown)) + ((q11EdgeS003G016082P05LogK : Rat) * L2.hi))) = N3.frac (918546963976) 1099511627776 := root129_rup_cert (918546963976 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G016082P05LogPositive.lo = N3.frac (918546963975) (1099511627776) := rfl
  have hBridge121 : q11EdgeS003G016082P05LogPositive.hi = N3.frac (114818370497) (137438953472) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (918546963975 : Int) * 1099511627776 = (918546963975 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G016082P05LogY * q11EdgeS003G016082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G016082P05LogY * q11EdgeS003G016082P05LogP6) / ((1 : Rat) - (q11EdgeS003G016082P05LogY ^ 2))))) + ((q11EdgeS003G016082P05LogK : Rat) * L2.lo))) = q11EdgeS003G016082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (918546963976 : Int) * 137438953472 = (114818370497 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G016082P05LogY * q11EdgeS003G016082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G016082P05LogY * q11EdgeS003G016082P05LogP6) / ((1 : Rat) - (q11EdgeS003G016082P05LogY ^ 2))))) + ((q11EdgeS003G016082P05LogUp - q11EdgeS003G016082P05LogDown) / q11EdgeS003G016082P05LogDown)) + ((q11EdgeS003G016082P05LogK : Rat) * L2.hi))) = q11EdgeS003G016082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G016082P05LogValue : QI := ⟨((918546963975 : Rat) / 1099511627776), ((114818370497 : Rat) / 137438953472)⟩
theorem q11EdgeS003G016082P05LogValue_exact : logI q11EdgeS003G016082P05LogArgument = q11EdgeS003G016082P05LogValue := by
  refine q11LogI082_exact q11EdgeS003G016082P05LogArgument q11EdgeS003G016082P05LogK q11EdgeS003G016082P05LogPositive q11EdgeS003G016082P05LogValue q11EdgeS003G016082P05LogK_exact q11EdgeS003G016082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G016082P05LogArgument = N3.frac (3628942530854134763728295712551498401049) (1573854482496917099025412333114506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1573854482496917099025412333114506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1573854482496917099025412333114506249999 rfl
  have hInt7 : (0 : Int) * 1573854482496917099025412333114506250000 < (3628942530854134763728295712551498401049 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3628942530854134763728295712551498401048 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G016082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G016082P05LogPositive.lo = N3.frac (918546963975) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G016082P05LogPositive.hi = N3.frac (114818370497) (137438953472) := rfl
  have hBridge11 : q11EdgeS003G016082P05LogValue.lo = N3.frac (918546963975) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G016082P05LogValue.hi = N3.frac (114818370497) (137438953472) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (918546963975 : Int) * 1099511627776 = (918546963975 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G016082P05LogPositive.lo = q11EdgeS003G016082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (114818370497 : Int) * 137438953472 = (114818370497 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS003G016082P05LogPositive.hi = q11EdgeS003G016082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G016082P05AtanMagnitude : Rat := ((59195622384242202757 : Rat) / 11172323903125000000)
def q11EdgeS003G016082P05AtanReduced : Rat := ((11172323903125000000 : Rat) / 59195622384242202757)
def q11EdgeS003G016082P05AtanRatio : Rat := ((-853313339514247221 : Rat) / 14585577261181988884)
def q11EdgeS003G016082P05AtanDown : Rat := ((-64325732341 : Rat) / 1099511627776)
def q11EdgeS003G016082P05AtanUp : Rat := ((-16081433085 : Rat) / 274877906944)
def q11EdgeS003G016082P05AtanIndex : Nat := 1
theorem q11EdgeS003G016082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G016082P05AtanArgument = q11EdgeS003G016082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS003G016082P05AtanArgument = N3.frac (59195622384242202757) (11172323903125000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (11172323903125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11172323903124999999 rfl
  have hInt5 : (0 : Int) * 11172323903125000000 ≤ (59195622384242202757 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59195622384242202757 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G016082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G016082P05AtanMagnitude = N3.frac (59195622384242202757) (11172323903125000000) := rfl
  have hInt8 : (11172323903125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (11172323903125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (59195622384242202757 : Int) * 11172323903125000000 = (59195622384242202757 : Int) * 11172323903125000000 := rfl
  have hBridge11 : q11EdgeS003G016082P05AtanArgument = q11EdgeS003G016082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G016082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS003G016082P05AtanMagnitude = q11EdgeS003G016082P05AtanReduced := by
  have hBridge1 : q11EdgeS003G016082P05AtanMagnitude = N3.frac (59195622384242202757) (11172323903125000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (11172323903125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11172323903124999999 rfl
  have hInt5 : (1 : Int) * 11172323903125000000 < (59195622384242202757 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48023298481117202756 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G016082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (11172323903125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (59195622384242202757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (59195622384242202757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 11172323903125000000 * (59195622384242202757 : Int) = (11172323903125000000 : Int) * 1 * (59195622384242202757 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G016082P05AtanMagnitude) = N3.frac (11172323903125000000) (59195622384242202757) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G016082P05AtanReduced = N3.frac (11172323903125000000) (59195622384242202757) := rfl
  have hInt14 : (59195622384242202757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (59195622384242202757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11172323903125000000 : Int) * 59195622384242202757 = (11172323903125000000 : Int) * 59195622384242202757 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G016082P05AtanMagnitude) = q11EdgeS003G016082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G016082P05AtanIndex_exact : atIdx q11EdgeS003G016082P05AtanReduced = q11EdgeS003G016082P05AtanIndex := by
  have hBridge1 : q11EdgeS003G016082P05AtanReduced = N3.frac (11172323903125000000) (59195622384242202757) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (59195622384242202757 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 59195622384242202756 rfl
  have hInt12 : (1 : Int) * 59195622384242202757 ≤ (11172323903125000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30182968840757797243 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G016082P05AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (59195622384242202757 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 59195622384242202756 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (11172323903125000000 : Int) * 8 < (3 : Int) * 59195622384242202757 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 88208275927726608270 rfl
  have hBridge25 : q11EdgeS003G016082P05AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G016082P05AtanIndex]
theorem q11EdgeS003G016082P05AtanRatio_exact : (q11EdgeS003G016082P05AtanReduced - (q11EdgeS003G016082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS003G016082P05AtanReduced * ((q11EdgeS003G016082P05AtanIndex : Rat) / 4)) = q11EdgeS003G016082P05AtanRatio := by
  have hBridge1 : q11EdgeS003G016082P05AtanReduced = N3.frac (11172323903125000000) (59195622384242202757) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G016082P05AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G016082P05AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G016082P05AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G016082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (59195622384242202757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (236782489536968811028 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((11172323903125000000 : Int) * 4 - (1 : Int) * 59195622384242202757) * (236782489536968811028 : Int) = (-14506326771742202757 : Int) * 59195622384242202757 * 4 := rfl
  have hBridge16 : (q11EdgeS003G016082P05AtanReduced - ((q11EdgeS003G016082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (-14506326771742202757) (236782489536968811028) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (59195622384242202757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (59195622384242202757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11172323903125000000 : Int) * (1 : Int) * (59195622384242202757 : Int) = (2793080975781250000 : Int) * 59195622384242202757 * 4 := rfl
  have hBridge22 : (q11EdgeS003G016082P05AtanReduced * ((q11EdgeS003G016082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (2793080975781250000) (59195622384242202757) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (59195622384242202757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (59195622384242202757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 59195622384242202757 + (2793080975781250000 : Int) * 1) * (59195622384242202757 : Int) = (61988703360023452757 : Int) * 1 * 59195622384242202757 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G016082P05AtanReduced * ((q11EdgeS003G016082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (61988703360023452757) (59195622384242202757) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (236782489536968811028 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (59195622384242202757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14585577261181988884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (61988703360023452757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-14506326771742202757 : Int) * 59195622384242202757 * (14585577261181988884 : Int) = (-853313339514247221 : Int) * 236782489536968811028 * (61988703360023452757 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G016082P05AtanReduced - ((q11EdgeS003G016082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G016082P05AtanReduced * ((q11EdgeS003G016082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-853313339514247221) (14585577261181988884) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G016082P05AtanRatio = N3.frac (-853313339514247221) (14585577261181988884) := rfl
  have hInt35 : (14585577261181988884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (14585577261181988884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-853313339514247221 : Int) * 14585577261181988884 = (-853313339514247221 : Int) * 14585577261181988884 := rfl
  have hBridge38 : ((q11EdgeS003G016082P05AtanReduced - ((q11EdgeS003G016082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G016082P05AtanReduced * ((q11EdgeS003G016082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G016082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G016082P05AtanDown_exact : rdn q11EdgeS003G016082P05AtanRatio = q11EdgeS003G016082P05AtanDown := by
  have hBridge1 : q11EdgeS003G016082P05AtanRatio = N3.frac (-853313339514247221) (14585577261181988884) := rfl
  have hInt2 : 0 < (14585577261181988884 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-64325732341 : Int) * 14585577261181988884 ≤ (-853313339514247221 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9483963137226886948 rfl
  have hInt4 : (-853313339514247221 : Int) * 1099511627776 < ((-64325732341 : Int)+1) * 14585577261181988884 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5101614123955101935 rfl
  have hBridge5 : (rdn q11EdgeS003G016082P05AtanRatio) = N3.frac (-64325732341) 1099511627776 := root129_rdn_cert (-64325732341 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G016082P05AtanDown = N3.frac (-64325732341) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-64325732341 : Int) * 1099511627776 = (-64325732341 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G016082P05AtanRatio) = q11EdgeS003G016082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G016082P05AtanUp_exact : rup q11EdgeS003G016082P05AtanRatio = q11EdgeS003G016082P05AtanUp := by
  have hBridge1 : q11EdgeS003G016082P05AtanRatio = N3.frac (-853313339514247221) (14585577261181988884) := rfl
  have hInt2 : 0 < (14585577261181988884 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-64325732340 : Int)-1) * 14585577261181988884 < (-853313339514247221 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9483963137226886947 rfl
  have hInt4 : (-853313339514247221 : Int) * 1099511627776 ≤ (-64325732340 : Int) * 14585577261181988884 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5101614123955101936 rfl
  have hBridge5 : (rup q11EdgeS003G016082P05AtanRatio) = N3.frac (-64325732340) 1099511627776 := root129_rup_cert (-64325732340 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G016082P05AtanUp = N3.frac (-16081433085) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-64325732340 : Int) * 274877906944 = (-16081433085 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G016082P05AtanRatio) = q11EdgeS003G016082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G016082P05AtanH0 : Rat := ((8937308519035288419450711906768795874892450653963181263817626429772571607584993676047708397877109439684030319128660441543933 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS003G016082P05AtanH1 : Rat := ((2462010954324152164076963644402639601478516133586043971795438510428700091520188381406428604119494747 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS003G016082P05AtanH2 : Rat := ((1221439498877731508847875445966457485808491517908931482695416357649126532493 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G016082P05AtanH3 : Rat := ((144304564177212316145132273568972678595399301559055 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G016082P05AtanH4 : Rat := ((13260943817190067161705407 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G016082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G016082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G016082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G016082P05AtanP1 : Rat := ((4137799841205973340281 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G016082P05AtanP2 : Rat := ((17121387525884178190372346407548512617158961 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G016082P05AtanP3 : Rat := ((70844874585829485279490173225750758811761240393834705553521408041 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G016082P05AtanP4 : Rat := ((293141910811502340502818104846689456756958205908000879212208657443588826917247142599521 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G016082P05AtanP5 : Rat := ((1212962552006649984049888738715767845694352742862707285892121117703328747496764231814478078406587069840605401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G016082P05AtanP6 : Rat := ((5018996255081908483416858035665365691766698063436625310619666405847531790196413971730995080394714570245167880409674969691219457681 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G016082P05AtanH6_exact : hsum (-q11EdgeS003G016082P05AtanDown ^ 2) 6 0 = q11EdgeS003G016082P05AtanH6 := by
  have hBridge1 : q11EdgeS003G016082P05AtanDown = N3.frac (-64325732341) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-64325732341 : Int) * (-64325732341 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4137799841205973340281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G016082P05AtanDown * q11EdgeS003G016082P05AtanDown) = N3.frac (4137799841205973340281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P05AtanDown ^ 2) = (q11EdgeS003G016082P05AtanDown * q11EdgeS003G016082P05AtanDown) := pow_two q11EdgeS003G016082P05AtanDown
  have hBridge8 : (q11EdgeS003G016082P05AtanDown ^ 2) = N3.frac (4137799841205973340281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G016082P05AtanDown ^ 2)) = N3.frac (-4137799841205973340281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4137799841205973340281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G016082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G016082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G016082P05AtanH5_exact : hsum (-q11EdgeS003G016082P05AtanDown ^ 2) 5 1 = q11EdgeS003G016082P05AtanH5 := by
  have hBridge1 : q11EdgeS003G016082P05AtanDown = N3.frac (-64325732341) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-64325732341 : Int) * (-64325732341 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4137799841205973340281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G016082P05AtanDown * q11EdgeS003G016082P05AtanDown) = N3.frac (4137799841205973340281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P05AtanDown ^ 2) = (q11EdgeS003G016082P05AtanDown * q11EdgeS003G016082P05AtanDown) := pow_two q11EdgeS003G016082P05AtanDown
  have hBridge8 : (q11EdgeS003G016082P05AtanDown ^ 2) = N3.frac (4137799841205973340281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G016082P05AtanDown ^ 2)) = N3.frac (-4137799841205973340281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4137799841205973340281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G016082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G016082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4137799841205973340281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G016082P05AtanDown ^ 2)) * q11EdgeS003G016082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G016082P05AtanDown ^ 2)) * q11EdgeS003G016082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G016082P05AtanDown ^ 2)) * q11EdgeS003G016082P05AtanH6)) = q11EdgeS003G016082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G016082P05AtanDown ^ 2) 5 0 q11EdgeS003G016082P05AtanH6 q11EdgeS003G016082P05AtanH5 q11EdgeS003G016082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_39c7359db1b60ca2 : q11EdgeS003G016082P05AtanH4 = N3.frac (13260943817190067161705407) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G016082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082P05AtanH4_exact : hsum (-q11EdgeS003G016082P05AtanDown ^ 2) 4 2 = q11EdgeS003G016082P05AtanH4 := by
  have hBridge1 : q11EdgeS003G016082P05AtanDown = N3.frac (-64325732341) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-64325732341 : Int) * (-64325732341 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4137799841205973340281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G016082P05AtanDown * q11EdgeS003G016082P05AtanDown) = N3.frac (4137799841205973340281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P05AtanDown ^ 2) = (q11EdgeS003G016082P05AtanDown * q11EdgeS003G016082P05AtanDown) := pow_two q11EdgeS003G016082P05AtanDown
  have hBridge8 : (q11EdgeS003G016082P05AtanDown ^ 2) = N3.frac (4137799841205973340281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G016082P05AtanDown ^ 2)) = N3.frac (-4137799841205973340281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4137799841205973340281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G016082P05AtanH4 = N3.frac (13260943817190067161705407) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_39c7359db1b60ca2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G016082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4137799841205973340281 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-4137799841205973340281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G016082P05AtanDown ^ 2)) * q11EdgeS003G016082P05AtanH5) = N3.frac (-4137799841205973340281) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-4137799841205973340281 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13260943817190067161705407 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G016082P05AtanDown ^ 2)) * q11EdgeS003G016082P05AtanH5)) = N3.frac (13260943817190067161705407) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13260943817190067161705407 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13260943817190067161705407 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G016082P05AtanDown ^ 2)) * q11EdgeS003G016082P05AtanH5)) = q11EdgeS003G016082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G016082P05AtanDown ^ 2) 4 1 q11EdgeS003G016082P05AtanH5 q11EdgeS003G016082P05AtanH4 q11EdgeS003G016082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_40bbb2f11c866ead : q11EdgeS003G016082P05AtanH3 = N3.frac (144304564177212316145132273568972678595399301559055) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G016082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082P05AtanH3_exact : hsum (-q11EdgeS003G016082P05AtanDown ^ 2) 3 3 = q11EdgeS003G016082P05AtanH3 := by
  have hBridge1 : q11EdgeS003G016082P05AtanDown = N3.frac (-64325732341) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-64325732341 : Int) * (-64325732341 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4137799841205973340281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G016082P05AtanDown * q11EdgeS003G016082P05AtanDown) = N3.frac (4137799841205973340281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P05AtanDown ^ 2) = (q11EdgeS003G016082P05AtanDown * q11EdgeS003G016082P05AtanDown) := pow_two q11EdgeS003G016082P05AtanDown
  have hBridge8 : (q11EdgeS003G016082P05AtanDown ^ 2) = N3.frac (4137799841205973340281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G016082P05AtanDown ^ 2)) = N3.frac (-4137799841205973340281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4137799841205973340281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G016082P05AtanH3 = N3.frac (144304564177212316145132273568972678595399301559055) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_40bbb2f11c866ead
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G016082P05AtanH4 = N3.frac (13260943817190067161705407) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_39c7359db1b60ca2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4137799841205973340281 : Int) * (13260943817190067161705407 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-54871131221010393861789267134191478648288599367 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G016082P05AtanDown ^ 2)) * q11EdgeS003G016082P05AtanH4) = N3.frac (-54871131221010393861789267134191478648288599367) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-54871131221010393861789267134191478648288599367 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144304564177212316145132273568972678595399301559055 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G016082P05AtanDown ^ 2)) * q11EdgeS003G016082P05AtanH4)) = N3.frac (144304564177212316145132273568972678595399301559055) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144304564177212316145132273568972678595399301559055 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144304564177212316145132273568972678595399301559055 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G016082P05AtanDown ^ 2)) * q11EdgeS003G016082P05AtanH4)) = q11EdgeS003G016082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G016082P05AtanDown ^ 2) 3 2 q11EdgeS003G016082P05AtanH4 q11EdgeS003G016082P05AtanH3 q11EdgeS003G016082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_6de3826e57d26179 : q11EdgeS003G016082P05AtanH2 = N3.frac (1221439498877731508847875445966457485808491517908931482695416357649126532493) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G016082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082P05AtanH2_exact : hsum (-q11EdgeS003G016082P05AtanDown ^ 2) 2 4 = q11EdgeS003G016082P05AtanH2 := by
  have hBridge1 : q11EdgeS003G016082P05AtanDown = N3.frac (-64325732341) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-64325732341 : Int) * (-64325732341 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4137799841205973340281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G016082P05AtanDown * q11EdgeS003G016082P05AtanDown) = N3.frac (4137799841205973340281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P05AtanDown ^ 2) = (q11EdgeS003G016082P05AtanDown * q11EdgeS003G016082P05AtanDown) := pow_two q11EdgeS003G016082P05AtanDown
  have hBridge8 : (q11EdgeS003G016082P05AtanDown ^ 2) = N3.frac (4137799841205973340281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G016082P05AtanDown ^ 2)) = N3.frac (-4137799841205973340281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4137799841205973340281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G016082P05AtanH2 = N3.frac (1221439498877731508847875445966457485808491517908931482695416357649126532493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6de3826e57d26179
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G016082P05AtanH3 = N3.frac (144304564177212316145132273568972678595399301559055) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_40bbb2f11c866ead
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-4137799841205973340281 : Int) * (144304564177212316145132273568972678595399301559055 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-597103402737766310669944409677009131990964525174491056571347969331794455 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G016082P05AtanDown ^ 2)) * q11EdgeS003G016082P05AtanH3) = N3.frac (-597103402737766310669944409677009131990964525174491056571347969331794455) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-597103402737766310669944409677009131990964525174491056571347969331794455 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1221439498877731508847875445966457485808491517908931482695416357649126532493 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G016082P05AtanDown ^ 2)) * q11EdgeS003G016082P05AtanH3)) = N3.frac (1221439498877731508847875445966457485808491517908931482695416357649126532493) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1221439498877731508847875445966457485808491517908931482695416357649126532493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1221439498877731508847875445966457485808491517908931482695416357649126532493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G016082P05AtanDown ^ 2)) * q11EdgeS003G016082P05AtanH3)) = q11EdgeS003G016082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G016082P05AtanDown ^ 2) 2 3 q11EdgeS003G016082P05AtanH3 q11EdgeS003G016082P05AtanH2 q11EdgeS003G016082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ae69004b677641d8 : q11EdgeS003G016082P05AtanH1 = N3.frac (2462010954324152164076963644402639601478516133586043971795438510428700091520188381406428604119494747) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G016082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082P05AtanH1_exact : hsum (-q11EdgeS003G016082P05AtanDown ^ 2) 1 5 = q11EdgeS003G016082P05AtanH1 := by
  have hBridge1 : q11EdgeS003G016082P05AtanDown = N3.frac (-64325732341) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-64325732341 : Int) * (-64325732341 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4137799841205973340281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G016082P05AtanDown * q11EdgeS003G016082P05AtanDown) = N3.frac (4137799841205973340281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P05AtanDown ^ 2) = (q11EdgeS003G016082P05AtanDown * q11EdgeS003G016082P05AtanDown) := pow_two q11EdgeS003G016082P05AtanDown
  have hBridge8 : (q11EdgeS003G016082P05AtanDown ^ 2) = N3.frac (4137799841205973340281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G016082P05AtanDown ^ 2)) = N3.frac (-4137799841205973340281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4137799841205973340281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G016082P05AtanH1 = N3.frac (2462010954324152164076963644402639601478516133586043971795438510428700091520188381406428604119494747) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ae69004b677641d8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G016082P05AtanH2 = N3.frac (1221439498877731508847875445966457485808491517908931482695416357649126532493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6de3826e57d26179
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4137799841205973340281 : Int) * (1221439498877731508847875445966457485808491517908931482695416357649126532493 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-5054072164498981089286426223193090887607589735889977493394546605963691756451453870092606292250533 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G016082P05AtanDown ^ 2)) * q11EdgeS003G016082P05AtanH2) = N3.frac (-5054072164498981089286426223193090887607589735889977493394546605963691756451453870092606292250533) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-5054072164498981089286426223193090887607589735889977493394546605963691756451453870092606292250533 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2462010954324152164076963644402639601478516133586043971795438510428700091520188381406428604119494747 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G016082P05AtanDown ^ 2)) * q11EdgeS003G016082P05AtanH2)) = N3.frac (2462010954324152164076963644402639601478516133586043971795438510428700091520188381406428604119494747) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2462010954324152164076963644402639601478516133586043971795438510428700091520188381406428604119494747 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2462010954324152164076963644402639601478516133586043971795438510428700091520188381406428604119494747 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G016082P05AtanDown ^ 2)) * q11EdgeS003G016082P05AtanH2)) = q11EdgeS003G016082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G016082P05AtanDown ^ 2) 1 4 q11EdgeS003G016082P05AtanH2 q11EdgeS003G016082P05AtanH1 q11EdgeS003G016082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ebb90a534891f95d : q11EdgeS003G016082P05AtanH0 = N3.frac (8937308519035288419450711906768795874892450653963181263817626429772571607584993676047708397877109439684030319128660441543933) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G016082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082P05AtanH0_exact : hsum (-q11EdgeS003G016082P05AtanDown ^ 2) 0 6 = q11EdgeS003G016082P05AtanH0 := by
  have hBridge1 : q11EdgeS003G016082P05AtanDown = N3.frac (-64325732341) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-64325732341 : Int) * (-64325732341 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4137799841205973340281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G016082P05AtanDown * q11EdgeS003G016082P05AtanDown) = N3.frac (4137799841205973340281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P05AtanDown ^ 2) = (q11EdgeS003G016082P05AtanDown * q11EdgeS003G016082P05AtanDown) := pow_two q11EdgeS003G016082P05AtanDown
  have hBridge8 : (q11EdgeS003G016082P05AtanDown ^ 2) = N3.frac (4137799841205973340281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G016082P05AtanDown ^ 2)) = N3.frac (-4137799841205973340281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4137799841205973340281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G016082P05AtanH0 = N3.frac (8937308519035288419450711906768795874892450653963181263817626429772571607584993676047708397877109439684030319128660441543933) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ebb90a534891f95d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G016082P05AtanH1 = N3.frac (2462010954324152164076963644402639601478516133586043971795438510428700091520188381406428604119494747) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ae69004b677641d8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4137799841205973340281 : Int) * (2462010954324152164076963644402639601478516133586043971795438510428700091520188381406428604119494747 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-10187308535849843707048024221640269659979918190078208140608240640772402703361063344012751238568146241374171756909623003907 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G016082P05AtanDown ^ 2)) * q11EdgeS003G016082P05AtanH1) = N3.frac (-10187308535849843707048024221640269659979918190078208140608240640772402703361063344012751238568146241374171756909623003907) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-10187308535849843707048024221640269659979918190078208140608240640772402703361063344012751238568146241374171756909623003907 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8937308519035288419450711906768795874892450653963181263817626429772571607584993676047708397877109439684030319128660441543933 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G016082P05AtanDown ^ 2)) * q11EdgeS003G016082P05AtanH1)) = N3.frac (8937308519035288419450711906768795874892450653963181263817626429772571607584993676047708397877109439684030319128660441543933) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8937308519035288419450711906768795874892450653963181263817626429772571607584993676047708397877109439684030319128660441543933 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8937308519035288419450711906768795874892450653963181263817626429772571607584993676047708397877109439684030319128660441543933 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G016082P05AtanDown ^ 2)) * q11EdgeS003G016082P05AtanH1)) = q11EdgeS003G016082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G016082P05AtanDown ^ 2) 0 5 q11EdgeS003G016082P05AtanH1 q11EdgeS003G016082P05AtanH0 q11EdgeS003G016082P05AtanH1_exact hBridge33
theorem q11EdgeS003G016082P05AtanP0_exact : (q11EdgeS003G016082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G016082P05AtanP0 := by
  have hBridge1 : q11EdgeS003G016082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G016082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f2097e49e2d63ba5 : q11EdgeS003G016082P05AtanP1 = N3.frac (4137799841205973340281) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G016082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082P05AtanP1_exact : (q11EdgeS003G016082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G016082P05AtanP1 := by
  have hBridge1 : q11EdgeS003G016082P05AtanP1 = N3.frac (4137799841205973340281) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f2097e49e2d63ba5
  have hBridge2 : q11EdgeS003G016082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G016082P05AtanDown = N3.frac (-64325732341) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-64325732341 : Int) * (-64325732341 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4137799841205973340281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G016082P05AtanDown * q11EdgeS003G016082P05AtanDown) = N3.frac (4137799841205973340281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082P05AtanDown ^ 2) = (q11EdgeS003G016082P05AtanDown * q11EdgeS003G016082P05AtanDown) := pow_two q11EdgeS003G016082P05AtanDown
  have hBridge10 : (q11EdgeS003G016082P05AtanDown ^ 2) = N3.frac (4137799841205973340281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4137799841205973340281 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4137799841205973340281 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G016082P05AtanP0 * (q11EdgeS003G016082P05AtanDown ^ 2)) = N3.frac (4137799841205973340281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4137799841205973340281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (4137799841205973340281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G016082P05AtanP0 * (q11EdgeS003G016082P05AtanDown ^ 2)) = q11EdgeS003G016082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082P05AtanDown ^ 2) 0 q11EdgeS003G016082P05AtanP0 q11EdgeS003G016082P05AtanP1 q11EdgeS003G016082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ccbf7810693f8ed2 : q11EdgeS003G016082P05AtanP2 = N3.frac (17121387525884178190372346407548512617158961) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G016082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082P05AtanP2_exact : (q11EdgeS003G016082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G016082P05AtanP2 := by
  have hBridge1 : q11EdgeS003G016082P05AtanP2 = N3.frac (17121387525884178190372346407548512617158961) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ccbf7810693f8ed2
  have hBridge2 : q11EdgeS003G016082P05AtanP1 = N3.frac (4137799841205973340281) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f2097e49e2d63ba5
  have hBridge3 : q11EdgeS003G016082P05AtanDown = N3.frac (-64325732341) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-64325732341 : Int) * (-64325732341 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4137799841205973340281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G016082P05AtanDown * q11EdgeS003G016082P05AtanDown) = N3.frac (4137799841205973340281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082P05AtanDown ^ 2) = (q11EdgeS003G016082P05AtanDown * q11EdgeS003G016082P05AtanDown) := pow_two q11EdgeS003G016082P05AtanDown
  have hBridge10 : (q11EdgeS003G016082P05AtanDown ^ 2) = N3.frac (4137799841205973340281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4137799841205973340281 : Int) * (4137799841205973340281 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (17121387525884178190372346407548512617158961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G016082P05AtanP1 * (q11EdgeS003G016082P05AtanDown ^ 2)) = N3.frac (17121387525884178190372346407548512617158961) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17121387525884178190372346407548512617158961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (17121387525884178190372346407548512617158961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G016082P05AtanP1 * (q11EdgeS003G016082P05AtanDown ^ 2)) = q11EdgeS003G016082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082P05AtanDown ^ 2) 1 q11EdgeS003G016082P05AtanP1 q11EdgeS003G016082P05AtanP2 q11EdgeS003G016082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_da994a619652d84e : q11EdgeS003G016082P05AtanP3 = N3.frac (70844874585829485279490173225750758811761240393834705553521408041) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G016082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082P05AtanP3_exact : (q11EdgeS003G016082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G016082P05AtanP3 := by
  have hBridge1 : q11EdgeS003G016082P05AtanP3 = N3.frac (70844874585829485279490173225750758811761240393834705553521408041) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_da994a619652d84e
  have hBridge2 : q11EdgeS003G016082P05AtanP2 = N3.frac (17121387525884178190372346407548512617158961) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ccbf7810693f8ed2
  have hBridge3 : q11EdgeS003G016082P05AtanDown = N3.frac (-64325732341) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-64325732341 : Int) * (-64325732341 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4137799841205973340281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G016082P05AtanDown * q11EdgeS003G016082P05AtanDown) = N3.frac (4137799841205973340281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082P05AtanDown ^ 2) = (q11EdgeS003G016082P05AtanDown * q11EdgeS003G016082P05AtanDown) := pow_two q11EdgeS003G016082P05AtanDown
  have hBridge10 : (q11EdgeS003G016082P05AtanDown ^ 2) = N3.frac (4137799841205973340281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17121387525884178190372346407548512617158961 : Int) * (4137799841205973340281 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (70844874585829485279490173225750758811761240393834705553521408041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G016082P05AtanP2 * (q11EdgeS003G016082P05AtanDown ^ 2)) = N3.frac (70844874585829485279490173225750758811761240393834705553521408041) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (70844874585829485279490173225750758811761240393834705553521408041 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (70844874585829485279490173225750758811761240393834705553521408041 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G016082P05AtanP2 * (q11EdgeS003G016082P05AtanDown ^ 2)) = q11EdgeS003G016082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082P05AtanDown ^ 2) 2 q11EdgeS003G016082P05AtanP2 q11EdgeS003G016082P05AtanP3 q11EdgeS003G016082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_10df6a8ef59f0f3c : q11EdgeS003G016082P05AtanP4 = N3.frac (293141910811502340502818104846689456756958205908000879212208657443588826917247142599521) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G016082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082P05AtanP4_exact : (q11EdgeS003G016082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G016082P05AtanP4 := by
  have hBridge1 : q11EdgeS003G016082P05AtanP4 = N3.frac (293141910811502340502818104846689456756958205908000879212208657443588826917247142599521) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_10df6a8ef59f0f3c
  have hBridge2 : q11EdgeS003G016082P05AtanP3 = N3.frac (70844874585829485279490173225750758811761240393834705553521408041) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_da994a619652d84e
  have hBridge3 : q11EdgeS003G016082P05AtanDown = N3.frac (-64325732341) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-64325732341 : Int) * (-64325732341 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4137799841205973340281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G016082P05AtanDown * q11EdgeS003G016082P05AtanDown) = N3.frac (4137799841205973340281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082P05AtanDown ^ 2) = (q11EdgeS003G016082P05AtanDown * q11EdgeS003G016082P05AtanDown) := pow_two q11EdgeS003G016082P05AtanDown
  have hBridge10 : (q11EdgeS003G016082P05AtanDown ^ 2) = N3.frac (4137799841205973340281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (70844874585829485279490173225750758811761240393834705553521408041 : Int) * (4137799841205973340281 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (293141910811502340502818104846689456756958205908000879212208657443588826917247142599521 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G016082P05AtanP3 * (q11EdgeS003G016082P05AtanDown ^ 2)) = N3.frac (293141910811502340502818104846689456756958205908000879212208657443588826917247142599521) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (293141910811502340502818104846689456756958205908000879212208657443588826917247142599521 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (293141910811502340502818104846689456756958205908000879212208657443588826917247142599521 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G016082P05AtanP3 * (q11EdgeS003G016082P05AtanDown ^ 2)) = q11EdgeS003G016082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082P05AtanDown ^ 2) 3 q11EdgeS003G016082P05AtanP3 q11EdgeS003G016082P05AtanP4 q11EdgeS003G016082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_3f571652b536e3ce : q11EdgeS003G016082P05AtanP5 = N3.frac (1212962552006649984049888738715767845694352742862707285892121117703328747496764231814478078406587069840605401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G016082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082P05AtanP5_exact : (q11EdgeS003G016082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G016082P05AtanP5 := by
  have hBridge1 : q11EdgeS003G016082P05AtanP5 = N3.frac (1212962552006649984049888738715767845694352742862707285892121117703328747496764231814478078406587069840605401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3f571652b536e3ce
  have hBridge2 : q11EdgeS003G016082P05AtanP4 = N3.frac (293141910811502340502818104846689456756958205908000879212208657443588826917247142599521) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_10df6a8ef59f0f3c
  have hBridge3 : q11EdgeS003G016082P05AtanDown = N3.frac (-64325732341) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-64325732341 : Int) * (-64325732341 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4137799841205973340281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G016082P05AtanDown * q11EdgeS003G016082P05AtanDown) = N3.frac (4137799841205973340281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082P05AtanDown ^ 2) = (q11EdgeS003G016082P05AtanDown * q11EdgeS003G016082P05AtanDown) := pow_two q11EdgeS003G016082P05AtanDown
  have hBridge10 : (q11EdgeS003G016082P05AtanDown ^ 2) = N3.frac (4137799841205973340281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (293141910811502340502818104846689456756958205908000879212208657443588826917247142599521 : Int) * (4137799841205973340281 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1212962552006649984049888738715767845694352742862707285892121117703328747496764231814478078406587069840605401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G016082P05AtanP4 * (q11EdgeS003G016082P05AtanDown ^ 2)) = N3.frac (1212962552006649984049888738715767845694352742862707285892121117703328747496764231814478078406587069840605401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1212962552006649984049888738715767845694352742862707285892121117703328747496764231814478078406587069840605401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1212962552006649984049888738715767845694352742862707285892121117703328747496764231814478078406587069840605401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G016082P05AtanP4 * (q11EdgeS003G016082P05AtanDown ^ 2)) = q11EdgeS003G016082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082P05AtanDown ^ 2) 4 q11EdgeS003G016082P05AtanP4 q11EdgeS003G016082P05AtanP5 q11EdgeS003G016082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_67c1106b4134600e : q11EdgeS003G016082P05AtanP6 = N3.frac (5018996255081908483416858035665365691766698063436625310619666405847531790196413971730995080394714570245167880409674969691219457681) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G016082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082P05AtanP6_exact : (q11EdgeS003G016082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G016082P05AtanP6 := by
  have hBridge1 : q11EdgeS003G016082P05AtanP6 = N3.frac (5018996255081908483416858035665365691766698063436625310619666405847531790196413971730995080394714570245167880409674969691219457681) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_67c1106b4134600e
  have hBridge2 : q11EdgeS003G016082P05AtanP5 = N3.frac (1212962552006649984049888738715767845694352742862707285892121117703328747496764231814478078406587069840605401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3f571652b536e3ce
  have hBridge3 : q11EdgeS003G016082P05AtanDown = N3.frac (-64325732341) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-64325732341 : Int) * (-64325732341 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4137799841205973340281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G016082P05AtanDown * q11EdgeS003G016082P05AtanDown) = N3.frac (4137799841205973340281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082P05AtanDown ^ 2) = (q11EdgeS003G016082P05AtanDown * q11EdgeS003G016082P05AtanDown) := pow_two q11EdgeS003G016082P05AtanDown
  have hBridge10 : (q11EdgeS003G016082P05AtanDown ^ 2) = N3.frac (4137799841205973340281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1212962552006649984049888738715767845694352742862707285892121117703328747496764231814478078406587069840605401 : Int) * (4137799841205973340281 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (5018996255081908483416858035665365691766698063436625310619666405847531790196413971730995080394714570245167880409674969691219457681 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G016082P05AtanP5 * (q11EdgeS003G016082P05AtanDown ^ 2)) = N3.frac (5018996255081908483416858035665365691766698063436625310619666405847531790196413971730995080394714570245167880409674969691219457681) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5018996255081908483416858035665365691766698063436625310619666405847531790196413971730995080394714570245167880409674969691219457681 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (5018996255081908483416858035665365691766698063436625310619666405847531790196413971730995080394714570245167880409674969691219457681 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G016082P05AtanP5 * (q11EdgeS003G016082P05AtanDown ^ 2)) = q11EdgeS003G016082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082P05AtanDown ^ 2) 5 q11EdgeS003G016082P05AtanP5 q11EdgeS003G016082P05AtanP6 q11EdgeS003G016082P05AtanP5_exact hBridge19
def q11EdgeS003G016082P05AtanSeries : QI := ⟨((-695010142790971621931848938688211690517603880072323119091584124992127310196580295538236204955253676697705823611322014610885308600393296387019398631358111620833 : Rat) / (3465 * 2 ^ 520)), ((-695010142780154591100794379958795339146430050609131676218814274670348750848350898795794652602672643915740141950235559570185254711111859670431830025330650833183 : Rat) / (3465 * 2 ^ 520))⟩
def q11EdgeS003G016082P05AtanShifted : QI := ⟨((211580778980340991787584371991882022936521922707963272290983212821380406270513442600845710423261251454041939236722305202467657368567694879010120618437565556957910550221226223 : Rat) / (330448150634765625 * 2 ^ 520)), ((211580778981372584238187960346161437498135588835359709971285684329098980087936425067402207947813969712191119726832549483635296682098895086690460078280865323351626314078945041 : Rat) / (330448150634765625 * 2 ^ 520))⟩
def q11EdgeS003G016082P05AtanPositive : QI := ⟨((1570063296284819487298194241797330751496436166082480794481620648491871570233963702056336711106023518863707097657617688547920796814803573790779060843151053456916444434547671279 : Rat) / (330448150634765625 * 2 ^ 520)), ((1570063296285851079754468979379790231847847683359631047693138452344359753799166486818119760432847335788191543582682561781352347308585771821482869199960099666775051872453984017 : Rat) / (330448150634765625 * 2 ^ 520))⟩
def q11EdgeS003G016082P05AtanValue : QI := ⟨((1522004430805 : Rat) / 1099511627776), ((1522004430807 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_f2b6a5914040422a : q11EdgeS003G016082P05AtanSeries.lo = N3.frac (-695010142790971621931848938688211690517603880072323119091584124992127310196580295538236204955253676697705823611322014610885308600393296387019398631358111620833) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G016082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ad5e548df2d544d8 : q11EdgeS003G016082P05AtanSeries.hi = N3.frac (-695010142780154591100794379958795339146430050609131676218814274670348750848350898795794652602672643915740141950235559570185254711111859670431830025330650833183) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G016082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082P05AtanSeries_exact : atser q11EdgeS003G016082P05AtanRatio = q11EdgeS003G016082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G016082P05AtanRatio q11EdgeS003G016082P05AtanDown q11EdgeS003G016082P05AtanUp q11EdgeS003G016082P05AtanH0 q11EdgeS003G016082P05AtanP6 q11EdgeS003G016082P05AtanSeries
    q11EdgeS003G016082P05AtanDown_exact q11EdgeS003G016082P05AtanUp_exact q11EdgeS003G016082P05AtanH0_exact q11EdgeS003G016082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G016082P05AtanDown = N3.frac (-64325732341) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G016082P05AtanUp = N3.frac (-16081433085) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G016082P05AtanH0 = N3.frac (8937308519035288419450711906768795874892450653963181263817626429772571607584993676047708397877109439684030319128660441543933) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ebb90a534891f95d
  have hBridge7 : q11EdgeS003G016082P05AtanP6 = N3.frac (5018996255081908483416858035665365691766698063436625310619666405847531790196413971730995080394714570245167880409674969691219457681) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_67c1106b4134600e
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-64325732341 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64325732340 rfl
  have hBridge11 : q11EdgeS003G016082P05AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-64325732341 : Int) * (8937308519035288419450711906768795874892450653963181263817626429772571607584993676047708397877109439684030319128660441543933 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-574898915644403066403323432356711309619196702928386008845198745559477874732768388613622553148260874427879417920399023904629910950437153 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G016082P05AtanDown * q11EdgeS003G016082P05AtanH0) = N3.frac (-574898915644403066403323432356711309619196702928386008845198745559477874732768388613622553148260874427879417920399023904629910950437153) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G016082P05AtanDown) = N3.frac (64325732341) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-64325732341) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (64325732341 : Int) * (5018996255081908483416858035665365691766698063436625310619666405847531790196413971730995080394714570245167880409674969691219457681 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (322850609724880206135730047129405345332468927045987398347226646073257807191663092963600729995058186076683511823843049527164670252679182561221 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G016082P05AtanDown) * q11EdgeS003G016082P05AtanP6) = N3.frac (322850609724880206135730047129405345332468927045987398347226646073257807191663092963600729995058186076683511823843049527164670252679182561221) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (322850609724880206135730047129405345332468927045987398347226646073257807191663092963600729995058186076683511823843049527164670252679182561221 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (24834662286529246625825388240723488102497609772768261411325126621019831322435622535661594615004475852052577832603311502089590019436860197017 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G016082P05AtanDown) * q11EdgeS003G016082P05AtanP6) / (13 : Rat)) = N3.frac (24834662286529246625825388240723488102497609772768261411325126621019831322435622535661594615004475852052577832603311502089590019436860197017) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt32 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt33 : ((-574898915644403066403323432356711309619196702928386008845198745559477874732768388613622553148260874427879417920399023904629910950437153 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (24834662286529246625825388240723488102497609772768261411325126621019831322435622535661594615004475852052577832603311502089590019436860197017 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (-695010142790971621931848938688211690517603880072323119091584124992127310196580295538236204955253676697705823611322014610885308600393296387019398631358111620833 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G016082P05AtanDown * q11EdgeS003G016082P05AtanH0) - (((-q11EdgeS003G016082P05AtanDown) * q11EdgeS003G016082P05AtanP6) / (13 : Rat))) = N3.frac (-695010142790971621931848938688211690517603880072323119091584124992127310196580295538236204955253676697705823611322014610885308600393296387019398631358111620833) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt37 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt38 : ((-574898915644403066403323432356711309619196702928386008845198745559477874732768388613622553148260874427879417920399023904629910950437153 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (24834662286529246625825388240723488102497609772768261411325126621019831322435622535661594615004475852052577832603311502089590019436860197017 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (-695010142790971449827639293040532573547663371858550568783148399708075729713452811870805140476389504562855141630304359886520928659444586906160563933916946293023 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G016082P05AtanDown * q11EdgeS003G016082P05AtanH0) + (((-q11EdgeS003G016082P05AtanDown) * q11EdgeS003G016082P05AtanP6) / (13 : Rat))) = N3.frac (-695010142790971449827639293040532573547663371858550568783148399708075729713452811870805140476389504562855141630304359886520928659444586906160563933916946293023) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-16081433085 : Int) * 1099511627776 - (-64325732341 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G016082P05AtanUp - q11EdgeS003G016082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt48 : ((-695010142790971449827639293040532573547663371858550568783148399708075729713452811870805140476389504562855141630304359886520928659444586906160563933916946293023 : Int) * 1099511627776 + (1 : Int) * ((3465 * 2 ^ 520 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (-695010142780154591100794379958795339146430050609131676218814274670348750848350898795794652602672643915740141950235559570185254711111859670431830025330650833183 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G016082P05AtanDown * q11EdgeS003G016082P05AtanH0) + (((-q11EdgeS003G016082P05AtanDown) * q11EdgeS003G016082P05AtanP6) / (13 : Rat))) + (q11EdgeS003G016082P05AtanUp - q11EdgeS003G016082P05AtanDown)) = N3.frac (-695010142780154591100794379958795339146430050609131676218814274670348750848350898795794652602672643915740141950235559570185254711111859670431830025330650833183) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G016082P05AtanSeries.lo = N3.frac (-695010142790971621931848938688211690517603880072323119091584124992127310196580295538236204955253676697705823611322014610885308600393296387019398631358111620833) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f2b6a5914040422a
  have hBridge53 : q11EdgeS003G016082P05AtanSeries.hi = N3.frac (-695010142780154591100794379958795339146430050609131676218814274670348750848350898795794652602672643915740141950235559570185254711111859670431830025330650833183) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ad5e548df2d544d8
  have hInt54 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt55 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt56 : (-695010142790971621931848938688211690517603880072323119091584124992127310196580295538236204955253676697705823611322014610885308600393296387019398631358111620833 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (-695010142790971621931848938688211690517603880072323119091584124992127310196580295538236204955253676697705823611322014610885308600393296387019398631358111620833 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G016082P05AtanDown * q11EdgeS003G016082P05AtanH0) - (((-q11EdgeS003G016082P05AtanDown) * q11EdgeS003G016082P05AtanP6) / (13 : Rat))) = q11EdgeS003G016082P05AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt59 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt60 : (-695010142780154591100794379958795339146430050609131676218814274670348750848350898795794652602672643915740141950235559570185254711111859670431830025330650833183 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (-695010142780154591100794379958795339146430050609131676218814274670348750848350898795794652602672643915740141950235559570185254711111859670431830025330650833183 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G016082P05AtanDown * q11EdgeS003G016082P05AtanH0) + (((-q11EdgeS003G016082P05AtanDown) * q11EdgeS003G016082P05AtanP6) / (13 : Rat))) + (q11EdgeS003G016082P05AtanUp - q11EdgeS003G016082P05AtanDown)) = q11EdgeS003G016082P05AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_76e3730120f39c35 : q11EdgeS003G016082P05AtanShifted.lo = N3.frac (211580778980340991787584371991882022936521922707963272290983212821380406270513442600845710423261251454041939236722305202467657368567694879010120618437565556957910550221226223) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G016082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_892644fda865a3b3 : q11EdgeS003G016082P05AtanShifted.hi = N3.frac (211580778981372584238187960346161437498135588835359709971285684329098980087936425067402207947813969712191119726832549483635296682098895086690460078280865323351626314078945041) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G016082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082P05AtanShifted_exact : atanS q11EdgeS003G016082P05AtanReduced = q11EdgeS003G016082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G016082P05AtanReduced q11EdgeS003G016082P05AtanRatio q11EdgeS003G016082P05AtanIndex q11EdgeS003G016082P05AtanSeries q11EdgeS003G016082P05AtanShifted
    q11EdgeS003G016082P05AtanIndex_exact q11EdgeS003G016082P05AtanRatio_exact q11EdgeS003G016082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G016082P05AtanSeries.lo = N3.frac (-695010142790971621931848938688211690517603880072323119091584124992127310196580295538236204955253676697705823611322014610885308600393296387019398631358111620833) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f2b6a5914040422a
  have hBridge9 : q11EdgeS003G016082P05AtanSeries.hi = N3.frac (-695010142780154591100794379958795339146430050609131676218814274670348750848350898795794652602672643915740141950235559570185254711111859670431830025330650833183) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ad5e548df2d544d8
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt12 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt13 : ((244978663126864154172 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) + (-695010142790971621931848938688211690517603880072323119091584124992127310196580295538236204955253676697705823611322014610885308600393296387019398631358111620833 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (211580778980340991787584371991882022936521922707963272290983212821380406270513442600845710423261251454041939236722305202467657368567694879010120618437565556957910550221226223 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G016082P05AtanSeries.lo) = N3.frac (211580778980340991787584371991882022936521922707963272290983212821380406270513442600845710423261251454041939236722305202467657368567694879010120618437565556957910550221226223) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt17 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt18 : ((244978663126864154174 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) + (-695010142780154591100794379958795339146430050609131676218814274670348750848350898795794652602672643915740141950235559570185254711111859670431830025330650833183 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (211580778981372584238187960346161437498135588835359709971285684329098980087936425067402207947813969712191119726832549483635296682098895086690460078280865323351626314078945041 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G016082P05AtanSeries.hi) = N3.frac (211580778981372584238187960346161437498135588835359709971285684329098980087936425067402207947813969712191119726832549483635296682098895086690460078280865323351626314078945041) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G016082P05AtanShifted.lo = N3.frac (211580778980340991787584371991882022936521922707963272290983212821380406270513442600845710423261251454041939236722305202467657368567694879010120618437565556957910550221226223) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_76e3730120f39c35
  have hBridge21 : q11EdgeS003G016082P05AtanShifted.hi = N3.frac (211580778981372584238187960346161437498135588835359709971285684329098980087936425067402207947813969712191119726832549483635296682098895086690460078280865323351626314078945041) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_892644fda865a3b3
  have hInt22 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt23 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt24 : (211580778980340991787584371991882022936521922707963272290983212821380406270513442600845710423261251454041939236722305202467657368567694879010120618437565556957910550221226223 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (211580778980340991787584371991882022936521922707963272290983212821380406270513442600845710423261251454041939236722305202467657368567694879010120618437565556957910550221226223 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G016082P05AtanSeries.lo) = q11EdgeS003G016082P05AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt27 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt28 : (211580778981372584238187960346161437498135588835359709971285684329098980087936425067402207947813969712191119726832549483635296682098895086690460078280865323351626314078945041 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (211580778981372584238187960346161437498135588835359709971285684329098980087936425067402207947813969712191119726832549483635296682098895086690460078280865323351626314078945041 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G016082P05AtanSeries.hi) = q11EdgeS003G016082P05AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G016082P05AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_35f4a30603b8ed0b : q11EdgeS003G016082P05AtanPositive.lo = N3.frac (1570063296284819487298194241797330751496436166082480794481620648491871570233963702056336711106023518863707097657617688547920796814803573790779060843151053456916444434547671279) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G016082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_da027d08e97c9ab5 : q11EdgeS003G016082P05AtanPositive.hi = N3.frac (1570063296285851079754468979379790231847847683359631047693138452344359753799166486818119760432847335788191543582682561781352347308585771821482869199960099666775051872453984017) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G016082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082P05AtanPositive_exact : atanP q11EdgeS003G016082P05AtanMagnitude = q11EdgeS003G016082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G016082P05AtanMagnitude q11EdgeS003G016082P05AtanReduced q11EdgeS003G016082P05AtanShifted q11EdgeS003G016082P05AtanPositive
    q11EdgeS003G016082P05AtanReduced_exact q11EdgeS003G016082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G016082P05AtanMagnitude = N3.frac (59195622384242202757) (11172323903125000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (11172323903125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11172323903124999999 rfl
  have hInt7 : (1 : Int) * 11172323903125000000 < (59195622384242202757 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48023298481117202756 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G016082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G016082P05AtanShifted.lo = N3.frac (211580778980340991787584371991882022936521922707963272290983212821380406270513442600845710423261251454041939236722305202467657368567694879010120618437565556957910550221226223) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_76e3730120f39c35
  have hBridge24 : q11EdgeS003G016082P05AtanShifted.hi = N3.frac (211580778981372584238187960346161437498135588835359709971285684329098980087936425067402207947813969712191119726832549483635296682098895086690460078280865323351626314078945041) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_892644fda865a3b3
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt32 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt33 : ((157079632679489661923 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) - (211580778981372584238187960346161437498135588835359709971285684329098980087936425067402207947813969712191119726832549483635296682098895086690460078280865323351626314078945041 : Int) * 100000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (1570063296284819487298194241797330751496436166082480794481620648491871570233963702056336711106023518863707097657617688547920796814803573790779060843151053456916444434547671279 : Int) * 100000000000000000000 * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G016082P05AtanShifted.hi) = N3.frac (1570063296284819487298194241797330751496436166082480794481620648491871570233963702056336711106023518863707097657617688547920796814803573790779060843151053456916444434547671279) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt42 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt43 : ((314159265358979323847 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) - (211580778980340991787584371991882022936521922707963272290983212821380406270513442600845710423261251454041939236722305202467657368567694879010120618437565556957910550221226223 : Int) * 200000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (1570063296285851079754468979379790231847847683359631047693138452344359753799166486818119760432847335788191543582682561781352347308585771821482869199960099666775051872453984017 : Int) * 200000000000000000000 * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G016082P05AtanShifted.lo) = N3.frac (1570063296285851079754468979379790231847847683359631047693138452344359753799166486818119760432847335788191543582682561781352347308585771821482869199960099666775051872453984017) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G016082P05AtanPositive.lo = N3.frac (1570063296284819487298194241797330751496436166082480794481620648491871570233963702056336711106023518863707097657617688547920796814803573790779060843151053456916444434547671279) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_35f4a30603b8ed0b
  have hBridge46 : q11EdgeS003G016082P05AtanPositive.hi = N3.frac (1570063296285851079754468979379790231847847683359631047693138452344359753799166486818119760432847335788191543582682561781352347308585771821482869199960099666775051872453984017) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_da027d08e97c9ab5
  have hInt47 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt48 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt49 : (1570063296284819487298194241797330751496436166082480794481620648491871570233963702056336711106023518863707097657617688547920796814803573790779060843151053456916444434547671279 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (1570063296284819487298194241797330751496436166082480794481620648491871570233963702056336711106023518863707097657617688547920796814803573790779060843151053456916444434547671279 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G016082P05AtanShifted.hi) = q11EdgeS003G016082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt52 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt53 : (1570063296285851079754468979379790231847847683359631047693138452344359753799166486818119760432847335788191543582682561781352347308585771821482869199960099666775051872453984017 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (1570063296285851079754468979379790231847847683359631047693138452344359753799166486818119760432847335788191543582682561781352347308585771821482869199960099666775051872453984017 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G016082P05AtanShifted.lo) = q11EdgeS003G016082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G016082P05AtanValue_exact : atanI q11EdgeS003G016082P05AtanArgument = q11EdgeS003G016082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G016082P05AtanArgument q11EdgeS003G016082P05AtanMagnitude q11EdgeS003G016082P05AtanPositive q11EdgeS003G016082P05AtanValue
    q11EdgeS003G016082P05AtanMagnitude_exact q11EdgeS003G016082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G016082P05AtanArgument = N3.frac (59195622384242202757) (11172323903125000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (11172323903125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11172323903124999999 rfl
  have hInt7 : (0 : Int) * 11172323903125000000 ≤ (59195622384242202757 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59195622384242202757 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G016082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G016082P05AtanPositive.lo = N3.frac (1570063296284819487298194241797330751496436166082480794481620648491871570233963702056336711106023518863707097657617688547920796814803573790779060843151053456916444434547671279) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_35f4a30603b8ed0b
  have hBridge10 : q11EdgeS003G016082P05AtanPositive.hi = N3.frac (1570063296285851079754468979379790231847847683359631047693138452344359753799166486818119760432847335788191543582682561781352347308585771821482869199960099666775051872453984017) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_da027d08e97c9ab5
  have hInt11 : 0 < ((330448150634765625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt12 : (1522004430805 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) ≤ (1570063296284819487298194241797330751496436166082480794481620648491871570233963702056336711106023518863707097657617688547920796814803573790779060843151053456916444434547671279 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 190828107817064065379105776835753774229958810428916373486320824988452816941798958388018646292502427012681728789208549573211978854503174566801983426650585851765938243453845504 rfl
  have hInt13 : (1570063296284819487298194241797330751496436166082480794481620648491871570233963702056336711106023518863707097657617688547920796814803573790779060843151053456916444434547671279 : Int) * 1099511627776 < ((1522004430805 : Int)+1) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 943401737818949092580464453115009332013107658525005576069639634056857543512420774879034440698423363440100507260991015031481800538646114126176351383068198148234061756546154495 rfl
  have hBridge14 : (rdn q11EdgeS003G016082P05AtanPositive.lo) = N3.frac (1522004430805) 1099511627776 := root129_rdn_cert (1522004430805 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((330448150634765625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt16 : ((1522004430807 : Int)-1) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) < (1570063296285851079754468979379790231847847683359631047693138452344359753799166486818119760432847335788191543582682561781352347308585771821482869199960099666775051872453984017 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 190846162981129731776801813628556528620314580601506569384326865524747361443828186621921525906887845221428380028425490662519323011679839191289860020572564708716702187957256191 rfl
  have hInt17 : (1570063296285851079754468979379790231847847683359631047693138452344359753799166486818119760432847335788191543582682561781352347308585771821482869199960099666775051872453984017 : Int) * 1099511627776 ≤ (1522004430807 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 943383682654883426182768416322206577622751888352415380171633593520562999010391546645131561084037945231353856021774073942174456381469449501688474789146219291283297812042743808 rfl
  have hBridge18 : (rup q11EdgeS003G016082P05AtanPositive.hi) = N3.frac (1522004430807) 1099511627776 := root129_rup_cert (1522004430807 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G016082P05AtanValue.lo = N3.frac (1522004430805) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G016082P05AtanValue.hi = N3.frac (1522004430807) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1522004430805 : Int) * 1099511627776 = (1522004430805 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G016082P05AtanPositive.lo) = q11EdgeS003G016082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1522004430807 : Int) * 1099511627776 = (1522004430807 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G016082P05AtanPositive.hi) = q11EdgeS003G016082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G016082P05 : EV := ⟨⟨((-526695301491 : Rat) / 1099511627776), ((-32918456343 : Rat) / 68719476736)⟩, ⟨((918546963975 : Rat) / 2199023255552), ((114818370497 : Rat) / 274877906944)⟩, ⟨((1522004430805 : Rat) / 1099511627776), ((1522004430807 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G016082P05AtU_exact : edge q11EdgeS003G016082P05U q11EdgeS003G016082Y = q11EdgeS003G016082P05 := by
  refine q11Edge082_exact q11EdgeS003G016082P05U q11EdgeS003G016082Y q11EdgeS003G016082P05LogArgument q11EdgeS003G016082P05AtanArgument q11EdgeS003G016082P05LogValue q11EdgeS003G016082P05AtanValue q11EdgeS003G016082P05
    q11EdgeS003G016082P05LogArgument_exact q11EdgeS003G016082P05AtanArgument_exact q11EdgeS003G016082P05LogValue_exact q11EdgeS003G016082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G016082P05U = N3.frac (59195622384242202757) (39671834876860902500) := rfl
  have hBridge5 : q11EdgeS003G016082Y = N3.frac (4468929561250000) (15868733950744361) := rfl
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
  have hInt17 : 0 < (39671834876860902500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39671834876860902499 rfl
  have hInt18 : (0 : Int) * 39671834876860902500 ≤ (59195622384242202757 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59195622384242202757 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G016082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15868733950744361 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15868733950744360 rfl
  have hInt22 : (0 : Int) * 15868733950744361 ≤ (4468929561250000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4468929561250000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G016082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G016082P05LogValue.lo = N3.frac (918546963975) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G016082P05LogValue.hi = N3.frac (114818370497) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (918546963975 : Int) * (2199023255552 : Int) = (918546963975 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082P05LogValue.lo) = N3.frac (918546963975) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (114818370497 : Int) * (274877906944 : Int) = (114818370497 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082P05LogValue.hi) = N3.frac (114818370497) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G016082P05AtanValue.lo = N3.frac (1522004430805) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G016082P05AtanValue.hi = N3.frac (1522004430807) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((918546963975 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1280476291577 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082P05LogValue.lo) - (1 : Rat)) = N3.frac (-1280476291577) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (39671834876860902500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (87239287484636038849814855680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (59195622384242202757 : Int) * (-1280476291577 : Int) * (87239287484636038849814855680000 : Int) = (-75798591028166906747661085277789 : Int) * 39671834876860902500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G016082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082P05LogValue.lo) - (1 : Rat))) = N3.frac (-75798591028166906747661085277789) (87239287484636038849814855680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15868733950744361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1090491093557950485622685696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4468929561250000 : Int) * (1522004430805 : Int) * (1090491093557950485622685696 : Int) = (425108162073621539644140625 : Int) * 15868733950744361 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G016082Y * q11EdgeS003G016082P05AtanValue.lo) = N3.frac (425108162073621539644140625) (1090491093557950485622685696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (87239287484636038849814855680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1090491093557950485622685696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (87239287484636038849814855680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-75798591028166906747661085277789 : Int) * 1090491093557950485622685696 + (425108162073621539644140625 : Int) * 87239287484636038849814855680000) * (87239287484636038849814855680000 : Int) = (-41789938062277183576129835277789 : Int) * 87239287484636038849814855680000 * 1090491093557950485622685696 := rfl
  have hBridge57 : ((q11EdgeS003G016082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS003G016082Y * q11EdgeS003G016082P05AtanValue.lo)) = N3.frac (-41789938062277183576129835277789) (87239287484636038849814855680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((114818370497 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-160059536447 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082P05LogValue.hi) - (1 : Rat)) = N3.frac (-160059536447) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (39671834876860902500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (10904910935579504856226856960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (59195622384242202757 : Int) * (-160059536447 : Int) * (10904910935579504856226856960000 : Int) = (-9474823878513463890659605384379 : Int) * 39671834876860902500 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS003G016082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082P05LogValue.hi) - (1 : Rat))) = N3.frac (-9474823878513463890659605384379) (10904910935579504856226856960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15868733950744361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1090491093557950485622685696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (4468929561250000 : Int) * (1522004430807 : Int) * (1090491093557950485622685696 : Int) = (425108162074180155839296875 : Int) * 15868733950744361 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G016082Y * q11EdgeS003G016082P05AtanValue.hi) = N3.frac (425108162074180155839296875) (1090491093557950485622685696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (10904910935579504856226856960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1090491093557950485622685696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (10904910935579504856226856960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-9474823878513463890659605384379 : Int) * 1090491093557950485622685696 + (425108162074180155839296875 : Int) * 10904910935579504856226856960000) * (10904910935579504856226856960000 : Int) = (-5223742257771662332266636634379 : Int) * 10904910935579504856226856960000 * 1090491093557950485622685696 := rfl
  have hBridge77 : ((q11EdgeS003G016082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS003G016082Y * q11EdgeS003G016082P05AtanValue.hi)) = N3.frac (-5223742257771662332266636634379) (10904910935579504856226856960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (87239287484636038849814855680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-526695301491 : Int) * 87239287484636038849814855680000 ≤ (-41789938062277183576129835277789 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 67796137311936277307721290612736 rfl
  have hInt80 : (-41789938062277183576129835277789 : Int) * 1099511627776 < ((-526695301491 : Int)+1) * 87239287484636038849814855680000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19443150172699761542093565067263 rfl
  have hBridge81 : (rdn ((q11EdgeS003G016082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS003G016082Y * q11EdgeS003G016082P05AtanValue.lo))) = N3.frac (-526695301491) 1099511627776 := root129_rdn_cert (-526695301491 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (10904910935579504856226856960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-526695301488 : Int)-1) * 10904910935579504856226856960000 < (-5223742257771662332266636634379 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 942529703829812003309560528895 rfl
  have hInt84 : (-5223742257771662332266636634379 : Int) * 1099511627776 ≤ (-526695301488 : Int) * 10904910935579504856226856960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9962381231749692852917296431104 rfl
  have hBridge85 : (rup ((q11EdgeS003G016082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS003G016082Y * q11EdgeS003G016082P05AtanValue.hi))) = N3.frac (-526695301488) 1099511627776 := root129_rup_cert (-526695301488 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G016082P05.g.lo = N3.frac (-526695301491) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-526695301491 : Int) * 1099511627776 = (-526695301491 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G016082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS003G016082Y * q11EdgeS003G016082P05AtanValue.lo))) = q11EdgeS003G016082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G016082P05.g.hi = N3.frac (-32918456343) (68719476736) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-526695301488 : Int) * 68719476736 = (-32918456343 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G016082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS003G016082Y * q11EdgeS003G016082P05AtanValue.hi))) = q11EdgeS003G016082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G016082P05.l.lo = N3.frac (918546963975) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (918546963975 : Int) * 2199023255552 = (918546963975 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082P05LogValue.lo) = q11EdgeS003G016082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G016082P05.l.hi = N3.frac (114818370497) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (114818370497 : Int) * 274877906944 = (114818370497 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082P05LogValue.hi) = q11EdgeS003G016082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G016082P05.a.lo = N3.frac (1522004430805) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1522004430805 : Int) * 1099511627776 = (1522004430805 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G016082P05AtanValue.lo = q11EdgeS003G016082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G016082P05.a.hi = N3.frac (1522004430807) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1522004430807 : Int) * 1099511627776 = (1522004430807 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G016082P05AtanValue.hi = q11EdgeS003G016082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G016082P05_exact : edge (q11EdgeS003G016082X - pinnedEdge 5) q11EdgeS003G016082Y = q11EdgeS003G016082P05 := by
  rw [q11EdgeS003G016082P05U_exact]
  exact q11EdgeS003G016082P05AtU_exact

end Li2Lean.P0.Q11Data
end
