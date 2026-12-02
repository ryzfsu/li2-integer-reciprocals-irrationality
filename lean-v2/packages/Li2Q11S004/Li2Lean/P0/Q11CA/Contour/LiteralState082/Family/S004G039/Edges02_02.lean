/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G039.Coordinates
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
def q11EdgeS004G039082P02U : Rat := ((8118697900159857940061 : Rat) / 7173642109874103445000)
def q11EdgeS004G039082P02LogArgument : Rat := ((122907238536014016024191187704800546268683721 : Rat) / 51461141120558978443111987842560868025000000)
def q11EdgeS004G039082P02AtanArgument : Rat := ((8118697900159857940061 : Rat) / 7549435935350000000000)
theorem q11EdgeS004G039082P02U_exact : q11EdgeS004G039082X - pinnedEdge 2 = q11EdgeS004G039082P02U := by
  have hBridge1 : q11EdgeS004G039082X = N3.frac (11705518955096909662561) (7173642109874103445000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (7173642109874103445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7173642109874103445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11705518955096909662561 : Int) * 32 - (16 : Int) * 7173642109874103445000) * (7173642109874103445000 : Int) = (8118697900159857940061 : Int) * 7173642109874103445000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G039082X - pinnedEdge 2) = N3.frac (8118697900159857940061) (7173642109874103445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G039082P02U = N3.frac (8118697900159857940061) (7173642109874103445000) := rfl
  have hInt9 : (7173642109874103445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7173642109874103445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8118697900159857940061 : Int) * 7173642109874103445000 = (8118697900159857940061 : Int) * 7173642109874103445000 := rfl
  have hBridge12 : (q11EdgeS004G039082X - pinnedEdge 2) = q11EdgeS004G039082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G039082P02LogArgument_exact : q11EdgeS004G039082P02U ^ 2 + q11EdgeS004G039082Y ^ 2 = q11EdgeS004G039082P02LogArgument := by
  have hBridge1 : q11EdgeS004G039082P02U = N3.frac (8118697900159857940061) (7173642109874103445000) := rfl
  have hInt2 : (7173642109874103445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (7173642109874103445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (51461141120558978443111987842560868025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8118697900159857940061 : Int) * (8118697900159857940061 : Int) * (51461141120558978443111987842560868025000000 : Int) = (65913255594060086644568687704800546268683721 : Int) * 7173642109874103445000 * 7173642109874103445000 := rfl
  have hBridge6 : (q11EdgeS004G039082P02U * q11EdgeS004G039082P02U) = N3.frac (65913255594060086644568687704800546268683721) (51461141120558978443111987842560868025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P02U ^ 2) = (q11EdgeS004G039082P02U * q11EdgeS004G039082P02U) := pow_two q11EdgeS004G039082P02U
  have hBridge8 : (q11EdgeS004G039082P02U ^ 2) = N3.frac (65913255594060086644568687704800546268683721) (51461141120558978443111987842560868025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082Y = N3.frac (1509887187070000000) (1434728421974820689) := rfl
  have hInt10 : (1434728421974820689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1434728421974820689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2058445644822359137724479513702434721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1509887187070000000 : Int) * (1509887187070000000 : Int) * (2058445644822359137724479513702434721 : Int) = (2279759317678157175184900000000000000 : Int) * 1434728421974820689 * 1434728421974820689 := rfl
  have hBridge14 : (q11EdgeS004G039082Y * q11EdgeS004G039082Y) = N3.frac (2279759317678157175184900000000000000) (2058445644822359137724479513702434721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G039082Y ^ 2) = (q11EdgeS004G039082Y * q11EdgeS004G039082Y) := pow_two q11EdgeS004G039082Y
  have hBridge16 : (q11EdgeS004G039082Y ^ 2) = N3.frac (2279759317678157175184900000000000000) (2058445644822359137724479513702434721) := hBridge15.trans hBridge14
  have hInt17 : (51461141120558978443111987842560868025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2058445644822359137724479513702434721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (51461141120558978443111987842560868025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((65913255594060086644568687704800546268683721 : Int) * 2058445644822359137724479513702434721 + (2279759317678157175184900000000000000 : Int) * 51461141120558978443111987842560868025000000) * (51461141120558978443111987842560868025000000 : Int) = (122907238536014016024191187704800546268683721 : Int) * 51461141120558978443111987842560868025000000 * 2058445644822359137724479513702434721 := rfl
  have hBridge21 : ((q11EdgeS004G039082P02U ^ 2) + (q11EdgeS004G039082Y ^ 2)) = N3.frac (122907238536014016024191187704800546268683721) (51461141120558978443111987842560868025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G039082P02LogArgument = N3.frac (122907238536014016024191187704800546268683721) (51461141120558978443111987842560868025000000) := rfl
  have hInt23 : (51461141120558978443111987842560868025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (51461141120558978443111987842560868025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (122907238536014016024191187704800546268683721 : Int) * 51461141120558978443111987842560868025000000 = (122907238536014016024191187704800546268683721 : Int) * 51461141120558978443111987842560868025000000 := rfl
  have hBridge26 : ((q11EdgeS004G039082P02U ^ 2) + (q11EdgeS004G039082Y ^ 2)) = q11EdgeS004G039082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G039082P02AtanArgument_exact : q11EdgeS004G039082P02U / q11EdgeS004G039082Y = q11EdgeS004G039082P02AtanArgument := by
  have hBridge1 : q11EdgeS004G039082P02U = N3.frac (8118697900159857940061) (7173642109874103445000) := rfl
  have hBridge2 : q11EdgeS004G039082Y = N3.frac (1509887187070000000) (1434728421974820689) := rfl
  have hInt3 : (7173642109874103445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1434728421974820689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7549435935350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1509887187070000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8118697900159857940061 : Int) * 1434728421974820689 * (7549435935350000000000 : Int) = (8118697900159857940061 : Int) * 7173642109874103445000 * (1509887187070000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G039082P02U / q11EdgeS004G039082Y) = N3.frac (8118697900159857940061) (7549435935350000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G039082P02AtanArgument = N3.frac (8118697900159857940061) (7549435935350000000000) := rfl
  have hInt10 : (7549435935350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7549435935350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8118697900159857940061 : Int) * 7549435935350000000000 = (8118697900159857940061 : Int) * 7549435935350000000000 := rfl
  have hBridge13 : (q11EdgeS004G039082P02U / q11EdgeS004G039082Y) = q11EdgeS004G039082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G039082P02LogK : Int := 1
def q11EdgeS004G039082P02LogDown : Rat := ((1313009534627 : Rat) / 1099511627776)
def q11EdgeS004G039082P02LogUp : Rat := ((328252383657 : Rat) / 274877906944)
def q11EdgeS004G039082P02LogY : Rat := ((213497906851 : Rat) / 2412521162403)
theorem q11EdgeS004G039082P02LogK_exact : logRed q11EdgeS004G039082P02LogArgument = q11EdgeS004G039082P02LogK := by
  have hBridge1 : q11EdgeS004G039082P02LogArgument = N3.frac (122907238536014016024191187704800546268683721) (51461141120558978443111987842560868025000000) := rfl
  have hInt2 : (51461141120558978443111987842560868025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (5073184689642554986359238428728779644866681 : Int) * 122907238536014016024191187704800546268683721 + (-12116542836203218144141436257461168568538256 : Int) * 51461141120558978443111987842560868025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G039082P02LogArgument.num = (122907238536014016024191187704800546268683721 : Int) ∧ q11EdgeS004G039082P02LogArgument.den = (51461141120558978443111987842560868025000000 : Nat) := N3.canonical hInt2 (5073184689642554986359238428728779644866681) (-12116542836203218144141436257461168568538256) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 122907238536014016024191187704800546268683721 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (122907238536014016024191187704800546268683721 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 122907238536014016024191187704800546268683721 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 145 ≤ 51461141120558978443111987842560868025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (51461141120558978443111987842560868025000000 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 51461141120558978443111987842560868025000000 = 145 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (51461141120558978443111987842560868025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (102922282241117956886223975685121736050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (122907238536014016024191187704800546268683721 : Int) * 1 * (102922282241117956886223975685121736050000000 : Int) = (122907238536014016024191187704800546268683721 : Int) * 51461141120558978443111987842560868025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G039082P02LogArgument / pow2z (1 : Int)) = N3.frac (122907238536014016024191187704800546268683721) (102922282241117956886223975685121736050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (102922282241117956886223975685121736050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 102922282241117956886223975685121736049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (122907238536014016024191187704800546268683721 : Int) * 3 ≤ (4 : Int) * 102922282241117956886223975685121736050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42967413356429779472322339626085305393948837 rfl
  have hBridge42 : (q11EdgeS004G039082P02LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (102922282241117956886223975685121736050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 102922282241117956886223975685121736049999999 rfl
  have hInt45 : (2 : Int) * 102922282241117956886223975685121736050000000 ≤ (122907238536014016024191187704800546268683721 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 162877151125806134300125611744158166706051163 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G039082P02LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 145 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G039082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G039082P02LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 122907238536014016024191187704800546268683721 : Int) - (Nat.log2 51461141120558978443111987842560868025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G039082P02LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G039082P02LogDown_exact : rdn (q11EdgeS004G039082P02LogArgument / pow2z q11EdgeS004G039082P02LogK) = q11EdgeS004G039082P02LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G039082P02LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G039082P02LogK]
  have hBridge8 : pow2z q11EdgeS004G039082P02LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082P02LogArgument = N3.frac (122907238536014016024191187704800546268683721) (51461141120558978443111987842560868025000000) := rfl
  have hInt10 : (51461141120558978443111987842560868025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (102922282241117956886223975685121736050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (122907238536014016024191187704800546268683721 : Int) * 1 * (102922282241117956886223975685121736050000000 : Int) = (122907238536014016024191187704800546268683721 : Int) * 51461141120558978443111987842560868025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G039082P02LogArgument / pow2z q11EdgeS004G039082P02LogK) = N3.frac (122907238536014016024191187704800546268683721) (102922282241117956886223975685121736050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (102922282241117956886223975685121736050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1313009534627 : Int) * 102922282241117956886223975685121736050000000 ≤ (122907238536014016024191187704800546268683721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26850782115408285528551858441611926272634496 rfl
  have hInt18 : (122907238536014016024191187704800546268683721 : Int) * 1099511627776 < ((1313009534627 : Int)+1) * 102922282241117956886223975685121736050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76071500125709671357672117243509809777365503 rfl
  have hBridge19 : (rdn (q11EdgeS004G039082P02LogArgument / pow2z q11EdgeS004G039082P02LogK)) = N3.frac (1313009534627) 1099511627776 := root129_rdn_cert (1313009534627 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G039082P02LogDown = N3.frac (1313009534627) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1313009534627 : Int) * 1099511627776 = (1313009534627 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G039082P02LogArgument / pow2z q11EdgeS004G039082P02LogK)) = q11EdgeS004G039082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G039082P02LogUp_exact : rup (q11EdgeS004G039082P02LogArgument / pow2z q11EdgeS004G039082P02LogK) = q11EdgeS004G039082P02LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G039082P02LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G039082P02LogK]
  have hBridge8 : pow2z q11EdgeS004G039082P02LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082P02LogArgument = N3.frac (122907238536014016024191187704800546268683721) (51461141120558978443111987842560868025000000) := rfl
  have hInt10 : (51461141120558978443111987842560868025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (102922282241117956886223975685121736050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (122907238536014016024191187704800546268683721 : Int) * 1 * (102922282241117956886223975685121736050000000 : Int) = (122907238536014016024191187704800546268683721 : Int) * 51461141120558978443111987842560868025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G039082P02LogArgument / pow2z q11EdgeS004G039082P02LogK) = N3.frac (122907238536014016024191187704800546268683721) (102922282241117956886223975685121736050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (102922282241117956886223975685121736050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1313009534628 : Int)-1) * 102922282241117956886223975685121736050000000 < (122907238536014016024191187704800546268683721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26850782115408285528551858441611926272634495 rfl
  have hInt18 : (122907238536014016024191187704800546268683721 : Int) * 1099511627776 ≤ (1313009534628 : Int) * 102922282241117956886223975685121736050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 76071500125709671357672117243509809777365504 rfl
  have hBridge19 : (rup (q11EdgeS004G039082P02LogArgument / pow2z q11EdgeS004G039082P02LogK)) = N3.frac (1313009534628) 1099511627776 := root129_rup_cert (1313009534628 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G039082P02LogUp = N3.frac (328252383657) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1313009534628 : Int) * 274877906944 = (328252383657 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G039082P02LogArgument / pow2z q11EdgeS004G039082P02LogK)) = q11EdgeS004G039082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G039082P02LogY_exact : logCoordinate q11EdgeS004G039082P02LogDown = q11EdgeS004G039082P02LogY := by
  have hBridge1 : q11EdgeS004G039082P02LogDown = N3.frac (1313009534627) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1313009534627 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (213497906851 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G039082P02LogDown - (1 : Rat)) = N3.frac (213497906851) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1313009534627 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2412521162403 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G039082P02LogDown + (1 : Rat)) = N3.frac (2412521162403) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2412521162403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2412521162403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (213497906851 : Int) * 1099511627776 * (2412521162403 : Int) = (213497906851 : Int) * 1099511627776 * (2412521162403 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G039082P02LogDown - (1 : Rat)) / (q11EdgeS004G039082P02LogDown + (1 : Rat))) = N3.frac (213497906851) (2412521162403) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G039082P02LogDown = ((q11EdgeS004G039082P02LogDown - (1 : Rat)) / (q11EdgeS004G039082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G039082P02LogDown = N3.frac (213497906851) (2412521162403) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G039082P02LogY = N3.frac (213497906851) (2412521162403) := rfl
  have hInt23 : (2412521162403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2412521162403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (213497906851 : Int) * 2412521162403 = (213497906851 : Int) * 2412521162403 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G039082P02LogDown = q11EdgeS004G039082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G039082P02LogH0 : Rat := ((859386214544119636310164909819608657177547091946276507590075146751767758979281846220652869268380408597271052860110875401173156 : Rat) / 857138082195994558905936225086792369998520615346425294818384306921687170163370799527503173004448150141536233984705511561217955)
def q11EdgeS004G039082P02LogH1 : Rat := ((49321313231512850716313838581043205620256085448574574233900598034815231606831728877377990205299419001 : Rat) / 147268047107281657413396060446125942013390741308597820081647539878072900859356224100763771616271209995)
def q11EdgeS004G039082P02LogH2 : Rat := ((5089014784532847121936464043991943238913384957135378994968755983194607759136 : Rat) / 25302664937285267754990786192467742179182227516464750465891891044366424757555)
def q11EdgeS004G039082P02LogH3 : Rat := ((124971257688023451509218218612553729457090890856525 : Rat) / 869468789060718675809619172366887304418906085534879)
def q11EdgeS004G039082P02LogH4 : Rat := ((2386410153908643324544604 : Rat) / 21340947316488515102692833)
def q11EdgeS004G039082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G039082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G039082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G039082P02LogP1 : Rat := ((45581356229758272736201 : Rat) / 5820258359042322300734409)
def q11EdgeS004G039082P02LogP2 : Rat := ((2077660035744123299856607627834523751335912401 : Rat) / 33875407366002026330244902819489115756580756579281)
def q11EdgeS004G039082P02LogP3 : Rat := ((94702562213585190184262180741492270031111370004096901054381117528601 : Rat) / 197163622887937151337590541759488900097523850777647406227729021124933179929)
def q11EdgeS004G039082P02LogP4 : Rat := ((4316671224128271708002509283445373972497162819577347606324679692944728608892709443145584801 : Rat) / 1147543224212584343481008263216565781922525256950112883753097713335632993709269278707250168438476961)
def q11EdgeS004G039082P02LogP5 : Rat := ((196759728793737466812964510393631361925050054765610269034755997978241925373630306246335562293203549060446548081001 : Rat) / 6678998043085671887578723831845135350637822976725391907675721872117042884389902333980544205229466104998983641439263726451049)
def q11EdgeS004G039082P02LogP6 : Rat := ((8968575289817973477032394657900201151208618901298674607164745324359217165353634840781182192327557563680971699265391874661514934053017201 : Rat) / 38873494190296694520595376658001337646949487524320077841295014475996490423544318022989492265087140179940806748145098952756490874904338465171888445041)
theorem q11EdgeS004G039082P02LogH6_exact : hsum (q11EdgeS004G039082P02LogY ^ 2) 6 0 = q11EdgeS004G039082P02LogH6 := by
  have hBridge1 : q11EdgeS004G039082P02LogY = N3.frac (213497906851) (2412521162403) := rfl
  have hInt2 : (2412521162403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2412521162403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5820258359042322300734409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (213497906851 : Int) * (213497906851 : Int) * (5820258359042322300734409 : Int) = (45581356229758272736201 : Int) * 2412521162403 * 2412521162403 := rfl
  have hBridge6 : (q11EdgeS004G039082P02LogY * q11EdgeS004G039082P02LogY) = N3.frac (45581356229758272736201) (5820258359042322300734409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P02LogY ^ 2) = (q11EdgeS004G039082P02LogY * q11EdgeS004G039082P02LogY) := pow_two q11EdgeS004G039082P02LogY
  have hBridge8 : (q11EdgeS004G039082P02LogY ^ 2) = N3.frac (45581356229758272736201) (5820258359042322300734409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G039082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G039082P02LogH5_exact : hsum (q11EdgeS004G039082P02LogY ^ 2) 5 1 = q11EdgeS004G039082P02LogH5 := by
  have hBridge1 : q11EdgeS004G039082P02LogY = N3.frac (213497906851) (2412521162403) := rfl
  have hInt2 : (2412521162403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2412521162403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5820258359042322300734409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (213497906851 : Int) * (213497906851 : Int) * (5820258359042322300734409 : Int) = (45581356229758272736201 : Int) * 2412521162403 * 2412521162403 := rfl
  have hBridge6 : (q11EdgeS004G039082P02LogY * q11EdgeS004G039082P02LogY) = N3.frac (45581356229758272736201) (5820258359042322300734409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P02LogY ^ 2) = (q11EdgeS004G039082P02LogY * q11EdgeS004G039082P02LogY) := pow_two q11EdgeS004G039082P02LogY
  have hBridge8 : (q11EdgeS004G039082P02LogY ^ 2) = N3.frac (45581356229758272736201) (5820258359042322300734409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G039082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5820258359042322300734409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (45581356229758272736201 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5820258359042322300734409 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G039082P02LogY ^ 2) * q11EdgeS004G039082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G039082P02LogY ^ 2) * q11EdgeS004G039082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G039082P02LogY ^ 2) * q11EdgeS004G039082P02LogH6)) = q11EdgeS004G039082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G039082P02LogY ^ 2) 5 0 q11EdgeS004G039082P02LogH6 q11EdgeS004G039082P02LogH5 q11EdgeS004G039082P02LogH6_exact hBridge32
theorem q11EdgeS004G039082P02LogH4_exact : hsum (q11EdgeS004G039082P02LogY ^ 2) 4 2 = q11EdgeS004G039082P02LogH4 := by
  have hBridge1 : q11EdgeS004G039082P02LogY = N3.frac (213497906851) (2412521162403) := rfl
  have hInt2 : (2412521162403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2412521162403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5820258359042322300734409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (213497906851 : Int) * (213497906851 : Int) * (5820258359042322300734409 : Int) = (45581356229758272736201 : Int) * 2412521162403 * 2412521162403 := rfl
  have hBridge6 : (q11EdgeS004G039082P02LogY * q11EdgeS004G039082P02LogY) = N3.frac (45581356229758272736201) (5820258359042322300734409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P02LogY ^ 2) = (q11EdgeS004G039082P02LogY * q11EdgeS004G039082P02LogY) := pow_two q11EdgeS004G039082P02LogY
  have hBridge8 : (q11EdgeS004G039082P02LogY ^ 2) = N3.frac (45581356229758272736201) (5820258359042322300734409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082P02LogH4 = N3.frac (2386410153908643324544604) (21340947316488515102692833) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G039082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5820258359042322300734409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (64022841949465545308078499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (45581356229758272736201 : Int) * (1 : Int) * (64022841949465545308078499 : Int) = (45581356229758272736201 : Int) * 5820258359042322300734409 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G039082P02LogY ^ 2) * q11EdgeS004G039082P02LogH5) = N3.frac (45581356229758272736201) (64022841949465545308078499) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (64022841949465545308078499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (21340947316488515102692833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 64022841949465545308078499 + (45581356229758272736201 : Int) * 9) * (21340947316488515102692833 : Int) = (2386410153908643324544604 : Int) * 9 * 64022841949465545308078499 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G039082P02LogY ^ 2) * q11EdgeS004G039082P02LogH5)) = N3.frac (2386410153908643324544604) (21340947316488515102692833) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (21340947316488515102692833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21340947316488515102692833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2386410153908643324544604 : Int) * 21340947316488515102692833 = (2386410153908643324544604 : Int) * 21340947316488515102692833 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G039082P02LogY ^ 2) * q11EdgeS004G039082P02LogH5)) = q11EdgeS004G039082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G039082P02LogY ^ 2) 4 1 q11EdgeS004G039082P02LogH5 q11EdgeS004G039082P02LogH4 q11EdgeS004G039082P02LogH5_exact hBridge32
theorem q11EdgeS004G039082P02LogH3_exact : hsum (q11EdgeS004G039082P02LogY ^ 2) 3 3 = q11EdgeS004G039082P02LogH3 := by
  have hBridge1 : q11EdgeS004G039082P02LogY = N3.frac (213497906851) (2412521162403) := rfl
  have hInt2 : (2412521162403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2412521162403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5820258359042322300734409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (213497906851 : Int) * (213497906851 : Int) * (5820258359042322300734409 : Int) = (45581356229758272736201 : Int) * 2412521162403 * 2412521162403 := rfl
  have hBridge6 : (q11EdgeS004G039082P02LogY * q11EdgeS004G039082P02LogY) = N3.frac (45581356229758272736201) (5820258359042322300734409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P02LogY ^ 2) = (q11EdgeS004G039082P02LogY * q11EdgeS004G039082P02LogY) := pow_two q11EdgeS004G039082P02LogY
  have hBridge8 : (q11EdgeS004G039082P02LogY ^ 2) = N3.frac (45581356229758272736201) (5820258359042322300734409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082P02LogH3 = N3.frac (124971257688023451509218218612553729457090890856525) (869468789060718675809619172366887304418906085534879) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G039082P02LogH4 = N3.frac (2386410153908643324544604) (21340947316488515102692833) := rfl
  have hInt19 : (5820258359042322300734409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (21340947316488515102692833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (124209827008674096544231310338126757774129440790697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (45581356229758272736201 : Int) * (2386410153908643324544604 : Int) * (124209827008674096544231310338126757774129440790697 : Int) = (108775811335622137855272610632424526137350009404 : Int) * 5820258359042322300734409 * 21340947316488515102692833 := rfl
  have hBridge23 : ((q11EdgeS004G039082P02LogY ^ 2) * q11EdgeS004G039082P02LogH4) = N3.frac (108775811335622137855272610632424526137350009404) (124209827008674096544231310338126757774129440790697) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (124209827008674096544231310338126757774129440790697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (869468789060718675809619172366887304418906085534879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 124209827008674096544231310338126757774129440790697 + (108775811335622137855272610632424526137350009404 : Int) * 7) * (869468789060718675809619172366887304418906085534879 : Int) = (124971257688023451509218218612553729457090890856525 : Int) * 7 * 124209827008674096544231310338126757774129440790697 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G039082P02LogY ^ 2) * q11EdgeS004G039082P02LogH4)) = N3.frac (124971257688023451509218218612553729457090890856525) (869468789060718675809619172366887304418906085534879) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (869468789060718675809619172366887304418906085534879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (869468789060718675809619172366887304418906085534879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (124971257688023451509218218612553729457090890856525 : Int) * 869468789060718675809619172366887304418906085534879 = (124971257688023451509218218612553729457090890856525 : Int) * 869468789060718675809619172366887304418906085534879 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G039082P02LogY ^ 2) * q11EdgeS004G039082P02LogH4)) = q11EdgeS004G039082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G039082P02LogY ^ 2) 3 2 q11EdgeS004G039082P02LogH4 q11EdgeS004G039082P02LogH3 q11EdgeS004G039082P02LogH4_exact hBridge32
theorem q11EdgeS004G039082P02LogH2_exact : hsum (q11EdgeS004G039082P02LogY ^ 2) 2 4 = q11EdgeS004G039082P02LogH2 := by
  have hBridge1 : q11EdgeS004G039082P02LogY = N3.frac (213497906851) (2412521162403) := rfl
  have hInt2 : (2412521162403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2412521162403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5820258359042322300734409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (213497906851 : Int) * (213497906851 : Int) * (5820258359042322300734409 : Int) = (45581356229758272736201 : Int) * 2412521162403 * 2412521162403 := rfl
  have hBridge6 : (q11EdgeS004G039082P02LogY * q11EdgeS004G039082P02LogY) = N3.frac (45581356229758272736201) (5820258359042322300734409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P02LogY ^ 2) = (q11EdgeS004G039082P02LogY * q11EdgeS004G039082P02LogY) := pow_two q11EdgeS004G039082P02LogY
  have hBridge8 : (q11EdgeS004G039082P02LogY ^ 2) = N3.frac (45581356229758272736201) (5820258359042322300734409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082P02LogH2 = N3.frac (5089014784532847121936464043991943238913384957135378994968755983194607759136) (25302664937285267754990786192467742179182227516464750465891891044366424757555) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G039082P02LogH3 = N3.frac (124971257688023451509218218612553729457090890856525) (869468789060718675809619172366887304418906085534879) := rfl
  have hInt19 : (5820258359042322300734409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (869468789060718675809619172366887304418906085534879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5060532987457053550998157238493548435836445503292950093178378208873284951511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (45581356229758272736201 : Int) * (124971257688023451509218218612553729457090890856525 : Int) * (5060532987457053550998157238493548435836445503292950093178378208873284951511 : Int) = (5696359415158714187661361099678960615387890768485780358075554864264561525 : Int) * 5820258359042322300734409 * 869468789060718675809619172366887304418906085534879 := rfl
  have hBridge23 : ((q11EdgeS004G039082P02LogY ^ 2) * q11EdgeS004G039082P02LogH3) = N3.frac (5696359415158714187661361099678960615387890768485780358075554864264561525) (5060532987457053550998157238493548435836445503292950093178378208873284951511) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5060532987457053550998157238493548435836445503292950093178378208873284951511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (25302664937285267754990786192467742179182227516464750465891891044366424757555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5060532987457053550998157238493548435836445503292950093178378208873284951511 + (5696359415158714187661361099678960615387890768485780358075554864264561525 : Int) * 5) * (25302664937285267754990786192467742179182227516464750465891891044366424757555 : Int) = (5089014784532847121936464043991943238913384957135378994968755983194607759136 : Int) * 5 * 5060532987457053550998157238493548435836445503292950093178378208873284951511 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G039082P02LogY ^ 2) * q11EdgeS004G039082P02LogH3)) = N3.frac (5089014784532847121936464043991943238913384957135378994968755983194607759136) (25302664937285267754990786192467742179182227516464750465891891044366424757555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (25302664937285267754990786192467742179182227516464750465891891044366424757555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (25302664937285267754990786192467742179182227516464750465891891044366424757555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5089014784532847121936464043991943238913384957135378994968755983194607759136 : Int) * 25302664937285267754990786192467742179182227516464750465891891044366424757555 = (5089014784532847121936464043991943238913384957135378994968755983194607759136 : Int) * 25302664937285267754990786192467742179182227516464750465891891044366424757555 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G039082P02LogY ^ 2) * q11EdgeS004G039082P02LogH3)) = q11EdgeS004G039082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G039082P02LogY ^ 2) 2 3 q11EdgeS004G039082P02LogH3 q11EdgeS004G039082P02LogH2 q11EdgeS004G039082P02LogH3_exact hBridge32
theorem q11EdgeS004G039082P02LogH1_exact : hsum (q11EdgeS004G039082P02LogY ^ 2) 1 5 = q11EdgeS004G039082P02LogH1 := by
  have hBridge1 : q11EdgeS004G039082P02LogY = N3.frac (213497906851) (2412521162403) := rfl
  have hInt2 : (2412521162403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2412521162403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5820258359042322300734409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (213497906851 : Int) * (213497906851 : Int) * (5820258359042322300734409 : Int) = (45581356229758272736201 : Int) * 2412521162403 * 2412521162403 := rfl
  have hBridge6 : (q11EdgeS004G039082P02LogY * q11EdgeS004G039082P02LogY) = N3.frac (45581356229758272736201) (5820258359042322300734409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P02LogY ^ 2) = (q11EdgeS004G039082P02LogY * q11EdgeS004G039082P02LogY) := pow_two q11EdgeS004G039082P02LogY
  have hBridge8 : (q11EdgeS004G039082P02LogY ^ 2) = N3.frac (45581356229758272736201) (5820258359042322300734409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082P02LogH1 = N3.frac (49321313231512850716313838581043205620256085448574574233900598034815231606831728877377990205299419001) (147268047107281657413396060446125942013390741308597820081647539878072900859356224100763771616271209995) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G039082P02LogH2 = N3.frac (5089014784532847121936464043991943238913384957135378994968755983194607759136) (25302664937285267754990786192467742179182227516464750465891891044366424757555) := rfl
  have hInt19 : (5820258359042322300734409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (25302664937285267754990786192467742179182227516464750465891891044366424757555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (147268047107281657413396060446125942013390741308597820081647539878072900859356224100763771616271209995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (45581356229758272736201 : Int) * (5089014784532847121936464043991943238913384957135378994968755983194607759136 : Int) * (147268047107281657413396060446125942013390741308597820081647539878072900859356224100763771616271209995 : Int) = (231964195752298245181818432334558282459171679041967540018084742124264653712987510456732999875682336 : Int) * 5820258359042322300734409 * 25302664937285267754990786192467742179182227516464750465891891044366424757555 := rfl
  have hBridge23 : ((q11EdgeS004G039082P02LogY ^ 2) * q11EdgeS004G039082P02LogH2) = N3.frac (231964195752298245181818432334558282459171679041967540018084742124264653712987510456732999875682336) (147268047107281657413396060446125942013390741308597820081647539878072900859356224100763771616271209995) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (147268047107281657413396060446125942013390741308597820081647539878072900859356224100763771616271209995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (147268047107281657413396060446125942013390741308597820081647539878072900859356224100763771616271209995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 147268047107281657413396060446125942013390741308597820081647539878072900859356224100763771616271209995 + (231964195752298245181818432334558282459171679041967540018084742124264653712987510456732999875682336 : Int) * 3) * (147268047107281657413396060446125942013390741308597820081647539878072900859356224100763771616271209995 : Int) = (49321313231512850716313838581043205620256085448574574233900598034815231606831728877377990205299419001 : Int) * 3 * 147268047107281657413396060446125942013390741308597820081647539878072900859356224100763771616271209995 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G039082P02LogY ^ 2) * q11EdgeS004G039082P02LogH2)) = N3.frac (49321313231512850716313838581043205620256085448574574233900598034815231606831728877377990205299419001) (147268047107281657413396060446125942013390741308597820081647539878072900859356224100763771616271209995) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (147268047107281657413396060446125942013390741308597820081647539878072900859356224100763771616271209995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (147268047107281657413396060446125942013390741308597820081647539878072900859356224100763771616271209995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (49321313231512850716313838581043205620256085448574574233900598034815231606831728877377990205299419001 : Int) * 147268047107281657413396060446125942013390741308597820081647539878072900859356224100763771616271209995 = (49321313231512850716313838581043205620256085448574574233900598034815231606831728877377990205299419001 : Int) * 147268047107281657413396060446125942013390741308597820081647539878072900859356224100763771616271209995 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G039082P02LogY ^ 2) * q11EdgeS004G039082P02LogH2)) = q11EdgeS004G039082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G039082P02LogY ^ 2) 1 4 q11EdgeS004G039082P02LogH2 q11EdgeS004G039082P02LogH1 q11EdgeS004G039082P02LogH2_exact hBridge32
theorem q11EdgeS004G039082P02LogH0_exact : hsum (q11EdgeS004G039082P02LogY ^ 2) 0 6 = q11EdgeS004G039082P02LogH0 := by
  have hBridge1 : q11EdgeS004G039082P02LogY = N3.frac (213497906851) (2412521162403) := rfl
  have hInt2 : (2412521162403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2412521162403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5820258359042322300734409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (213497906851 : Int) * (213497906851 : Int) * (5820258359042322300734409 : Int) = (45581356229758272736201 : Int) * 2412521162403 * 2412521162403 := rfl
  have hBridge6 : (q11EdgeS004G039082P02LogY * q11EdgeS004G039082P02LogY) = N3.frac (45581356229758272736201) (5820258359042322300734409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P02LogY ^ 2) = (q11EdgeS004G039082P02LogY * q11EdgeS004G039082P02LogY) := pow_two q11EdgeS004G039082P02LogY
  have hBridge8 : (q11EdgeS004G039082P02LogY ^ 2) = N3.frac (45581356229758272736201) (5820258359042322300734409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082P02LogH0 = N3.frac (859386214544119636310164909819608657177547091946276507590075146751767758979281846220652869268380408597271052860110875401173156) (857138082195994558905936225086792369998520615346425294818384306921687170163370799527503173004448150141536233984705511561217955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G039082P02LogH1 = N3.frac (49321313231512850716313838581043205620256085448574574233900598034815231606831728877377990205299419001) (147268047107281657413396060446125942013390741308597820081647539878072900859356224100763771616271209995) := rfl
  have hInt19 : (5820258359042322300734409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (147268047107281657413396060446125942013390741308597820081647539878072900859356224100763771616271209995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (857138082195994558905936225086792369998520615346425294818384306921687170163370799527503173004448150141536233984705511561217955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (45581356229758272736201 : Int) * (49321313231512850716313838581043205620256085448574574233900598034815231606831728877377990205299419001 : Int) * (857138082195994558905936225086792369998520615346425294818384306921687170163370799527503173004448150141536233984705511561217955 : Int) = (2248132348125077404228684732816287179026476599851212771690839830080588815911046693149696263932258455734818875405363839955201 : Int) * 5820258359042322300734409 * 147268047107281657413396060446125942013390741308597820081647539878072900859356224100763771616271209995 := rfl
  have hBridge23 : ((q11EdgeS004G039082P02LogY ^ 2) * q11EdgeS004G039082P02LogH1) = N3.frac (2248132348125077404228684732816287179026476599851212771690839830080588815911046693149696263932258455734818875405363839955201) (857138082195994558905936225086792369998520615346425294818384306921687170163370799527503173004448150141536233984705511561217955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (857138082195994558905936225086792369998520615346425294818384306921687170163370799527503173004448150141536233984705511561217955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (857138082195994558905936225086792369998520615346425294818384306921687170163370799527503173004448150141536233984705511561217955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 857138082195994558905936225086792369998520615346425294818384306921687170163370799527503173004448150141536233984705511561217955 + (2248132348125077404228684732816287179026476599851212771690839830080588815911046693149696263932258455734818875405363839955201 : Int) * 1) * (857138082195994558905936225086792369998520615346425294818384306921687170163370799527503173004448150141536233984705511561217955 : Int) = (859386214544119636310164909819608657177547091946276507590075146751767758979281846220652869268380408597271052860110875401173156 : Int) * 1 * 857138082195994558905936225086792369998520615346425294818384306921687170163370799527503173004448150141536233984705511561217955 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G039082P02LogY ^ 2) * q11EdgeS004G039082P02LogH1)) = N3.frac (859386214544119636310164909819608657177547091946276507590075146751767758979281846220652869268380408597271052860110875401173156) (857138082195994558905936225086792369998520615346425294818384306921687170163370799527503173004448150141536233984705511561217955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (857138082195994558905936225086792369998520615346425294818384306921687170163370799527503173004448150141536233984705511561217955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (857138082195994558905936225086792369998520615346425294818384306921687170163370799527503173004448150141536233984705511561217955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (859386214544119636310164909819608657177547091946276507590075146751767758979281846220652869268380408597271052860110875401173156 : Int) * 857138082195994558905936225086792369998520615346425294818384306921687170163370799527503173004448150141536233984705511561217955 = (859386214544119636310164909819608657177547091946276507590075146751767758979281846220652869268380408597271052860110875401173156 : Int) * 857138082195994558905936225086792369998520615346425294818384306921687170163370799527503173004448150141536233984705511561217955 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G039082P02LogY ^ 2) * q11EdgeS004G039082P02LogH1)) = q11EdgeS004G039082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G039082P02LogY ^ 2) 0 5 q11EdgeS004G039082P02LogH1 q11EdgeS004G039082P02LogH0 q11EdgeS004G039082P02LogH1_exact hBridge32
theorem q11EdgeS004G039082P02LogP0_exact : (q11EdgeS004G039082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G039082P02LogP0 := by
  have hBridge1 : q11EdgeS004G039082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G039082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G039082P02LogP1_exact : (q11EdgeS004G039082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G039082P02LogP1 := by
  have hBridge1 : q11EdgeS004G039082P02LogP1 = N3.frac (45581356229758272736201) (5820258359042322300734409) := rfl
  have hBridge2 : q11EdgeS004G039082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G039082P02LogY = N3.frac (213497906851) (2412521162403) := rfl
  have hInt4 : (2412521162403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2412521162403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5820258359042322300734409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (213497906851 : Int) * (213497906851 : Int) * (5820258359042322300734409 : Int) = (45581356229758272736201 : Int) * 2412521162403 * 2412521162403 := rfl
  have hBridge8 : (q11EdgeS004G039082P02LogY * q11EdgeS004G039082P02LogY) = N3.frac (45581356229758272736201) (5820258359042322300734409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082P02LogY ^ 2) = (q11EdgeS004G039082P02LogY * q11EdgeS004G039082P02LogY) := pow_two q11EdgeS004G039082P02LogY
  have hBridge10 : (q11EdgeS004G039082P02LogY ^ 2) = N3.frac (45581356229758272736201) (5820258359042322300734409) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5820258359042322300734409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5820258359042322300734409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (45581356229758272736201 : Int) * (5820258359042322300734409 : Int) = (45581356229758272736201 : Int) * 1 * 5820258359042322300734409 := rfl
  have hBridge15 : (q11EdgeS004G039082P02LogP0 * (q11EdgeS004G039082P02LogY ^ 2)) = N3.frac (45581356229758272736201) (5820258359042322300734409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5820258359042322300734409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5820258359042322300734409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (45581356229758272736201 : Int) * 5820258359042322300734409 = (45581356229758272736201 : Int) * 5820258359042322300734409 := rfl
  have hBridge19 : (q11EdgeS004G039082P02LogP0 * (q11EdgeS004G039082P02LogY ^ 2)) = q11EdgeS004G039082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082P02LogY ^ 2) 0 q11EdgeS004G039082P02LogP0 q11EdgeS004G039082P02LogP1 q11EdgeS004G039082P02LogP0_exact hBridge19
theorem q11EdgeS004G039082P02LogP2_exact : (q11EdgeS004G039082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G039082P02LogP2 := by
  have hBridge1 : q11EdgeS004G039082P02LogP2 = N3.frac (2077660035744123299856607627834523751335912401) (33875407366002026330244902819489115756580756579281) := rfl
  have hBridge2 : q11EdgeS004G039082P02LogP1 = N3.frac (45581356229758272736201) (5820258359042322300734409) := rfl
  have hBridge3 : q11EdgeS004G039082P02LogY = N3.frac (213497906851) (2412521162403) := rfl
  have hInt4 : (2412521162403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2412521162403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5820258359042322300734409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (213497906851 : Int) * (213497906851 : Int) * (5820258359042322300734409 : Int) = (45581356229758272736201 : Int) * 2412521162403 * 2412521162403 := rfl
  have hBridge8 : (q11EdgeS004G039082P02LogY * q11EdgeS004G039082P02LogY) = N3.frac (45581356229758272736201) (5820258359042322300734409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082P02LogY ^ 2) = (q11EdgeS004G039082P02LogY * q11EdgeS004G039082P02LogY) := pow_two q11EdgeS004G039082P02LogY
  have hBridge10 : (q11EdgeS004G039082P02LogY ^ 2) = N3.frac (45581356229758272736201) (5820258359042322300734409) := hBridge9.trans hBridge8
  have hInt11 : (5820258359042322300734409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5820258359042322300734409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (33875407366002026330244902819489115756580756579281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (45581356229758272736201 : Int) * (45581356229758272736201 : Int) * (33875407366002026330244902819489115756580756579281 : Int) = (2077660035744123299856607627834523751335912401 : Int) * 5820258359042322300734409 * 5820258359042322300734409 := rfl
  have hBridge15 : (q11EdgeS004G039082P02LogP1 * (q11EdgeS004G039082P02LogY ^ 2)) = N3.frac (2077660035744123299856607627834523751335912401) (33875407366002026330244902819489115756580756579281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (33875407366002026330244902819489115756580756579281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (33875407366002026330244902819489115756580756579281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2077660035744123299856607627834523751335912401 : Int) * 33875407366002026330244902819489115756580756579281 = (2077660035744123299856607627834523751335912401 : Int) * 33875407366002026330244902819489115756580756579281 := rfl
  have hBridge19 : (q11EdgeS004G039082P02LogP1 * (q11EdgeS004G039082P02LogY ^ 2)) = q11EdgeS004G039082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082P02LogY ^ 2) 1 q11EdgeS004G039082P02LogP1 q11EdgeS004G039082P02LogP2 q11EdgeS004G039082P02LogP1_exact hBridge19
theorem q11EdgeS004G039082P02LogP3_exact : (q11EdgeS004G039082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G039082P02LogP3 := by
  have hBridge1 : q11EdgeS004G039082P02LogP3 = N3.frac (94702562213585190184262180741492270031111370004096901054381117528601) (197163622887937151337590541759488900097523850777647406227729021124933179929) := rfl
  have hBridge2 : q11EdgeS004G039082P02LogP2 = N3.frac (2077660035744123299856607627834523751335912401) (33875407366002026330244902819489115756580756579281) := rfl
  have hBridge3 : q11EdgeS004G039082P02LogY = N3.frac (213497906851) (2412521162403) := rfl
  have hInt4 : (2412521162403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2412521162403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5820258359042322300734409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (213497906851 : Int) * (213497906851 : Int) * (5820258359042322300734409 : Int) = (45581356229758272736201 : Int) * 2412521162403 * 2412521162403 := rfl
  have hBridge8 : (q11EdgeS004G039082P02LogY * q11EdgeS004G039082P02LogY) = N3.frac (45581356229758272736201) (5820258359042322300734409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082P02LogY ^ 2) = (q11EdgeS004G039082P02LogY * q11EdgeS004G039082P02LogY) := pow_two q11EdgeS004G039082P02LogY
  have hBridge10 : (q11EdgeS004G039082P02LogY ^ 2) = N3.frac (45581356229758272736201) (5820258359042322300734409) := hBridge9.trans hBridge8
  have hInt11 : (33875407366002026330244902819489115756580756579281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5820258359042322300734409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (197163622887937151337590541759488900097523850777647406227729021124933179929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2077660035744123299856607627834523751335912401 : Int) * (45581356229758272736201 : Int) * (197163622887937151337590541759488900097523850777647406227729021124933179929 : Int) = (94702562213585190184262180741492270031111370004096901054381117528601 : Int) * 33875407366002026330244902819489115756580756579281 * 5820258359042322300734409 := rfl
  have hBridge15 : (q11EdgeS004G039082P02LogP2 * (q11EdgeS004G039082P02LogY ^ 2)) = N3.frac (94702562213585190184262180741492270031111370004096901054381117528601) (197163622887937151337590541759488900097523850777647406227729021124933179929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (197163622887937151337590541759488900097523850777647406227729021124933179929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (197163622887937151337590541759488900097523850777647406227729021124933179929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (94702562213585190184262180741492270031111370004096901054381117528601 : Int) * 197163622887937151337590541759488900097523850777647406227729021124933179929 = (94702562213585190184262180741492270031111370004096901054381117528601 : Int) * 197163622887937151337590541759488900097523850777647406227729021124933179929 := rfl
  have hBridge19 : (q11EdgeS004G039082P02LogP2 * (q11EdgeS004G039082P02LogY ^ 2)) = q11EdgeS004G039082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082P02LogY ^ 2) 2 q11EdgeS004G039082P02LogP2 q11EdgeS004G039082P02LogP3 q11EdgeS004G039082P02LogP2_exact hBridge19
theorem q11EdgeS004G039082P02LogP4_exact : (q11EdgeS004G039082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G039082P02LogP4 := by
  have hBridge1 : q11EdgeS004G039082P02LogP4 = N3.frac (4316671224128271708002509283445373972497162819577347606324679692944728608892709443145584801) (1147543224212584343481008263216565781922525256950112883753097713335632993709269278707250168438476961) := rfl
  have hBridge2 : q11EdgeS004G039082P02LogP3 = N3.frac (94702562213585190184262180741492270031111370004096901054381117528601) (197163622887937151337590541759488900097523850777647406227729021124933179929) := rfl
  have hBridge3 : q11EdgeS004G039082P02LogY = N3.frac (213497906851) (2412521162403) := rfl
  have hInt4 : (2412521162403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2412521162403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5820258359042322300734409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (213497906851 : Int) * (213497906851 : Int) * (5820258359042322300734409 : Int) = (45581356229758272736201 : Int) * 2412521162403 * 2412521162403 := rfl
  have hBridge8 : (q11EdgeS004G039082P02LogY * q11EdgeS004G039082P02LogY) = N3.frac (45581356229758272736201) (5820258359042322300734409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082P02LogY ^ 2) = (q11EdgeS004G039082P02LogY * q11EdgeS004G039082P02LogY) := pow_two q11EdgeS004G039082P02LogY
  have hBridge10 : (q11EdgeS004G039082P02LogY ^ 2) = N3.frac (45581356229758272736201) (5820258359042322300734409) := hBridge9.trans hBridge8
  have hInt11 : (197163622887937151337590541759488900097523850777647406227729021124933179929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5820258359042322300734409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1147543224212584343481008263216565781922525256950112883753097713335632993709269278707250168438476961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (94702562213585190184262180741492270031111370004096901054381117528601 : Int) * (45581356229758272736201 : Int) * (1147543224212584343481008263216565781922525256950112883753097713335632993709269278707250168438476961 : Int) = (4316671224128271708002509283445373972497162819577347606324679692944728608892709443145584801 : Int) * 197163622887937151337590541759488900097523850777647406227729021124933179929 * 5820258359042322300734409 := rfl
  have hBridge15 : (q11EdgeS004G039082P02LogP3 * (q11EdgeS004G039082P02LogY ^ 2)) = N3.frac (4316671224128271708002509283445373972497162819577347606324679692944728608892709443145584801) (1147543224212584343481008263216565781922525256950112883753097713335632993709269278707250168438476961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1147543224212584343481008263216565781922525256950112883753097713335632993709269278707250168438476961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1147543224212584343481008263216565781922525256950112883753097713335632993709269278707250168438476961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4316671224128271708002509283445373972497162819577347606324679692944728608892709443145584801 : Int) * 1147543224212584343481008263216565781922525256950112883753097713335632993709269278707250168438476961 = (4316671224128271708002509283445373972497162819577347606324679692944728608892709443145584801 : Int) * 1147543224212584343481008263216565781922525256950112883753097713335632993709269278707250168438476961 := rfl
  have hBridge19 : (q11EdgeS004G039082P02LogP3 * (q11EdgeS004G039082P02LogY ^ 2)) = q11EdgeS004G039082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082P02LogY ^ 2) 3 q11EdgeS004G039082P02LogP3 q11EdgeS004G039082P02LogP4 q11EdgeS004G039082P02LogP3_exact hBridge19
theorem q11EdgeS004G039082P02LogP5_exact : (q11EdgeS004G039082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G039082P02LogP5 := by
  have hBridge1 : q11EdgeS004G039082P02LogP5 = N3.frac (196759728793737466812964510393631361925050054765610269034755997978241925373630306246335562293203549060446548081001) (6678998043085671887578723831845135350637822976725391907675721872117042884389902333980544205229466104998983641439263726451049) := rfl
  have hBridge2 : q11EdgeS004G039082P02LogP4 = N3.frac (4316671224128271708002509283445373972497162819577347606324679692944728608892709443145584801) (1147543224212584343481008263216565781922525256950112883753097713335632993709269278707250168438476961) := rfl
  have hBridge3 : q11EdgeS004G039082P02LogY = N3.frac (213497906851) (2412521162403) := rfl
  have hInt4 : (2412521162403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2412521162403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5820258359042322300734409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (213497906851 : Int) * (213497906851 : Int) * (5820258359042322300734409 : Int) = (45581356229758272736201 : Int) * 2412521162403 * 2412521162403 := rfl
  have hBridge8 : (q11EdgeS004G039082P02LogY * q11EdgeS004G039082P02LogY) = N3.frac (45581356229758272736201) (5820258359042322300734409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082P02LogY ^ 2) = (q11EdgeS004G039082P02LogY * q11EdgeS004G039082P02LogY) := pow_two q11EdgeS004G039082P02LogY
  have hBridge10 : (q11EdgeS004G039082P02LogY ^ 2) = N3.frac (45581356229758272736201) (5820258359042322300734409) := hBridge9.trans hBridge8
  have hInt11 : (1147543224212584343481008263216565781922525256950112883753097713335632993709269278707250168438476961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5820258359042322300734409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6678998043085671887578723831845135350637822976725391907675721872117042884389902333980544205229466104998983641439263726451049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4316671224128271708002509283445373972497162819577347606324679692944728608892709443145584801 : Int) * (45581356229758272736201 : Int) * (6678998043085671887578723831845135350637822976725391907675721872117042884389902333980544205229466104998983641439263726451049 : Int) = (196759728793737466812964510393631361925050054765610269034755997978241925373630306246335562293203549060446548081001 : Int) * 1147543224212584343481008263216565781922525256950112883753097713335632993709269278707250168438476961 * 5820258359042322300734409 := rfl
  have hBridge15 : (q11EdgeS004G039082P02LogP4 * (q11EdgeS004G039082P02LogY ^ 2)) = N3.frac (196759728793737466812964510393631361925050054765610269034755997978241925373630306246335562293203549060446548081001) (6678998043085671887578723831845135350637822976725391907675721872117042884389902333980544205229466104998983641439263726451049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6678998043085671887578723831845135350637822976725391907675721872117042884389902333980544205229466104998983641439263726451049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6678998043085671887578723831845135350637822976725391907675721872117042884389902333980544205229466104998983641439263726451049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (196759728793737466812964510393631361925050054765610269034755997978241925373630306246335562293203549060446548081001 : Int) * 6678998043085671887578723831845135350637822976725391907675721872117042884389902333980544205229466104998983641439263726451049 = (196759728793737466812964510393631361925050054765610269034755997978241925373630306246335562293203549060446548081001 : Int) * 6678998043085671887578723831845135350637822976725391907675721872117042884389902333980544205229466104998983641439263726451049 := rfl
  have hBridge19 : (q11EdgeS004G039082P02LogP4 * (q11EdgeS004G039082P02LogY ^ 2)) = q11EdgeS004G039082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082P02LogY ^ 2) 4 q11EdgeS004G039082P02LogP4 q11EdgeS004G039082P02LogP5 q11EdgeS004G039082P02LogP4_exact hBridge19
theorem q11EdgeS004G039082P02LogP6_exact : (q11EdgeS004G039082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G039082P02LogP6 := by
  have hBridge1 : q11EdgeS004G039082P02LogP6 = N3.frac (8968575289817973477032394657900201151208618901298674607164745324359217165353634840781182192327557563680971699265391874661514934053017201) (38873494190296694520595376658001337646949487524320077841295014475996490423544318022989492265087140179940806748145098952756490874904338465171888445041) := rfl
  have hBridge2 : q11EdgeS004G039082P02LogP5 = N3.frac (196759728793737466812964510393631361925050054765610269034755997978241925373630306246335562293203549060446548081001) (6678998043085671887578723831845135350637822976725391907675721872117042884389902333980544205229466104998983641439263726451049) := rfl
  have hBridge3 : q11EdgeS004G039082P02LogY = N3.frac (213497906851) (2412521162403) := rfl
  have hInt4 : (2412521162403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2412521162403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5820258359042322300734409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (213497906851 : Int) * (213497906851 : Int) * (5820258359042322300734409 : Int) = (45581356229758272736201 : Int) * 2412521162403 * 2412521162403 := rfl
  have hBridge8 : (q11EdgeS004G039082P02LogY * q11EdgeS004G039082P02LogY) = N3.frac (45581356229758272736201) (5820258359042322300734409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082P02LogY ^ 2) = (q11EdgeS004G039082P02LogY * q11EdgeS004G039082P02LogY) := pow_two q11EdgeS004G039082P02LogY
  have hBridge10 : (q11EdgeS004G039082P02LogY ^ 2) = N3.frac (45581356229758272736201) (5820258359042322300734409) := hBridge9.trans hBridge8
  have hInt11 : (6678998043085671887578723831845135350637822976725391907675721872117042884389902333980544205229466104998983641439263726451049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5820258359042322300734409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (38873494190296694520595376658001337646949487524320077841295014475996490423544318022989492265087140179940806748145098952756490874904338465171888445041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (196759728793737466812964510393631361925050054765610269034755997978241925373630306246335562293203549060446548081001 : Int) * (45581356229758272736201 : Int) * (38873494190296694520595376658001337646949487524320077841295014475996490423544318022989492265087140179940806748145098952756490874904338465171888445041 : Int) = (8968575289817973477032394657900201151208618901298674607164745324359217165353634840781182192327557563680971699265391874661514934053017201 : Int) * 6678998043085671887578723831845135350637822976725391907675721872117042884389902333980544205229466104998983641439263726451049 * 5820258359042322300734409 := rfl
  have hBridge15 : (q11EdgeS004G039082P02LogP5 * (q11EdgeS004G039082P02LogY ^ 2)) = N3.frac (8968575289817973477032394657900201151208618901298674607164745324359217165353634840781182192327557563680971699265391874661514934053017201) (38873494190296694520595376658001337646949487524320077841295014475996490423544318022989492265087140179940806748145098952756490874904338465171888445041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (38873494190296694520595376658001337646949487524320077841295014475996490423544318022989492265087140179940806748145098952756490874904338465171888445041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (38873494190296694520595376658001337646949487524320077841295014475996490423544318022989492265087140179940806748145098952756490874904338465171888445041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8968575289817973477032394657900201151208618901298674607164745324359217165353634840781182192327557563680971699265391874661514934053017201 : Int) * 38873494190296694520595376658001337646949487524320077841295014475996490423544318022989492265087140179940806748145098952756490874904338465171888445041 = (8968575289817973477032394657900201151208618901298674607164745324359217165353634840781182192327557563680971699265391874661514934053017201 : Int) * 38873494190296694520595376658001337646949487524320077841295014475996490423544318022989492265087140179940806748145098952756490874904338465171888445041 := rfl
  have hBridge19 : (q11EdgeS004G039082P02LogP5 * (q11EdgeS004G039082P02LogY ^ 2)) = q11EdgeS004G039082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082P02LogY ^ 2) 5 q11EdgeS004G039082P02LogP5 q11EdgeS004G039082P02LogP6 q11EdgeS004G039082P02LogP5_exact hBridge19
def q11EdgeS004G039082P02LogPositive : QI := ⟨((239309511479 : Rat) / 274877906944), ((478619022959 : Rat) / 549755813888)⟩
theorem q11EdgeS004G039082P02LogPositive_exact : logPos q11EdgeS004G039082P02LogArgument q11EdgeS004G039082P02LogK = q11EdgeS004G039082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G039082P02LogArgument q11EdgeS004G039082P02LogK q11EdgeS004G039082P02LogDown q11EdgeS004G039082P02LogUp q11EdgeS004G039082P02LogY q11EdgeS004G039082P02LogH0 q11EdgeS004G039082P02LogP6 q11EdgeS004G039082P02LogPositive
    q11EdgeS004G039082P02LogDown_exact q11EdgeS004G039082P02LogUp_exact q11EdgeS004G039082P02LogY_exact q11EdgeS004G039082P02LogH0_exact q11EdgeS004G039082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G039082P02LogDown = N3.frac (1313009534627) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G039082P02LogUp = N3.frac (328252383657) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G039082P02LogY = N3.frac (213497906851) (2412521162403) := rfl
  have hBridge7 : q11EdgeS004G039082P02LogH0 = N3.frac (859386214544119636310164909819608657177547091946276507590075146751767758979281846220652869268380408597271052860110875401173156) (857138082195994558905936225086792369998520615346425294818384306921687170163370799527503173004448150141536233984705511561217955) := rfl
  have hBridge8 : q11EdgeS004G039082P02LogP6 = N3.frac (8968575289817973477032394657900201151208618901298674607164745324359217165353634840781182192327557563680971699265391874661514934053017201) (38873494190296694520595376658001337646949487524320077841295014475996490423544318022989492265087140179940806748145098952756490874904338465171888445041) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1313009534627 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1313009534626 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G039082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2412521162403 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2412521162402 rfl
  have hInt15 : (0 : Int) * 2412521162403 ≤ (213497906851 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 213497906851 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G039082P02LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2412521162403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (857138082195994558905936225086792369998520615346425294818384306921687170163370799527503173004448150141536233984705511561217955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2067863762399358952122412517683374178031542218325916792786050480909082250452466980688799438104962061069002064184924733275310296091034545865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (213497906851 : Int) * (859386214544119636310164909819608657177547091946276507590075146751767758979281846220652869268380408597271052860110875401173156 : Int) * (2067863762399358952122412517683374178031542218325916792786050480909082250452466980688799438104962061069002064184924733275310296091034545865 : Int) = (183477157981773955542747585261115624303365141605012074113755458173299068226143734443292252675466560994333494816326648809931733715809691756 : Int) * 2412521162403 * 857138082195994558905936225086792369998520615346425294818384306921687170163370799527503173004448150141536233984705511561217955 := rfl
  have hBridge21 : (q11EdgeS004G039082P02LogY * q11EdgeS004G039082P02LogH0) = N3.frac (183477157981773955542747585261115624303365141605012074113755458173299068226143734443292252675466560994333494816326648809931733715809691756) (2067863762399358952122412517683374178031542218325916792786050480909082250452466980688799438104962061069002064184924733275310296091034545865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (2067863762399358952122412517683374178031542218325916792786050480909082250452466980688799438104962061069002064184924733275310296091034545865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2067863762399358952122412517683374178031542218325916792786050480909082250452466980688799438104962061069002064184924733275310296091034545865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (183477157981773955542747585261115624303365141605012074113755458173299068226143734443292252675466560994333494816326648809931733715809691756 : Int) * (2067863762399358952122412517683374178031542218325916792786050480909082250452466980688799438104962061069002064184924733275310296091034545865 : Int) = (366954315963547911085495170522231248606730283210024148227510916346598136452287468886584505350933121988666989632653297619863467431619383512 : Int) * 1 * 2067863762399358952122412517683374178031542218325916792786050480909082250452466980688799438104962061069002064184924733275310296091034545865 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G039082P02LogY * q11EdgeS004G039082P02LogH0)) = N3.frac (366954315963547911085495170522231248606730283210024148227510916346598136452287468886584505350933121988666989632653297619863467431619383512) (2067863762399358952122412517683374178031542218325916792786050480909082250452466980688799438104962061069002064184924733275310296091034545865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2412521162403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (38873494190296694520595376658001337646949487524320077841295014475996490423544318022989492265087140179940806748145098952756490874904338465171888445041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (93783127390640848748275358918589000490747462469197820925912491278479765018357595916008512756422804840997801679768600589611547346527477095424229242628957500993523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (213497906851 : Int) * (8968575289817973477032394657900201151208618901298674607164745324359217165353634840781182192327557563680971699265391874661514934053017201 : Int) * (93783127390640848748275358918589000490747462469197820925912491278479765018357595916008512756422804840997801679768600589611547346527477095424229242628957500993523 : Int) = (1914772051811738030145050782581847156634900684257822394210217814471181927631950595711369051771208851611100596530929819584496382544996474274598744051 : Int) * 2412521162403 * 38873494190296694520595376658001337646949487524320077841295014475996490423544318022989492265087140179940806748145098952756490874904338465171888445041 := rfl
  have hBridge31 : (q11EdgeS004G039082P02LogY * q11EdgeS004G039082P02LogP6) = N3.frac (1914772051811738030145050782581847156634900684257822394210217814471181927631950595711369051771208851611100596530929819584496382544996474274598744051) (93783127390640848748275358918589000490747462469197820925912491278479765018357595916008512756422804840997801679768600589611547346527477095424229242628957500993523) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2412521162403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2412521162403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5820258359042322300734409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (213497906851 : Int) * (213497906851 : Int) * (5820258359042322300734409 : Int) = (45581356229758272736201 : Int) * 2412521162403 * 2412521162403 := rfl
  have hBridge36 : (q11EdgeS004G039082P02LogY * q11EdgeS004G039082P02LogY) = N3.frac (45581356229758272736201) (5820258359042322300734409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G039082P02LogY ^ 2) = (q11EdgeS004G039082P02LogY * q11EdgeS004G039082P02LogY) := pow_two q11EdgeS004G039082P02LogY
  have hBridge38 : (q11EdgeS004G039082P02LogY ^ 2) = N3.frac (45581356229758272736201) (5820258359042322300734409) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5820258359042322300734409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5820258359042322300734409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5820258359042322300734409 - (45581356229758272736201 : Int) * 1) * (5820258359042322300734409 : Int) = (5774677002812564027998208 : Int) * 1 * 5820258359042322300734409 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G039082P02LogY ^ 2)) = N3.frac (5774677002812564027998208) (5820258359042322300734409) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (93783127390640848748275358918589000490747462469197820925912491278479765018357595916008512756422804840997801679768600589611547346527477095424229242628957500993523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5820258359042322300734409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (93048664781899030040188574785833710624755487269554896831027026447796507553509715898419432866399416684823346122147056702962855800249610953873018384061974106341376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5774677002812564027998208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1914772051811738030145050782581847156634900684257822394210217814471181927631950595711369051771208851611100596530929819584496382544996474274598744051 : Int) * 5820258359042322300734409 * (93048664781899030040188574785833710624755487269554896831027026447796507553509715898419432866399416684823346122147056702962855800249610953873018384061974106341376 : Int) = (1914772051811738030145050782581847156634900684257822394210217814471181927631950595711369051771208851611100596530929819584496382544996474274598744051 : Int) * 93783127390640848748275358918589000490747462469197820925912491278479765018357595916008512756422804840997801679768600589611547346527477095424229242628957500993523 * (5774677002812564027998208 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G039082P02LogY * q11EdgeS004G039082P02LogP6) / ((1 : Rat) - (q11EdgeS004G039082P02LogY ^ 2))) = N3.frac (1914772051811738030145050782581847156634900684257822394210217814471181927631950595711369051771208851611100596530929819584496382544996474274598744051) (93048664781899030040188574785833710624755487269554896831027026447796507553509715898419432866399416684823346122147056702962855800249610953873018384061974106341376) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (93048664781899030040188574785833710624755487269554896831027026447796507553509715898419432866399416684823346122147056702962855800249610953873018384061974106341376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (46524332390949515020094287392916855312377743634777448415513513223898253776754857949209716433199708342411673061073528351481427900124805476936509192030987053170688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (1914772051811738030145050782581847156634900684257822394210217814471181927631950595711369051771208851611100596530929819584496382544996474274598744051 : Int) * (46524332390949515020094287392916855312377743634777448415513513223898253776754857949209716433199708342411673061073528351481427900124805476936509192030987053170688 : Int) = (1914772051811738030145050782581847156634900684257822394210217814471181927631950595711369051771208851611100596530929819584496382544996474274598744051 : Int) * 1 * 93048664781899030040188574785833710624755487269554896831027026447796507553509715898419432866399416684823346122147056702962855800249610953873018384061974106341376 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G039082P02LogY * q11EdgeS004G039082P02LogP6) / ((1 : Rat) - (q11EdgeS004G039082P02LogY ^ 2)))) = N3.frac (1914772051811738030145050782581847156634900684257822394210217814471181927631950595711369051771208851611100596530929819584496382544996474274598744051) (46524332390949515020094287392916855312377743634777448415513513223898253776754857949209716433199708342411673061073528351481427900124805476936509192030987053170688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS004G039082P02LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G039082P02LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS004G039082P02LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G039082P02LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((328252383657 : Int) * 1099511627776 - (1313009534627 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS004G039082P02LogUp - q11EdgeS004G039082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1313009534627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1313009534627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1313009534627 : Int) = (1 : Int) * 1099511627776 * (1313009534627 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G039082P02LogUp - q11EdgeS004G039082P02LogDown) / q11EdgeS004G039082P02LogDown) = N3.frac (1) (1313009534627) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (2067863762399358952122412517683374178031542218325916792786050480909082250452466980688799438104962061069002064184924733275310296091034545865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (46524332390949515020094287392916855312377743634777448415513513223898253776754857949209716433199708342411673061073528351481427900124805476936509192030987053170688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (365548325928889046586455115230061006025825128558965666121891889616343422531645312458076343403711994118948859765577722761639790643837757318786857937386326846341120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((366954315963547911085495170522231248606730283210024148227510916346598136452287468886584505350933121988666989632653297619863467431619383512 : Int) * 46524332390949515020094287392916855312377743634777448415513513223898253776754857949209716433199708342411673061073528351481427900124805476936509192030987053170688 - (1914772051811738030145050782581847156634900684257822394210217814471181927631950595711369051771208851611100596530929819584496382544996474274598744051 : Int) * 2067863762399358952122412517683374178031542218325916792786050480909082250452466980688799438104962061069002064184924733275310296091034545865) * (365548325928889046586455115230061006025825128558965666121891889616343422531645312458076343403711994118948859765577722761639790643837757318786857937386326846341120 : Int) = (64868652535010939123915890221555174131579381051105567404968415584988830538621648157191707767303024563800760340545295637052549317338136674783464513000598899686941 : Int) * 2067863762399358952122412517683374178031542218325916792786050480909082250452466980688799438104962061069002064184924733275310296091034545865 * 46524332390949515020094287392916855312377743634777448415513513223898253776754857949209716433199708342411673061073528351481427900124805476936509192030987053170688 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G039082P02LogY * q11EdgeS004G039082P02LogH0)) - ((2 : Rat) * ((q11EdgeS004G039082P02LogY * q11EdgeS004G039082P02LogP6) / ((1 : Rat) - (q11EdgeS004G039082P02LogY ^ 2))))) = N3.frac (64868652535010939123915890221555174131579381051105567404968415584988830538621648157191707767303024563800760340545295637052549317338136674783464513000598899686941) (365548325928889046586455115230061006025825128558965666121891889616343422531645312458076343403711994118948859765577722761639790643837757318786857937386326846341120) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G039082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (365548325928889046586455115230061006025825128558965666121891889616343422531645312458076343403711994118948859765577722761639790643837757318786857937386326846341120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (34861404984368233355184089205747700312216294151207510578335942231783239606060534711654314365740966236014257408674022937931040825256133777502713960398323712000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((64868652535010939123915890221555174131579381051105567404968415584988830538621648157191707767303024563800760340545295637052549317338136674783464513000598899686941 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 365548325928889046586455115230061006025825128558965666121891889616343422531645312458076343403711994118948859765577722761639790643837757318786857937386326846341120) * (34861404984368233355184089205747700312216294151207510578335942231783239606060534711654314365740966236014257408674022937931040825256133777502713960398323712000000000000000000000 : Int) = (30350441361525376583797838274933028109075734638577178544794382894852716860449436607107267129967956330044384626823411829408716434043245205706383779485322131977995953014485574029 : Int) * 365548325928889046586455115230061006025825128558965666121891889616343422531645312458076343403711994118948859765577722761639790643837757318786857937386326846341120 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G039082P02LogY * q11EdgeS004G039082P02LogH0)) - ((2 : Rat) * ((q11EdgeS004G039082P02LogY * q11EdgeS004G039082P02LogP6) / ((1 : Rat) - (q11EdgeS004G039082P02LogY ^ 2))))) + ((q11EdgeS004G039082P02LogK : Rat) * L2.lo)) = N3.frac (30350441361525376583797838274933028109075734638577178544794382894852716860449436607107267129967956330044384626823411829408716434043245205706383779485322131977995953014485574029) (34861404984368233355184089205747700312216294151207510578335942231783239606060534711654314365740966236014257408674022937931040825256133777502713960398323712000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (2067863762399358952122412517683374178031542218325916792786050480909082250452466980688799438104962061069002064184924733275310296091034545865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (46524332390949515020094287392916855312377743634777448415513513223898253776754857949209716433199708342411673061073528351481427900124805476936509192030987053170688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2558838281502223326105185806610427042180775899912759662853243227314403957721517187206534403825983958832642018359044059331478534506864301231508005561704287924387840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((366954315963547911085495170522231248606730283210024148227510916346598136452287468886584505350933121988666989632653297619863467431619383512 : Int) * 46524332390949515020094287392916855312377743634777448415513513223898253776754857949209716433199708342411673061073528351481427900124805476936509192030987053170688 + (1914772051811738030145050782581847156634900684257822394210217814471181927631950595711369051771208851611100596530929819584496382544996474274598744051 : Int) * 2067863762399358952122412517683374178031542218325916792786050480909082250452466980688799438104962061069002064184924733275310296091034545865) * (2558838281502223326105185806610427042180775899912759662853243227314403957721517187206534403825983958832642018359044059331478534506864301231508005561704287924387840 : Int) = (454080567745287198793110522734202174507139670544968810910047269558284937729943367112381468936649422542300155357494290524986247501521251325564201203174398159654197 : Int) * 2067863762399358952122412517683374178031542218325916792786050480909082250452466980688799438104962061069002064184924733275310296091034545865 * 46524332390949515020094287392916855312377743634777448415513513223898253776754857949209716433199708342411673061073528351481427900124805476936509192030987053170688 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G039082P02LogY * q11EdgeS004G039082P02LogH0)) + ((2 : Rat) * ((q11EdgeS004G039082P02LogY * q11EdgeS004G039082P02LogP6) / ((1 : Rat) - (q11EdgeS004G039082P02LogY ^ 2))))) = N3.frac (454080567745287198793110522734202174507139670544968810910047269558284937729943367112381468936649422542300155357494290524986247501521251325564201203174398159654197) (2558838281502223326105185806610427042180775899912759662853243227314403957721517187206534403825983958832642018359044059331478534506864301231508005561704287924387840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (2558838281502223326105185806610427042180775899912759662853243227314403957721517187206534403825983958832642018359044059331478534506864301231508005561704287924387840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1313009534627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2558838281502223326105185806610427042180775899912759662853243227314403957721517187206534403825983958832642018359044059331478534506864301231508005561704287924387840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((454080567745287198793110522734202174507139670544968810910047269558284937729943367112381468936649422542300155357494290524986247501521251325564201203174398159654197 : Int) * 1313009534627 + (1 : Int) * 2558838281502223326105185806610427042180775899912759662853243227314403957721517187206534403825983958832642018359044059331478534506864301231508005561704287924387840) * (2558838281502223326105185806610427042180775899912759662853243227314403957721517187206534403825983958832642018359044059331478534506864301231508005561704287924387840 : Int) = (454080567747236033294323142332625344310565560653876994056284293630162415151403755087344835750179737251913281925930321134912993750804319087512669137520576799608117 : Int) * 2558838281502223326105185806610427042180775899912759662853243227314403957721517187206534403825983958832642018359044059331478534506864301231508005561704287924387840 * 1313009534627 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G039082P02LogY * q11EdgeS004G039082P02LogH0)) + ((2 : Rat) * ((q11EdgeS004G039082P02LogY * q11EdgeS004G039082P02LogP6) / ((1 : Rat) - (q11EdgeS004G039082P02LogY ^ 2))))) + ((q11EdgeS004G039082P02LogUp - q11EdgeS004G039082P02LogDown) / q11EdgeS004G039082P02LogDown)) = N3.frac (454080567747236033294323142332625344310565560653876994056284293630162415151403755087344835750179737251913281925930321134912993750804319087512669137520576799608117) (2558838281502223326105185806610427042180775899912759662853243227314403957721517187206534403825983958832642018359044059331478534506864301231508005561704287924387840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G039082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (2558838281502223326105185806610427042180775899912759662853243227314403957721517187206534403825983958832642018359044059331478534506864301231508005561704287924387840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (244029834890577633486288624440233902185514059058452574048351595622482677242423742981580200560186763652099801860718160565517285776792936442518997722788265984000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((454080567747236033294323142332625344310565560653876994056284293630162415151403755087344835750179737251913281925930321134912993750804319087512669137520576799608117 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 2558838281502223326105185806610427042180775899912759662853243227314403957721517187206534403825983958832642018359044059331478534506864301231508005561704287924387840) * (244029834890577633486288624440233902185514059058452574048351595622482677242423742981580200560186763652099801860718160565517285776792936442518997722788265984000000000000000000000 : Int) = (212453089530883578186105622649342879342152491169872064509270496284472382685688920211382385921660391508464616752420258274532603034575414501254490999036343440370385543396941190437 : Int) * 2558838281502223326105185806610427042180775899912759662853243227314403957721517187206534403825983958832642018359044059331478534506864301231508005561704287924387840 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G039082P02LogY * q11EdgeS004G039082P02LogH0)) + ((2 : Rat) * ((q11EdgeS004G039082P02LogY * q11EdgeS004G039082P02LogP6) / ((1 : Rat) - (q11EdgeS004G039082P02LogY ^ 2))))) + ((q11EdgeS004G039082P02LogUp - q11EdgeS004G039082P02LogDown) / q11EdgeS004G039082P02LogDown)) + ((q11EdgeS004G039082P02LogK : Rat) * L2.hi)) = N3.frac (212453089530883578186105622649342879342152491169872064509270496284472382685688920211382385921660391508464616752420258274532603034575414501254490999036343440370385543396941190437) (244029834890577633486288624440233902185514059058452574048351595622482677242423742981580200560186763652099801860718160565517285776792936442518997722788265984000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (34861404984368233355184089205747700312216294151207510578335942231783239606060534711654314365740966236014257408674022937931040825256133777502713960398323712000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (957238045916 : Int) * 34861404984368233355184089205747700312216294151207510578335942231783239606060534711654314365740966236014257408674022937931040825256133777502713960398323712000000000000000000000 ≤ (30350441361525376583797838274933028109075734638577178544794382894852716860449436607107267129967956330044384626823411829408716434043245205706383779485322131977995953014485574029 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7854283281445310017452431017915754888083368563058483000073538423396400632569457557277959975163009171892306923520958469489159933952559458084773753957472721297447607895540629504 rfl
  have hInt114 : (30350441361525376583797838274933028109075734638577178544794382894852716860449436607107267129967956330044384626823411829408716434043245205706383779485322131977995953014485574029 : Int) * 1099511627776 < ((957238045916 : Int)+1) * 34861404984368233355184089205747700312216294151207510578335942231783239606060534711654314365740966236014257408674022937931040825256133777502713960398323712000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27007121702922923337731658187831945424132925588149027578262403808386838973491077154376354390577957064121950485153064468441880891303574319417940206440850990702552392104459370495 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G039082P02LogY * q11EdgeS004G039082P02LogH0)) - ((2 : Rat) * ((q11EdgeS004G039082P02LogY * q11EdgeS004G039082P02LogP6) / ((1 : Rat) - (q11EdgeS004G039082P02LogY ^ 2))))) + ((q11EdgeS004G039082P02LogK : Rat) * L2.lo))) = N3.frac (957238045916) 1099511627776 := root129_rdn_cert (957238045916 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (244029834890577633486288624440233902185514059058452574048351595622482677242423742981580200560186763652099801860718160565517285776792936442518997722788265984000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((957238045918 : Int)-1) * 244029834890577633486288624440233902185514059058452574048351595622482677242423742981580200560186763652099801860718160565517285776792936442518997722788265984000000000000000000000 < (212453089530883578186105622649342879342152491169872064509270496284472382685688920211382385921660391508464616752420258274532603034575414501254490999036343440370385543396941190437 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37385881151211553609614439767656100555425314394854743397300244338713417011958638849316697233042100936864341059261158865523299938977619069577832243621413837069096796729074778111 rfl
  have hInt118 : (212453089530883578186105622649342879342152491169872064509270496284472382685688920211382385921660391508464616752420258274532603034575414501254490999036343440370385543396941190437 : Int) * 1099511627776 ≤ (957238045918 : Int) * 244029834890577633486288624440233902185514059058452574048351595622482677242423742981580200560186763652099801860718160565517285776792936442518997722788265984000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 206643953739366079876674184672577801630088744663597830651051351283769260230465104132263503327144662715235460801457001699993985837815317372941165479166852146930903203270925221888 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G039082P02LogY * q11EdgeS004G039082P02LogH0)) + ((2 : Rat) * ((q11EdgeS004G039082P02LogY * q11EdgeS004G039082P02LogP6) / ((1 : Rat) - (q11EdgeS004G039082P02LogY ^ 2))))) + ((q11EdgeS004G039082P02LogUp - q11EdgeS004G039082P02LogDown) / q11EdgeS004G039082P02LogDown)) + ((q11EdgeS004G039082P02LogK : Rat) * L2.hi))) = N3.frac (957238045918) 1099511627776 := root129_rup_cert (957238045918 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G039082P02LogPositive.lo = N3.frac (239309511479) (274877906944) := rfl
  have hBridge121 : q11EdgeS004G039082P02LogPositive.hi = N3.frac (478619022959) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (957238045916 : Int) * 274877906944 = (239309511479 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G039082P02LogY * q11EdgeS004G039082P02LogH0)) - ((2 : Rat) * ((q11EdgeS004G039082P02LogY * q11EdgeS004G039082P02LogP6) / ((1 : Rat) - (q11EdgeS004G039082P02LogY ^ 2))))) + ((q11EdgeS004G039082P02LogK : Rat) * L2.lo))) = q11EdgeS004G039082P02LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (957238045918 : Int) * 549755813888 = (478619022959 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G039082P02LogY * q11EdgeS004G039082P02LogH0)) + ((2 : Rat) * ((q11EdgeS004G039082P02LogY * q11EdgeS004G039082P02LogP6) / ((1 : Rat) - (q11EdgeS004G039082P02LogY ^ 2))))) + ((q11EdgeS004G039082P02LogUp - q11EdgeS004G039082P02LogDown) / q11EdgeS004G039082P02LogDown)) + ((q11EdgeS004G039082P02LogK : Rat) * L2.hi))) = q11EdgeS004G039082P02LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G039082P02LogValue : QI := ⟨((239309511479 : Rat) / 274877906944), ((478619022959 : Rat) / 549755813888)⟩
theorem q11EdgeS004G039082P02LogValue_exact : logI q11EdgeS004G039082P02LogArgument = q11EdgeS004G039082P02LogValue := by
  refine q11LogI082_exact q11EdgeS004G039082P02LogArgument q11EdgeS004G039082P02LogK q11EdgeS004G039082P02LogPositive q11EdgeS004G039082P02LogValue q11EdgeS004G039082P02LogK_exact q11EdgeS004G039082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G039082P02LogArgument = N3.frac (122907238536014016024191187704800546268683721) (51461141120558978443111987842560868025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (51461141120558978443111987842560868025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51461141120558978443111987842560868024999999 rfl
  have hInt7 : (0 : Int) * 51461141120558978443111987842560868025000000 < (122907238536014016024191187704800546268683721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 122907238536014016024191187704800546268683720 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G039082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G039082P02LogPositive.lo = N3.frac (239309511479) (274877906944) := rfl
  have hBridge10 : q11EdgeS004G039082P02LogPositive.hi = N3.frac (478619022959) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G039082P02LogValue.lo = N3.frac (239309511479) (274877906944) := rfl
  have hBridge12 : q11EdgeS004G039082P02LogValue.hi = N3.frac (478619022959) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (239309511479 : Int) * 274877906944 = (239309511479 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS004G039082P02LogPositive.lo = q11EdgeS004G039082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (478619022959 : Int) * 549755813888 = (478619022959 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G039082P02LogPositive.hi = q11EdgeS004G039082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G039082P02AtanMagnitude : Rat := ((8118697900159857940061 : Rat) / 7549435935350000000000)
def q11EdgeS004G039082P02AtanReduced : Rat := ((7549435935350000000000 : Rat) / 8118697900159857940061)
def q11EdgeS004G039082P02AtanRatio : Rat := ((5841650040920426179817 : Rat) / 55123099406689431760244)
def q11EdgeS004G039082P02AtanDown : Rat := ((1820630273 : Rat) / 17179869184)
def q11EdgeS004G039082P02AtanUp : Rat := ((116520337473 : Rat) / 1099511627776)
def q11EdgeS004G039082P02AtanIndex : Nat := 3
theorem q11EdgeS004G039082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G039082P02AtanArgument = q11EdgeS004G039082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS004G039082P02AtanArgument = N3.frac (8118697900159857940061) (7549435935350000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (7549435935350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7549435935349999999999 rfl
  have hInt5 : (0 : Int) * 7549435935350000000000 ≤ (8118697900159857940061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8118697900159857940061 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G039082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G039082P02AtanMagnitude = N3.frac (8118697900159857940061) (7549435935350000000000) := rfl
  have hInt8 : (7549435935350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7549435935350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8118697900159857940061 : Int) * 7549435935350000000000 = (8118697900159857940061 : Int) * 7549435935350000000000 := rfl
  have hBridge11 : q11EdgeS004G039082P02AtanArgument = q11EdgeS004G039082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G039082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS004G039082P02AtanMagnitude = q11EdgeS004G039082P02AtanReduced := by
  have hBridge1 : q11EdgeS004G039082P02AtanMagnitude = N3.frac (8118697900159857940061) (7549435935350000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (7549435935350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7549435935349999999999 rfl
  have hInt5 : (1 : Int) * 7549435935350000000000 < (8118697900159857940061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 569261964809857940060 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G039082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (7549435935350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8118697900159857940061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8118697900159857940061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 7549435935350000000000 * (8118697900159857940061 : Int) = (7549435935350000000000 : Int) * 1 * (8118697900159857940061 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G039082P02AtanMagnitude) = N3.frac (7549435935350000000000) (8118697900159857940061) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G039082P02AtanReduced = N3.frac (7549435935350000000000) (8118697900159857940061) := rfl
  have hInt14 : (8118697900159857940061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (8118697900159857940061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7549435935350000000000 : Int) * 8118697900159857940061 = (7549435935350000000000 : Int) * 8118697900159857940061 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G039082P02AtanMagnitude) = q11EdgeS004G039082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G039082P02AtanIndex_exact : atIdx q11EdgeS004G039082P02AtanReduced = q11EdgeS004G039082P02AtanIndex := by
  have hBridge1 : q11EdgeS004G039082P02AtanReduced = N3.frac (7549435935350000000000) (8118697900159857940061) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (8118697900159857940061 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8118697900159857940060 rfl
  have hInt12 : (1 : Int) * 8118697900159857940061 ≤ (7549435935350000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52276789582640142059939 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G039082P02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (8118697900159857940061 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8118697900159857940060 rfl
  have hInt24 : (3 : Int) * 8118697900159857940061 ≤ (7549435935350000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36039393782320426179817 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G039082P02AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (8118697900159857940061 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8118697900159857940060 rfl
  have hInt36 : (5 : Int) * 8118697900159857940061 ≤ (7549435935350000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19801997982000710299695 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G039082P02AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G039082P02AtanIndex]
theorem q11EdgeS004G039082P02AtanRatio_exact : (q11EdgeS004G039082P02AtanReduced - (q11EdgeS004G039082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS004G039082P02AtanReduced * ((q11EdgeS004G039082P02AtanIndex : Rat) / 4)) = q11EdgeS004G039082P02AtanRatio := by
  have hBridge1 : q11EdgeS004G039082P02AtanReduced = N3.frac (7549435935350000000000) (8118697900159857940061) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G039082P02AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G039082P02AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G039082P02AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G039082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8118697900159857940061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32474791600639431760244 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((7549435935350000000000 : Int) * 4 - (3 : Int) * 8118697900159857940061) * (32474791600639431760244 : Int) = (5841650040920426179817 : Int) * 8118697900159857940061 * 4 := rfl
  have hBridge16 : (q11EdgeS004G039082P02AtanReduced - ((q11EdgeS004G039082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (5841650040920426179817) (32474791600639431760244) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8118697900159857940061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8118697900159857940061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7549435935350000000000 : Int) * (3 : Int) * (8118697900159857940061 : Int) = (5662076951512500000000 : Int) * 8118697900159857940061 * 4 := rfl
  have hBridge22 : (q11EdgeS004G039082P02AtanReduced * ((q11EdgeS004G039082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (5662076951512500000000) (8118697900159857940061) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (8118697900159857940061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8118697900159857940061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 8118697900159857940061 + (5662076951512500000000 : Int) * 1) * (8118697900159857940061 : Int) = (13780774851672357940061 : Int) * 1 * 8118697900159857940061 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G039082P02AtanReduced * ((q11EdgeS004G039082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (13780774851672357940061) (8118697900159857940061) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (32474791600639431760244 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (8118697900159857940061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (55123099406689431760244 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13780774851672357940061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5841650040920426179817 : Int) * 8118697900159857940061 * (55123099406689431760244 : Int) = (5841650040920426179817 : Int) * 32474791600639431760244 * (13780774851672357940061 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G039082P02AtanReduced - ((q11EdgeS004G039082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G039082P02AtanReduced * ((q11EdgeS004G039082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (5841650040920426179817) (55123099406689431760244) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G039082P02AtanRatio = N3.frac (5841650040920426179817) (55123099406689431760244) := rfl
  have hInt35 : (55123099406689431760244 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (55123099406689431760244 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (5841650040920426179817 : Int) * 55123099406689431760244 = (5841650040920426179817 : Int) * 55123099406689431760244 := rfl
  have hBridge38 : ((q11EdgeS004G039082P02AtanReduced - ((q11EdgeS004G039082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G039082P02AtanReduced * ((q11EdgeS004G039082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G039082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G039082P02AtanDown_exact : rdn q11EdgeS004G039082P02AtanRatio = q11EdgeS004G039082P02AtanDown := by
  have hBridge1 : q11EdgeS004G039082P02AtanRatio = N3.frac (5841650040920426179817) (55123099406689431760244) := rfl
  have hInt2 : 0 < (55123099406689431760244 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (116520337472 : Int) * 55123099406689431760244 ≤ (5841650040920426179817 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20099235258689074733824 rfl
  have hInt4 : (5841650040920426179817 : Int) * 1099511627776 < ((116520337472 : Int)+1) * 55123099406689431760244 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35023864148000357026419 rfl
  have hBridge5 : (rdn q11EdgeS004G039082P02AtanRatio) = N3.frac (116520337472) 1099511627776 := root129_rdn_cert (116520337472 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G039082P02AtanDown = N3.frac (1820630273) (17179869184) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (116520337472 : Int) * 17179869184 = (1820630273 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G039082P02AtanRatio) = q11EdgeS004G039082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G039082P02AtanUp_exact : rup q11EdgeS004G039082P02AtanRatio = q11EdgeS004G039082P02AtanUp := by
  have hBridge1 : q11EdgeS004G039082P02AtanRatio = N3.frac (5841650040920426179817) (55123099406689431760244) := rfl
  have hInt2 : 0 < (55123099406689431760244 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((116520337473 : Int)-1) * 55123099406689431760244 < (5841650040920426179817 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20099235258689074733823 rfl
  have hInt4 : (5841650040920426179817 : Int) * 1099511627776 ≤ (116520337473 : Int) * 55123099406689431760244 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35023864148000357026420 rfl
  have hBridge5 : (rup q11EdgeS004G039082P02AtanRatio) = N3.frac (116520337473) 1099511627776 := root129_rup_cert (116520337473 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G039082P02AtanUp = N3.frac (116520337473) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (116520337473 : Int) * 1099511627776 = (116520337473 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G039082P02AtanRatio) = q11EdgeS004G039082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G039082P02AtanH0 : Rat := ((100413729705000383612190604635039853256939275062350114343616010802187897372365925362692222006010749929049 : Rat) / (45 * 2 ^ 340))
def q11EdgeS004G039082P02AtanH1 : Rat := ((113067337794099088873199595271659004334442306715462732995032818124024424200486642599 : Rat) / (45 * 2 ^ 272))
def q11EdgeS004G039082P02AtanH2 : Rat := ((229558889626364216188954618247667813685087895466692125300093529 : Rat) / (45 * 2 ^ 204))
def q11EdgeS004G039082P02AtanH3 : Rat := ((777225223924249801712766573458249418113309 : Rat) / (63 * 2 ^ 136))
def q11EdgeS004G039082P02AtanH4 : Rat := ((292435882332200417605 : Rat) / (9 * 2 ^ 68))
def q11EdgeS004G039082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G039082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G039082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G039082P02AtanP1 : Rat := ((3314694590964054529 : Rat) / (1 * 2 ^ 68))
def q11EdgeS004G039082P02AtanP2 : Rat := ((10987200231366360764411997354885411841 : Rat) / (1 * 2 ^ 136))
def q11EdgeS004G039082P02AtanP3 : Rat := ((36419213176749084477863300116512272771197941751346277889 : Rat) / (1 * 2 ^ 204))
def q11EdgeS004G039082P02AtanP4 : Rat := ((120718568924137011511887888043237314943504009591479389036168491556183009281 : Rat) / (1 * 2 ^ 272))
def q11EdgeS004G039082P02AtanP5 : Rat := ((400145187441758355582935446548005069737686777529269260511018158100211681005486977840197083649 : Rat) / (1 * 2 ^ 340))
def q11EdgeS004G039082P02AtanP6 : Rat := ((1326359088413494141548833487415227932311324783986380164329679984702664246601440552694394152542482395654410296321 : Rat) / (1 * 2 ^ 408))
theorem q11EdgeS004G039082P02AtanH6_exact : hsum (-q11EdgeS004G039082P02AtanDown ^ 2) 6 0 = q11EdgeS004G039082P02AtanH6 := by
  have hBridge1 : q11EdgeS004G039082P02AtanDown = N3.frac (1820630273) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1820630273 : Int) * (1820630273 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (3314694590964054529 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS004G039082P02AtanDown * q11EdgeS004G039082P02AtanDown) = N3.frac (3314694590964054529) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P02AtanDown ^ 2) = (q11EdgeS004G039082P02AtanDown * q11EdgeS004G039082P02AtanDown) := pow_two q11EdgeS004G039082P02AtanDown
  have hBridge8 : (q11EdgeS004G039082P02AtanDown ^ 2) = N3.frac (3314694590964054529) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G039082P02AtanDown ^ 2)) = N3.frac (-3314694590964054529) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3314694590964054529) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G039082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G039082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G039082P02AtanH5_exact : hsum (-q11EdgeS004G039082P02AtanDown ^ 2) 5 1 = q11EdgeS004G039082P02AtanH5 := by
  have hBridge1 : q11EdgeS004G039082P02AtanDown = N3.frac (1820630273) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1820630273 : Int) * (1820630273 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (3314694590964054529 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS004G039082P02AtanDown * q11EdgeS004G039082P02AtanDown) = N3.frac (3314694590964054529) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P02AtanDown ^ 2) = (q11EdgeS004G039082P02AtanDown * q11EdgeS004G039082P02AtanDown) := pow_two q11EdgeS004G039082P02AtanDown
  have hBridge8 : (q11EdgeS004G039082P02AtanDown ^ 2) = N3.frac (3314694590964054529) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G039082P02AtanDown ^ 2)) = N3.frac (-3314694590964054529) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3314694590964054529) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G039082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G039082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3314694590964054529 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G039082P02AtanDown ^ 2)) * q11EdgeS004G039082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G039082P02AtanDown ^ 2)) * q11EdgeS004G039082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G039082P02AtanDown ^ 2)) * q11EdgeS004G039082P02AtanH6)) = q11EdgeS004G039082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G039082P02AtanDown ^ 2) 5 0 q11EdgeS004G039082P02AtanH6 q11EdgeS004G039082P02AtanH5 q11EdgeS004G039082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_a46c662a067b48c0 : q11EdgeS004G039082P02AtanH4 = N3.frac (292435882332200417605) (((9 * 2 ^ 68 : Nat) : Int)) := by simp only [q11EdgeS004G039082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082P02AtanH4_exact : hsum (-q11EdgeS004G039082P02AtanDown ^ 2) 4 2 = q11EdgeS004G039082P02AtanH4 := by
  have hBridge1 : q11EdgeS004G039082P02AtanDown = N3.frac (1820630273) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1820630273 : Int) * (1820630273 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (3314694590964054529 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS004G039082P02AtanDown * q11EdgeS004G039082P02AtanDown) = N3.frac (3314694590964054529) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P02AtanDown ^ 2) = (q11EdgeS004G039082P02AtanDown * q11EdgeS004G039082P02AtanDown) := pow_two q11EdgeS004G039082P02AtanDown
  have hBridge8 : (q11EdgeS004G039082P02AtanDown ^ 2) = N3.frac (3314694590964054529) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G039082P02AtanDown ^ 2)) = N3.frac (-3314694590964054529) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3314694590964054529) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G039082P02AtanH4 = N3.frac (292435882332200417605) (((9 * 2 ^ 68 : Nat) : Int)) := root158SharedFracBridge_a46c662a067b48c0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G039082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-3314694590964054529 : Int) * (1 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (-301335871905823139 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G039082P02AtanDown ^ 2)) * q11EdgeS004G039082P02AtanH5) = N3.frac (-301335871905823139) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 68 : Nat) : Int) + (-301335871905823139 : Int) * 9) * (((9 * 2 ^ 68 : Nat) : Int) : Int) = (292435882332200417605 : Int) * 9 * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G039082P02AtanDown ^ 2)) * q11EdgeS004G039082P02AtanH5)) = N3.frac (292435882332200417605) (((9 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (292435882332200417605 : Int) * ((9 * 2 ^ 68 : Nat) : Int) = (292435882332200417605 : Int) * ((9 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G039082P02AtanDown ^ 2)) * q11EdgeS004G039082P02AtanH5)) = q11EdgeS004G039082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G039082P02AtanDown ^ 2) 4 1 q11EdgeS004G039082P02AtanH5 q11EdgeS004G039082P02AtanH4 q11EdgeS004G039082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_5748056bb8f3c29b : q11EdgeS004G039082P02AtanH3 = N3.frac (777225223924249801712766573458249418113309) (((63 * 2 ^ 136 : Nat) : Int)) := by simp only [q11EdgeS004G039082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082P02AtanH3_exact : hsum (-q11EdgeS004G039082P02AtanDown ^ 2) 3 3 = q11EdgeS004G039082P02AtanH3 := by
  have hBridge1 : q11EdgeS004G039082P02AtanDown = N3.frac (1820630273) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1820630273 : Int) * (1820630273 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (3314694590964054529 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS004G039082P02AtanDown * q11EdgeS004G039082P02AtanDown) = N3.frac (3314694590964054529) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P02AtanDown ^ 2) = (q11EdgeS004G039082P02AtanDown * q11EdgeS004G039082P02AtanDown) := pow_two q11EdgeS004G039082P02AtanDown
  have hBridge8 : (q11EdgeS004G039082P02AtanDown ^ 2) = N3.frac (3314694590964054529) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G039082P02AtanDown ^ 2)) = N3.frac (-3314694590964054529) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3314694590964054529) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G039082P02AtanH3 = N3.frac (777225223924249801712766573458249418113309) (((63 * 2 ^ 136 : Nat) : Int)) := root158SharedFracBridge_5748056bb8f3c29b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G039082P02AtanH4 = N3.frac (292435882332200417605) (((9 * 2 ^ 68 : Nat) : Int)) := root158SharedFracBridge_a46c662a067b48c0
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-3314694590964054529 : Int) * (292435882332200417605 : Int) * (((9 * 2 ^ 136 : Nat) : Int) : Int) = (-969335637370345443835503152077791583045 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((9 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G039082P02AtanDown ^ 2)) * q11EdgeS004G039082P02AtanH4) = N3.frac (-969335637370345443835503152077791583045) (((9 * 2 ^ 136 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 136 : Nat) : Int) + (-969335637370345443835503152077791583045 : Int) * 7) * (((63 * 2 ^ 136 : Nat) : Int) : Int) = (777225223924249801712766573458249418113309 : Int) * 7 * ((9 * 2 ^ 136 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G039082P02AtanDown ^ 2)) * q11EdgeS004G039082P02AtanH4)) = N3.frac (777225223924249801712766573458249418113309) (((63 * 2 ^ 136 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (777225223924249801712766573458249418113309 : Int) * ((63 * 2 ^ 136 : Nat) : Int) = (777225223924249801712766573458249418113309 : Int) * ((63 * 2 ^ 136 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G039082P02AtanDown ^ 2)) * q11EdgeS004G039082P02AtanH4)) = q11EdgeS004G039082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G039082P02AtanDown ^ 2) 3 2 q11EdgeS004G039082P02AtanH4 q11EdgeS004G039082P02AtanH3 q11EdgeS004G039082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_1bc15c5f16da9a42 : q11EdgeS004G039082P02AtanH2 = N3.frac (229558889626364216188954618247667813685087895466692125300093529) (((45 * 2 ^ 204 : Nat) : Int)) := by simp only [q11EdgeS004G039082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082P02AtanH2_exact : hsum (-q11EdgeS004G039082P02AtanDown ^ 2) 2 4 = q11EdgeS004G039082P02AtanH2 := by
  have hBridge1 : q11EdgeS004G039082P02AtanDown = N3.frac (1820630273) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1820630273 : Int) * (1820630273 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (3314694590964054529 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS004G039082P02AtanDown * q11EdgeS004G039082P02AtanDown) = N3.frac (3314694590964054529) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P02AtanDown ^ 2) = (q11EdgeS004G039082P02AtanDown * q11EdgeS004G039082P02AtanDown) := pow_two q11EdgeS004G039082P02AtanDown
  have hBridge8 : (q11EdgeS004G039082P02AtanDown ^ 2) = N3.frac (3314694590964054529) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G039082P02AtanDown ^ 2)) = N3.frac (-3314694590964054529) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3314694590964054529) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G039082P02AtanH2 = N3.frac (229558889626364216188954618247667813685087895466692125300093529) (((45 * 2 ^ 204 : Nat) : Int)) := root158SharedFracBridge_1bc15c5f16da9a42
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G039082P02AtanH3 = N3.frac (777225223924249801712766573458249418113309) (((63 * 2 ^ 136 : Nat) : Int)) := root158SharedFracBridge_5748056bb8f3c29b
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((9 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-3314694590964054529 : Int) * (777225223924249801712766573458249418113309 : Int) * (((9 * 2 ^ 204 : Nat) : Int) : Int) = (-368037749386076697817584609891920215621867127606008596660923 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((63 * 2 ^ 136 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G039082P02AtanDown ^ 2)) * q11EdgeS004G039082P02AtanH3) = N3.frac (-368037749386076697817584609891920215621867127606008596660923) (((9 * 2 ^ 204 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((45 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 204 : Nat) : Int) + (-368037749386076697817584609891920215621867127606008596660923 : Int) * 5) * (((45 * 2 ^ 204 : Nat) : Int) : Int) = (229558889626364216188954618247667813685087895466692125300093529 : Int) * 5 * ((9 * 2 ^ 204 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G039082P02AtanDown ^ 2)) * q11EdgeS004G039082P02AtanH3)) = N3.frac (229558889626364216188954618247667813685087895466692125300093529) (((45 * 2 ^ 204 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((45 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt31 : (((45 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt32 : (229558889626364216188954618247667813685087895466692125300093529 : Int) * ((45 * 2 ^ 204 : Nat) : Int) = (229558889626364216188954618247667813685087895466692125300093529 : Int) * ((45 * 2 ^ 204 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G039082P02AtanDown ^ 2)) * q11EdgeS004G039082P02AtanH3)) = q11EdgeS004G039082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G039082P02AtanDown ^ 2) 2 3 q11EdgeS004G039082P02AtanH3 q11EdgeS004G039082P02AtanH2 q11EdgeS004G039082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_68871ca16c618547 : q11EdgeS004G039082P02AtanH1 = N3.frac (113067337794099088873199595271659004334442306715462732995032818124024424200486642599) (((45 * 2 ^ 272 : Nat) : Int)) := by simp only [q11EdgeS004G039082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082P02AtanH1_exact : hsum (-q11EdgeS004G039082P02AtanDown ^ 2) 1 5 = q11EdgeS004G039082P02AtanH1 := by
  have hBridge1 : q11EdgeS004G039082P02AtanDown = N3.frac (1820630273) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1820630273 : Int) * (1820630273 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (3314694590964054529 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS004G039082P02AtanDown * q11EdgeS004G039082P02AtanDown) = N3.frac (3314694590964054529) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P02AtanDown ^ 2) = (q11EdgeS004G039082P02AtanDown * q11EdgeS004G039082P02AtanDown) := pow_two q11EdgeS004G039082P02AtanDown
  have hBridge8 : (q11EdgeS004G039082P02AtanDown ^ 2) = N3.frac (3314694590964054529) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G039082P02AtanDown ^ 2)) = N3.frac (-3314694590964054529) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3314694590964054529) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G039082P02AtanH1 = N3.frac (113067337794099088873199595271659004334442306715462732995032818124024424200486642599) (((45 * 2 ^ 272 : Nat) : Int)) := root158SharedFracBridge_68871ca16c618547
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G039082P02AtanH2 = N3.frac (229558889626364216188954618247667813685087895466692125300093529) (((45 * 2 ^ 204 : Nat) : Int)) := root158SharedFracBridge_1bc15c5f16da9a42
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((45 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt22 : (((45 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt23 : (-3314694590964054529 : Int) * (229558889626364216188954618247667813685087895466692125300093529 : Int) * (((45 * 2 ^ 272 : Nat) : Int) : Int) = (-760917609752223875987625831281556601636219010248567078315565259114498760756042841 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((45 * 2 ^ 204 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G039082P02AtanDown ^ 2)) * q11EdgeS004G039082P02AtanH2) = N3.frac (-760917609752223875987625831281556601636219010248567078315565259114498760756042841) (((45 * 2 ^ 272 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((45 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt27 : (((45 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt28 : ((1 : Int) * ((45 * 2 ^ 272 : Nat) : Int) + (-760917609752223875987625831281556601636219010248567078315565259114498760756042841 : Int) * 3) * (((45 * 2 ^ 272 : Nat) : Int) : Int) = (113067337794099088873199595271659004334442306715462732995032818124024424200486642599 : Int) * 3 * ((45 * 2 ^ 272 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G039082P02AtanDown ^ 2)) * q11EdgeS004G039082P02AtanH2)) = N3.frac (113067337794099088873199595271659004334442306715462732995032818124024424200486642599) (((45 * 2 ^ 272 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((45 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt31 : (((45 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt32 : (113067337794099088873199595271659004334442306715462732995032818124024424200486642599 : Int) * ((45 * 2 ^ 272 : Nat) : Int) = (113067337794099088873199595271659004334442306715462732995032818124024424200486642599 : Int) * ((45 * 2 ^ 272 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G039082P02AtanDown ^ 2)) * q11EdgeS004G039082P02AtanH2)) = q11EdgeS004G039082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G039082P02AtanDown ^ 2) 1 4 q11EdgeS004G039082P02AtanH2 q11EdgeS004G039082P02AtanH1 q11EdgeS004G039082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_4d169663bf820b52 : q11EdgeS004G039082P02AtanH0 = N3.frac (100413729705000383612190604635039853256939275062350114343616010802187897372365925362692222006010749929049) (((45 * 2 ^ 340 : Nat) : Int)) := by simp only [q11EdgeS004G039082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082P02AtanH0_exact : hsum (-q11EdgeS004G039082P02AtanDown ^ 2) 0 6 = q11EdgeS004G039082P02AtanH0 := by
  have hBridge1 : q11EdgeS004G039082P02AtanDown = N3.frac (1820630273) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1820630273 : Int) * (1820630273 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (3314694590964054529 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS004G039082P02AtanDown * q11EdgeS004G039082P02AtanDown) = N3.frac (3314694590964054529) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P02AtanDown ^ 2) = (q11EdgeS004G039082P02AtanDown * q11EdgeS004G039082P02AtanDown) := pow_two q11EdgeS004G039082P02AtanDown
  have hBridge8 : (q11EdgeS004G039082P02AtanDown ^ 2) = N3.frac (3314694590964054529) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G039082P02AtanDown ^ 2)) = N3.frac (-3314694590964054529) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3314694590964054529) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G039082P02AtanH0 = N3.frac (100413729705000383612190604635039853256939275062350114343616010802187897372365925362692222006010749929049) (((45 * 2 ^ 340 : Nat) : Int)) := root158SharedFracBridge_4d169663bf820b52
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G039082P02AtanH1 = N3.frac (113067337794099088873199595271659004334442306715462732995032818124024424200486642599) (((45 * 2 ^ 272 : Nat) : Int)) := root158SharedFracBridge_68871ca16c618547
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((45 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt22 : (((45 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt23 : (-3314694590964054529 : Int) * (113067337794099088873199595271659004334442306715462732995032818124024424200486642599 : Int) * (((45 * 2 ^ 340 : Nat) : Int) : Int) = (-374783693000805862894297990540139258534772313209114726883498741182736830741317179447265191211570280871 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((45 * 2 ^ 272 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G039082P02AtanDown ^ 2)) * q11EdgeS004G039082P02AtanH1) = N3.frac (-374783693000805862894297990540139258534772313209114726883498741182736830741317179447265191211570280871) (((45 * 2 ^ 340 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((45 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt27 : (((45 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt28 : ((1 : Int) * ((45 * 2 ^ 340 : Nat) : Int) + (-374783693000805862894297990540139258534772313209114726883498741182736830741317179447265191211570280871 : Int) * 1) * (((45 * 2 ^ 340 : Nat) : Int) : Int) = (100413729705000383612190604635039853256939275062350114343616010802187897372365925362692222006010749929049 : Int) * 1 * ((45 * 2 ^ 340 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G039082P02AtanDown ^ 2)) * q11EdgeS004G039082P02AtanH1)) = N3.frac (100413729705000383612190604635039853256939275062350114343616010802187897372365925362692222006010749929049) (((45 * 2 ^ 340 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((45 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt31 : (((45 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt32 : (100413729705000383612190604635039853256939275062350114343616010802187897372365925362692222006010749929049 : Int) * ((45 * 2 ^ 340 : Nat) : Int) = (100413729705000383612190604635039853256939275062350114343616010802187897372365925362692222006010749929049 : Int) * ((45 * 2 ^ 340 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G039082P02AtanDown ^ 2)) * q11EdgeS004G039082P02AtanH1)) = q11EdgeS004G039082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G039082P02AtanDown ^ 2) 0 5 q11EdgeS004G039082P02AtanH1 q11EdgeS004G039082P02AtanH0 q11EdgeS004G039082P02AtanH1_exact hBridge33
theorem q11EdgeS004G039082P02AtanP0_exact : (q11EdgeS004G039082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G039082P02AtanP0 := by
  have hBridge1 : q11EdgeS004G039082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G039082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c50ec8f01c74e58b : q11EdgeS004G039082P02AtanP1 = N3.frac (3314694590964054529) (((1 * 2 ^ 68 : Nat) : Int)) := by simp only [q11EdgeS004G039082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082P02AtanP1_exact : (q11EdgeS004G039082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G039082P02AtanP1 := by
  have hBridge1 : q11EdgeS004G039082P02AtanP1 = N3.frac (3314694590964054529) (((1 * 2 ^ 68 : Nat) : Int)) := root158SharedFracBridge_c50ec8f01c74e58b
  have hBridge2 : q11EdgeS004G039082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G039082P02AtanDown = N3.frac (1820630273) (17179869184) := rfl
  have hInt4 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1820630273 : Int) * (1820630273 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (3314694590964054529 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS004G039082P02AtanDown * q11EdgeS004G039082P02AtanDown) = N3.frac (3314694590964054529) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082P02AtanDown ^ 2) = (q11EdgeS004G039082P02AtanDown * q11EdgeS004G039082P02AtanDown) := pow_two q11EdgeS004G039082P02AtanDown
  have hBridge10 : (q11EdgeS004G039082P02AtanDown ^ 2) = N3.frac (3314694590964054529) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3314694590964054529 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (3314694590964054529 : Int) * 1 * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G039082P02AtanP0 * (q11EdgeS004G039082P02AtanDown ^ 2)) = N3.frac (3314694590964054529) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3314694590964054529 : Int) * ((1 * 2 ^ 68 : Nat) : Int) = (3314694590964054529 : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G039082P02AtanP0 * (q11EdgeS004G039082P02AtanDown ^ 2)) = q11EdgeS004G039082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082P02AtanDown ^ 2) 0 q11EdgeS004G039082P02AtanP0 q11EdgeS004G039082P02AtanP1 q11EdgeS004G039082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_06c190745b13eff0 : q11EdgeS004G039082P02AtanP2 = N3.frac (10987200231366360764411997354885411841) (((1 * 2 ^ 136 : Nat) : Int)) := by simp only [q11EdgeS004G039082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082P02AtanP2_exact : (q11EdgeS004G039082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G039082P02AtanP2 := by
  have hBridge1 : q11EdgeS004G039082P02AtanP2 = N3.frac (10987200231366360764411997354885411841) (((1 * 2 ^ 136 : Nat) : Int)) := root158SharedFracBridge_06c190745b13eff0
  have hBridge2 : q11EdgeS004G039082P02AtanP1 = N3.frac (3314694590964054529) (((1 * 2 ^ 68 : Nat) : Int)) := root158SharedFracBridge_c50ec8f01c74e58b
  have hBridge3 : q11EdgeS004G039082P02AtanDown = N3.frac (1820630273) (17179869184) := rfl
  have hInt4 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1820630273 : Int) * (1820630273 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (3314694590964054529 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS004G039082P02AtanDown * q11EdgeS004G039082P02AtanDown) = N3.frac (3314694590964054529) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082P02AtanDown ^ 2) = (q11EdgeS004G039082P02AtanDown * q11EdgeS004G039082P02AtanDown) := pow_two q11EdgeS004G039082P02AtanDown
  have hBridge10 : (q11EdgeS004G039082P02AtanDown ^ 2) = N3.frac (3314694590964054529) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3314694590964054529 : Int) * (3314694590964054529 : Int) * (((1 * 2 ^ 136 : Nat) : Int) : Int) = (10987200231366360764411997354885411841 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G039082P02AtanP1 * (q11EdgeS004G039082P02AtanDown ^ 2)) = N3.frac (10987200231366360764411997354885411841) (((1 * 2 ^ 136 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10987200231366360764411997354885411841 : Int) * ((1 * 2 ^ 136 : Nat) : Int) = (10987200231366360764411997354885411841 : Int) * ((1 * 2 ^ 136 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G039082P02AtanP1 * (q11EdgeS004G039082P02AtanDown ^ 2)) = q11EdgeS004G039082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082P02AtanDown ^ 2) 1 q11EdgeS004G039082P02AtanP1 q11EdgeS004G039082P02AtanP2 q11EdgeS004G039082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_17c0d620dbc1d391 : q11EdgeS004G039082P02AtanP3 = N3.frac (36419213176749084477863300116512272771197941751346277889) (((1 * 2 ^ 204 : Nat) : Int)) := by simp only [q11EdgeS004G039082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082P02AtanP3_exact : (q11EdgeS004G039082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G039082P02AtanP3 := by
  have hBridge1 : q11EdgeS004G039082P02AtanP3 = N3.frac (36419213176749084477863300116512272771197941751346277889) (((1 * 2 ^ 204 : Nat) : Int)) := root158SharedFracBridge_17c0d620dbc1d391
  have hBridge2 : q11EdgeS004G039082P02AtanP2 = N3.frac (10987200231366360764411997354885411841) (((1 * 2 ^ 136 : Nat) : Int)) := root158SharedFracBridge_06c190745b13eff0
  have hBridge3 : q11EdgeS004G039082P02AtanDown = N3.frac (1820630273) (17179869184) := rfl
  have hInt4 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1820630273 : Int) * (1820630273 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (3314694590964054529 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS004G039082P02AtanDown * q11EdgeS004G039082P02AtanDown) = N3.frac (3314694590964054529) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082P02AtanDown ^ 2) = (q11EdgeS004G039082P02AtanDown * q11EdgeS004G039082P02AtanDown) := pow_two q11EdgeS004G039082P02AtanDown
  have hBridge10 : (q11EdgeS004G039082P02AtanDown ^ 2) = N3.frac (3314694590964054529) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10987200231366360764411997354885411841 : Int) * (3314694590964054529 : Int) * (((1 * 2 ^ 204 : Nat) : Int) : Int) = (36419213176749084477863300116512272771197941751346277889 : Int) * ((1 * 2 ^ 136 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G039082P02AtanP2 * (q11EdgeS004G039082P02AtanDown ^ 2)) = N3.frac (36419213176749084477863300116512272771197941751346277889) (((1 * 2 ^ 204 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (36419213176749084477863300116512272771197941751346277889 : Int) * ((1 * 2 ^ 204 : Nat) : Int) = (36419213176749084477863300116512272771197941751346277889 : Int) * ((1 * 2 ^ 204 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G039082P02AtanP2 * (q11EdgeS004G039082P02AtanDown ^ 2)) = q11EdgeS004G039082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082P02AtanDown ^ 2) 2 q11EdgeS004G039082P02AtanP2 q11EdgeS004G039082P02AtanP3 q11EdgeS004G039082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_103604f1975f9fae : q11EdgeS004G039082P02AtanP4 = N3.frac (120718568924137011511887888043237314943504009591479389036168491556183009281) (((1 * 2 ^ 272 : Nat) : Int)) := by simp only [q11EdgeS004G039082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082P02AtanP4_exact : (q11EdgeS004G039082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G039082P02AtanP4 := by
  have hBridge1 : q11EdgeS004G039082P02AtanP4 = N3.frac (120718568924137011511887888043237314943504009591479389036168491556183009281) (((1 * 2 ^ 272 : Nat) : Int)) := root158SharedFracBridge_103604f1975f9fae
  have hBridge2 : q11EdgeS004G039082P02AtanP3 = N3.frac (36419213176749084477863300116512272771197941751346277889) (((1 * 2 ^ 204 : Nat) : Int)) := root158SharedFracBridge_17c0d620dbc1d391
  have hBridge3 : q11EdgeS004G039082P02AtanDown = N3.frac (1820630273) (17179869184) := rfl
  have hInt4 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1820630273 : Int) * (1820630273 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (3314694590964054529 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS004G039082P02AtanDown * q11EdgeS004G039082P02AtanDown) = N3.frac (3314694590964054529) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082P02AtanDown ^ 2) = (q11EdgeS004G039082P02AtanDown * q11EdgeS004G039082P02AtanDown) := pow_two q11EdgeS004G039082P02AtanDown
  have hBridge10 : (q11EdgeS004G039082P02AtanDown ^ 2) = N3.frac (3314694590964054529) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (36419213176749084477863300116512272771197941751346277889 : Int) * (3314694590964054529 : Int) * (((1 * 2 ^ 272 : Nat) : Int) : Int) = (120718568924137011511887888043237314943504009591479389036168491556183009281 : Int) * ((1 * 2 ^ 204 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G039082P02AtanP3 * (q11EdgeS004G039082P02AtanDown ^ 2)) = N3.frac (120718568924137011511887888043237314943504009591479389036168491556183009281) (((1 * 2 ^ 272 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (120718568924137011511887888043237314943504009591479389036168491556183009281 : Int) * ((1 * 2 ^ 272 : Nat) : Int) = (120718568924137011511887888043237314943504009591479389036168491556183009281 : Int) * ((1 * 2 ^ 272 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G039082P02AtanP3 * (q11EdgeS004G039082P02AtanDown ^ 2)) = q11EdgeS004G039082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082P02AtanDown ^ 2) 3 q11EdgeS004G039082P02AtanP3 q11EdgeS004G039082P02AtanP4 q11EdgeS004G039082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_731041995f46bde4 : q11EdgeS004G039082P02AtanP5 = N3.frac (400145187441758355582935446548005069737686777529269260511018158100211681005486977840197083649) (((1 * 2 ^ 340 : Nat) : Int)) := by simp only [q11EdgeS004G039082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082P02AtanP5_exact : (q11EdgeS004G039082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G039082P02AtanP5 := by
  have hBridge1 : q11EdgeS004G039082P02AtanP5 = N3.frac (400145187441758355582935446548005069737686777529269260511018158100211681005486977840197083649) (((1 * 2 ^ 340 : Nat) : Int)) := root158SharedFracBridge_731041995f46bde4
  have hBridge2 : q11EdgeS004G039082P02AtanP4 = N3.frac (120718568924137011511887888043237314943504009591479389036168491556183009281) (((1 * 2 ^ 272 : Nat) : Int)) := root158SharedFracBridge_103604f1975f9fae
  have hBridge3 : q11EdgeS004G039082P02AtanDown = N3.frac (1820630273) (17179869184) := rfl
  have hInt4 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1820630273 : Int) * (1820630273 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (3314694590964054529 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS004G039082P02AtanDown * q11EdgeS004G039082P02AtanDown) = N3.frac (3314694590964054529) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082P02AtanDown ^ 2) = (q11EdgeS004G039082P02AtanDown * q11EdgeS004G039082P02AtanDown) := pow_two q11EdgeS004G039082P02AtanDown
  have hBridge10 : (q11EdgeS004G039082P02AtanDown ^ 2) = N3.frac (3314694590964054529) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (120718568924137011511887888043237314943504009591479389036168491556183009281 : Int) * (3314694590964054529 : Int) * (((1 * 2 ^ 340 : Nat) : Int) : Int) = (400145187441758355582935446548005069737686777529269260511018158100211681005486977840197083649 : Int) * ((1 * 2 ^ 272 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G039082P02AtanP4 * (q11EdgeS004G039082P02AtanDown ^ 2)) = N3.frac (400145187441758355582935446548005069737686777529269260511018158100211681005486977840197083649) (((1 * 2 ^ 340 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (400145187441758355582935446548005069737686777529269260511018158100211681005486977840197083649 : Int) * ((1 * 2 ^ 340 : Nat) : Int) = (400145187441758355582935446548005069737686777529269260511018158100211681005486977840197083649 : Int) * ((1 * 2 ^ 340 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G039082P02AtanP4 * (q11EdgeS004G039082P02AtanDown ^ 2)) = q11EdgeS004G039082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082P02AtanDown ^ 2) 4 q11EdgeS004G039082P02AtanP4 q11EdgeS004G039082P02AtanP5 q11EdgeS004G039082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_65e13c9b0aeea234 : q11EdgeS004G039082P02AtanP6 = N3.frac (1326359088413494141548833487415227932311324783986380164329679984702664246601440552694394152542482395654410296321) (((1 * 2 ^ 408 : Nat) : Int)) := by simp only [q11EdgeS004G039082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082P02AtanP6_exact : (q11EdgeS004G039082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G039082P02AtanP6 := by
  have hBridge1 : q11EdgeS004G039082P02AtanP6 = N3.frac (1326359088413494141548833487415227932311324783986380164329679984702664246601440552694394152542482395654410296321) (((1 * 2 ^ 408 : Nat) : Int)) := root158SharedFracBridge_65e13c9b0aeea234
  have hBridge2 : q11EdgeS004G039082P02AtanP5 = N3.frac (400145187441758355582935446548005069737686777529269260511018158100211681005486977840197083649) (((1 * 2 ^ 340 : Nat) : Int)) := root158SharedFracBridge_731041995f46bde4
  have hBridge3 : q11EdgeS004G039082P02AtanDown = N3.frac (1820630273) (17179869184) := rfl
  have hInt4 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1820630273 : Int) * (1820630273 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (3314694590964054529 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS004G039082P02AtanDown * q11EdgeS004G039082P02AtanDown) = N3.frac (3314694590964054529) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082P02AtanDown ^ 2) = (q11EdgeS004G039082P02AtanDown * q11EdgeS004G039082P02AtanDown) := pow_two q11EdgeS004G039082P02AtanDown
  have hBridge10 : (q11EdgeS004G039082P02AtanDown ^ 2) = N3.frac (3314694590964054529) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 408 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 408 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (400145187441758355582935446548005069737686777529269260511018158100211681005486977840197083649 : Int) * (3314694590964054529 : Int) * (((1 * 2 ^ 408 : Nat) : Int) : Int) = (1326359088413494141548833487415227932311324783986380164329679984702664246601440552694394152542482395654410296321 : Int) * ((1 * 2 ^ 340 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G039082P02AtanP5 * (q11EdgeS004G039082P02AtanDown ^ 2)) = N3.frac (1326359088413494141548833487415227932311324783986380164329679984702664246601440552694394152542482395654410296321) (((1 * 2 ^ 408 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 408 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 408 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 408 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 408 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1326359088413494141548833487415227932311324783986380164329679984702664246601440552694394152542482395654410296321 : Int) * ((1 * 2 ^ 408 : Nat) : Int) = (1326359088413494141548833487415227932311324783986380164329679984702664246601440552694394152542482395654410296321 : Int) * ((1 * 2 ^ 408 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G039082P02AtanP5 * (q11EdgeS004G039082P02AtanDown ^ 2)) = q11EdgeS004G039082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082P02AtanDown ^ 2) 5 q11EdgeS004G039082P02AtanP5 q11EdgeS004G039082P02AtanP6 q11EdgeS004G039082P02AtanP5_exact hBridge19
def q11EdgeS004G039082P02AtanSeries : QI := ⟨((701451932105609617914723672970141149828296472623526893950254169955622946663201576645723312177601363373941970290200574054472830180866771 : Rat) / (585 * 2 ^ 442)), ((701451932111869415485278125257759076492735709973986912854096024016864569269436358350043279376242807414653664918889405949719101496673581 : Rat) / (585 * 2 ^ 442))⟩
def q11EdgeS004G039082P02AtanShifted : QI := ⟨((474616908697275585310987308112615619479782915768451327383847999071942219202879084769248584442760484645246936566492874186864902893688174149050725868643 : Rat) / (55789947509765625 * 2 ^ 442)), ((474616908697872566128514908639604837085217967713368654344475374400366114013650576588268426418120684757934539534863247625385345497740153860838303947677 : Rat) / (55789947509765625 * 2 ^ 442))⟩
def q11EdgeS004G039082P02AtanPositive : QI := ⟨((520637049114703896908713339922807309505071185858015706325534818694079753467115441271957539634063767131253229615841172417300825581169263153161860588643 : Rat) / (55789947509765625 * 2 ^ 442)), ((520637049115300877729408932190149411276235480571924642595752654352767032450689141205546821970881566832765803341186002209702076502433002805418090781597 : Rat) / (55789947509765625 * 2 ^ 442))⟩
def q11EdgeS004G039082P02AtanValue : QI := ⟨((112935602479 : Rat) / 137438953472), ((451742409917 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_aad39f099423617b : q11EdgeS004G039082P02AtanSeries.lo = N3.frac (701451932105609617914723672970141149828296472623526893950254169955622946663201576645723312177601363373941970290200574054472830180866771) (((585 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS004G039082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_699b9d86a69fb20a : q11EdgeS004G039082P02AtanSeries.hi = N3.frac (701451932111869415485278125257759076492735709973986912854096024016864569269436358350043279376242807414653664918889405949719101496673581) (((585 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS004G039082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082P02AtanSeries_exact : atser q11EdgeS004G039082P02AtanRatio = q11EdgeS004G039082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G039082P02AtanRatio q11EdgeS004G039082P02AtanDown q11EdgeS004G039082P02AtanUp q11EdgeS004G039082P02AtanH0 q11EdgeS004G039082P02AtanP6 q11EdgeS004G039082P02AtanSeries
    q11EdgeS004G039082P02AtanDown_exact q11EdgeS004G039082P02AtanUp_exact q11EdgeS004G039082P02AtanH0_exact q11EdgeS004G039082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G039082P02AtanDown = N3.frac (1820630273) (17179869184) := rfl
  have hBridge5 : q11EdgeS004G039082P02AtanUp = N3.frac (116520337473) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G039082P02AtanH0 = N3.frac (100413729705000383612190604635039853256939275062350114343616010802187897372365925362692222006010749929049) (((45 * 2 ^ 340 : Nat) : Int)) := root158SharedFracBridge_4d169663bf820b52
  have hBridge7 : q11EdgeS004G039082P02AtanP6 = N3.frac (1326359088413494141548833487415227932311324783986380164329679984702664246601440552694394152542482395654410296321) (((1 * 2 ^ 408 : Nat) : Int)) := root158SharedFracBridge_65e13c9b0aeea234
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (17179869184 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17179869183 rfl
  have hInt10 : (0 : Int) * 17179869184 ≤ (1820630273 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1820630273 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G039082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((45 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt14 : (((45 * 2 ^ 374 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 374 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt15 : (1820630273 : Int) * (100413729705000383612190604635039853256939275062350114343616010802187897372365925362692222006010749929049 : Int) * (((45 * 2 ^ 374 : Nat) : Int) : Int) = (182816276125763057880967306644727673401061291501188580698998833553958300590346557348975964165779959284259211500377 : Int) * 17179869184 * ((45 * 2 ^ 340 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G039082P02AtanDown * q11EdgeS004G039082P02AtanH0) = N3.frac (182816276125763057880967306644727673401061291501188580698998833553958300590346557348975964165779959284259211500377) (((45 * 2 ^ 374 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 408 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 408 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (1820630273 : Int) * (1326359088413494141548833487415227932311324783986380164329679984702664246601440552694394152542482395654410296321 : Int) * (((1 * 2 ^ 442 : Nat) : Int) : Int) = (2414809509234290975811953355024328494761192762460789346865330132551847431117320035645265711513023368097983031444913125633 : Int) * 17179869184 * ((1 * 2 ^ 408 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G039082P02AtanDown * q11EdgeS004G039082P02AtanP6) = N3.frac (2414809509234290975811953355024328494761192762460789346865330132551847431117320035645265711513023368097983031444913125633) (((1 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2414809509234290975811953355024328494761192762460789346865330132551847431117320035645265711513023368097983031444913125633 : Int) * 1 * (((13 * 2 ^ 442 : Nat) : Int) : Int) = (2414809509234290975811953355024328494761192762460789346865330132551847431117320035645265711513023368097983031444913125633 : Int) * ((1 * 2 ^ 442 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G039082P02AtanDown * q11EdgeS004G039082P02AtanP6) / (13 : Rat)) = N3.frac (2414809509234290975811953355024328494761192762460789346865330132551847431117320035645265711513023368097983031444913125633) (((13 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((45 * 2 ^ 374 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 374 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt30 : (((13 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((585 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt32 : ((182816276125763057880967306644727673401061291501188580698998833553958300590346557348975964165779959284259211500377 : Int) * ((13 * 2 ^ 442 : Nat) : Int) - (2414809509234290975811953355024328494761192762460789346865330132551847431117320035645265711513023368097983031444913125633 : Int) * ((45 * 2 ^ 374 : Nat) : Int)) * (((585 * 2 ^ 442 : Nat) : Int) : Int) = (701451932105609617914723672970141149828296472623526893950254169955622946663201576645723312177601363373941970290200574054472830180866771 : Int) * ((45 * 2 ^ 374 : Nat) : Int) * ((13 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G039082P02AtanDown * q11EdgeS004G039082P02AtanH0) - ((q11EdgeS004G039082P02AtanDown * q11EdgeS004G039082P02AtanP6) / (13 : Rat))) = N3.frac (701451932105609617914723672970141149828296472623526893950254169955622946663201576645723312177601363373941970290200574054472830180866771) (((585 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((45 * 2 ^ 374 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 374 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt35 : (((13 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((585 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt37 : ((182816276125763057880967306644727673401061291501188580698998833553958300590346557348975964165779959284259211500377 : Int) * ((13 * 2 ^ 442 : Nat) : Int) + (2414809509234290975811953355024328494761192762460789346865330132551847431117320035645265711513023368097983031444913125633 : Int) * ((45 * 2 ^ 374 : Nat) : Int)) * (((585 * 2 ^ 442 : Nat) : Int) : Int) = (701451932105826950770554759157964225630248662188055401298875640996840826375131242914523870980809437287978142393329392527302872362173741 : Int) * ((45 * 2 ^ 374 : Nat) : Int) * ((13 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G039082P02AtanDown * q11EdgeS004G039082P02AtanH0) + ((q11EdgeS004G039082P02AtanDown * q11EdgeS004G039082P02AtanP6) / (13 : Rat))) = N3.frac (701451932105826950770554759157964225630248662188055401298875640996840826375131242914523870980809437287978142393329392527302872362173741) (((585 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((116520337473 : Int) * 17179869184 - (1820630273 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 17179869184 := rfl
  have hBridge43 : (q11EdgeS004G039082P02AtanUp - q11EdgeS004G039082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((585 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((585 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt47 : ((701451932105826950770554759157964225630248662188055401298875640996840826375131242914523870980809437287978142393329392527302872362173741 : Int) * 1099511627776 + (1 : Int) * ((585 * 2 ^ 442 : Nat) : Int)) * (((585 * 2 ^ 442 : Nat) : Int) : Int) = (701451932111869415485278125257759076492735709973986912854096024016864569269436358350043279376242807414653664918889405949719101496673581 : Int) * ((585 * 2 ^ 442 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G039082P02AtanDown * q11EdgeS004G039082P02AtanH0) + ((q11EdgeS004G039082P02AtanDown * q11EdgeS004G039082P02AtanP6) / (13 : Rat))) + (q11EdgeS004G039082P02AtanUp - q11EdgeS004G039082P02AtanDown)) = N3.frac (701451932111869415485278125257759076492735709973986912854096024016864569269436358350043279376242807414653664918889405949719101496673581) (((585 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G039082P02AtanSeries.lo = N3.frac (701451932105609617914723672970141149828296472623526893950254169955622946663201576645723312177601363373941970290200574054472830180866771) (((585 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_aad39f099423617b
  have hBridge52 : q11EdgeS004G039082P02AtanSeries.hi = N3.frac (701451932111869415485278125257759076492735709973986912854096024016864569269436358350043279376242807414653664918889405949719101496673581) (((585 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_699b9d86a69fb20a
  have hInt53 : (((585 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt54 : (((585 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt55 : (701451932105609617914723672970141149828296472623526893950254169955622946663201576645723312177601363373941970290200574054472830180866771 : Int) * ((585 * 2 ^ 442 : Nat) : Int) = (701451932105609617914723672970141149828296472623526893950254169955622946663201576645723312177601363373941970290200574054472830180866771 : Int) * ((585 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G039082P02AtanDown * q11EdgeS004G039082P02AtanH0) - ((q11EdgeS004G039082P02AtanDown * q11EdgeS004G039082P02AtanP6) / (13 : Rat))) = q11EdgeS004G039082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((585 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt58 : (((585 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt59 : (701451932111869415485278125257759076492735709973986912854096024016864569269436358350043279376242807414653664918889405949719101496673581 : Int) * ((585 * 2 ^ 442 : Nat) : Int) = (701451932111869415485278125257759076492735709973986912854096024016864569269436358350043279376242807414653664918889405949719101496673581 : Int) * ((585 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G039082P02AtanDown * q11EdgeS004G039082P02AtanH0) + ((q11EdgeS004G039082P02AtanDown * q11EdgeS004G039082P02AtanP6) / (13 : Rat))) + (q11EdgeS004G039082P02AtanUp - q11EdgeS004G039082P02AtanDown)) = q11EdgeS004G039082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_1d94cb7702ab9882 : q11EdgeS004G039082P02AtanShifted.lo = N3.frac (474616908697275585310987308112615619479782915768451327383847999071942219202879084769248584442760484645246936566492874186864902893688174149050725868643) (((55789947509765625 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS004G039082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_18dfdf49f3cf370a : q11EdgeS004G039082P02AtanShifted.hi = N3.frac (474616908697872566128514908639604837085217967713368654344475374400366114013650576588268426418120684757934539534863247625385345497740153860838303947677) (((55789947509765625 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS004G039082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082P02AtanShifted_exact : atanS q11EdgeS004G039082P02AtanReduced = q11EdgeS004G039082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G039082P02AtanReduced q11EdgeS004G039082P02AtanRatio q11EdgeS004G039082P02AtanIndex q11EdgeS004G039082P02AtanSeries q11EdgeS004G039082P02AtanShifted
    q11EdgeS004G039082P02AtanIndex_exact q11EdgeS004G039082P02AtanRatio_exact q11EdgeS004G039082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G039082P02AtanSeries.lo = N3.frac (701451932105609617914723672970141149828296472623526893950254169955622946663201576645723312177601363373941970290200574054472830180866771) (((585 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_aad39f099423617b
  have hBridge9 : q11EdgeS004G039082P02AtanSeries.hi = N3.frac (701451932111869415485278125257759076492735709973986912854096024016864569269436358350043279376242807414653664918889405949719101496673581) (((585 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_699b9d86a69fb20a
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((585 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt12 : (((55789947509765625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt13 : ((643501108793284386802 : Int) * ((585 * 2 ^ 442 : Nat) : Int) + (701451932105609617914723672970141149828296472623526893950254169955622946663201576645723312177601363373941970290200574054472830180866771 : Int) * 1000000000000000000000) * (((55789947509765625 * 2 ^ 442 : Nat) : Int) : Int) = (474616908697275585310987308112615619479782915768451327383847999071942219202879084769248584442760484645246936566492874186864902893688174149050725868643 : Int) * 1000000000000000000000 * ((585 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G039082P02AtanSeries.lo) = N3.frac (474616908697275585310987308112615619479782915768451327383847999071942219202879084769248584442760484645246936566492874186864902893688174149050725868643) (((55789947509765625 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((585 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt17 : (((55789947509765625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt18 : ((643501108793284386803 : Int) * ((585 * 2 ^ 442 : Nat) : Int) + (701451932111869415485278125257759076492735709973986912854096024016864569269436358350043279376242807414653664918889405949719101496673581 : Int) * 1000000000000000000000) * (((55789947509765625 * 2 ^ 442 : Nat) : Int) : Int) = (474616908697872566128514908639604837085217967713368654344475374400366114013650576588268426418120684757934539534863247625385345497740153860838303947677 : Int) * 1000000000000000000000 * ((585 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G039082P02AtanSeries.hi) = N3.frac (474616908697872566128514908639604837085217967713368654344475374400366114013650576588268426418120684757934539534863247625385345497740153860838303947677) (((55789947509765625 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G039082P02AtanShifted.lo = N3.frac (474616908697275585310987308112615619479782915768451327383847999071942219202879084769248584442760484645246936566492874186864902893688174149050725868643) (((55789947509765625 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_1d94cb7702ab9882
  have hBridge21 : q11EdgeS004G039082P02AtanShifted.hi = N3.frac (474616908697872566128514908639604837085217967713368654344475374400366114013650576588268426418120684757934539534863247625385345497740153860838303947677) (((55789947509765625 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_18dfdf49f3cf370a
  have hInt22 : (((55789947509765625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt23 : (((55789947509765625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt24 : (474616908697275585310987308112615619479782915768451327383847999071942219202879084769248584442760484645246936566492874186864902893688174149050725868643 : Int) * ((55789947509765625 * 2 ^ 442 : Nat) : Int) = (474616908697275585310987308112615619479782915768451327383847999071942219202879084769248584442760484645246936566492874186864902893688174149050725868643 : Int) * ((55789947509765625 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G039082P02AtanSeries.lo) = q11EdgeS004G039082P02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((55789947509765625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt27 : (((55789947509765625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt28 : (474616908697872566128514908639604837085217967713368654344475374400366114013650576588268426418120684757934539534863247625385345497740153860838303947677 : Int) * ((55789947509765625 * 2 ^ 442 : Nat) : Int) = (474616908697872566128514908639604837085217967713368654344475374400366114013650576588268426418120684757934539534863247625385345497740153860838303947677 : Int) * ((55789947509765625 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G039082P02AtanSeries.hi) = q11EdgeS004G039082P02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G039082P02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_22d064a5a08eaaa6 : q11EdgeS004G039082P02AtanPositive.lo = N3.frac (520637049114703896908713339922807309505071185858015706325534818694079753467115441271957539634063767131253229615841172417300825581169263153161860588643) (((55789947509765625 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS004G039082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_74bf6438ef5577ba : q11EdgeS004G039082P02AtanPositive.hi = N3.frac (520637049115300877729408932190149411276235480571924642595752654352767032450689141205546821970881566832765803341186002209702076502433002805418090781597) (((55789947509765625 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS004G039082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082P02AtanPositive_exact : atanP q11EdgeS004G039082P02AtanMagnitude = q11EdgeS004G039082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G039082P02AtanMagnitude q11EdgeS004G039082P02AtanReduced q11EdgeS004G039082P02AtanShifted q11EdgeS004G039082P02AtanPositive
    q11EdgeS004G039082P02AtanReduced_exact q11EdgeS004G039082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G039082P02AtanMagnitude = N3.frac (8118697900159857940061) (7549435935350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7549435935350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7549435935349999999999 rfl
  have hInt7 : (1 : Int) * 7549435935350000000000 < (8118697900159857940061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 569261964809857940060 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G039082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G039082P02AtanShifted.lo = N3.frac (474616908697275585310987308112615619479782915768451327383847999071942219202879084769248584442760484645246936566492874186864902893688174149050725868643) (((55789947509765625 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_1d94cb7702ab9882
  have hBridge24 : q11EdgeS004G039082P02AtanShifted.hi = N3.frac (474616908697872566128514908639604837085217967713368654344475374400366114013650576588268426418120684757934539534863247625385345497740153860838303947677) (((55789947509765625 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_18dfdf49f3cf370a
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((55789947509765625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt32 : (((55789947509765625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt33 : ((157079632679489661923 : Int) * ((55789947509765625 * 2 ^ 442 : Nat) : Int) - (474616908697872566128514908639604837085217967713368654344475374400366114013650576588268426418120684757934539534863247625385345497740153860838303947677 : Int) * 100000000000000000000) * (((55789947509765625 * 2 ^ 442 : Nat) : Int) : Int) = (520637049114703896908713339922807309505071185858015706325534818694079753467115441271957539634063767131253229615841172417300825581169263153161860588643 : Int) * 100000000000000000000 * ((55789947509765625 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G039082P02AtanShifted.hi) = N3.frac (520637049114703896908713339922807309505071185858015706325534818694079753467115441271957539634063767131253229615841172417300825581169263153161860588643) (((55789947509765625 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((55789947509765625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt42 : (((55789947509765625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt43 : ((314159265358979323847 : Int) * ((55789947509765625 * 2 ^ 442 : Nat) : Int) - (474616908697275585310987308112615619479782915768451327383847999071942219202879084769248584442760484645246936566492874186864902893688174149050725868643 : Int) * 200000000000000000000) * (((55789947509765625 * 2 ^ 442 : Nat) : Int) : Int) = (520637049115300877729408932190149411276235480571924642595752654352767032450689141205546821970881566832765803341186002209702076502433002805418090781597 : Int) * 200000000000000000000 * ((55789947509765625 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G039082P02AtanShifted.lo) = N3.frac (520637049115300877729408932190149411276235480571924642595752654352767032450689141205546821970881566832765803341186002209702076502433002805418090781597) (((55789947509765625 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G039082P02AtanPositive.lo = N3.frac (520637049114703896908713339922807309505071185858015706325534818694079753467115441271957539634063767131253229615841172417300825581169263153161860588643) (((55789947509765625 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_22d064a5a08eaaa6
  have hBridge46 : q11EdgeS004G039082P02AtanPositive.hi = N3.frac (520637049115300877729408932190149411276235480571924642595752654352767032450689141205546821970881566832765803341186002209702076502433002805418090781597) (((55789947509765625 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_74bf6438ef5577ba
  have hInt47 : (((55789947509765625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt48 : (((55789947509765625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt49 : (520637049114703896908713339922807309505071185858015706325534818694079753467115441271957539634063767131253229615841172417300825581169263153161860588643 : Int) * ((55789947509765625 * 2 ^ 442 : Nat) : Int) = (520637049114703896908713339922807309505071185858015706325534818694079753467115441271957539634063767131253229615841172417300825581169263153161860588643 : Int) * ((55789947509765625 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G039082P02AtanShifted.hi) = q11EdgeS004G039082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((55789947509765625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt52 : (((55789947509765625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt53 : (520637049115300877729408932190149411276235480571924642595752654352767032450689141205546821970881566832765803341186002209702076502433002805418090781597 : Int) * ((55789947509765625 * 2 ^ 442 : Nat) : Int) = (520637049115300877729408932190149411276235480571924642595752654352767032450689141205546821970881566832765803341186002209702076502433002805418090781597 : Int) * ((55789947509765625 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G039082P02AtanShifted.lo) = q11EdgeS004G039082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G039082P02AtanValue_exact : atanI q11EdgeS004G039082P02AtanArgument = q11EdgeS004G039082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G039082P02AtanArgument q11EdgeS004G039082P02AtanMagnitude q11EdgeS004G039082P02AtanPositive q11EdgeS004G039082P02AtanValue
    q11EdgeS004G039082P02AtanMagnitude_exact q11EdgeS004G039082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G039082P02AtanArgument = N3.frac (8118697900159857940061) (7549435935350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7549435935350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7549435935349999999999 rfl
  have hInt7 : (0 : Int) * 7549435935350000000000 ≤ (8118697900159857940061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8118697900159857940061 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G039082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G039082P02AtanPositive.lo = N3.frac (520637049114703896908713339922807309505071185858015706325534818694079753467115441271957539634063767131253229615841172417300825581169263153161860588643) (((55789947509765625 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_22d064a5a08eaaa6
  have hBridge10 : q11EdgeS004G039082P02AtanPositive.hi = N3.frac (520637049115300877729408932190149411276235480571924642595752654352767032450689141205546821970881566832765803341186002209702076502433002805418090781597) (((55789947509765625 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_74bf6438ef5577ba
  have hInt11 : 0 < ((55789947509765625 * 2 ^ 442) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 55789947509765625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt12 : (903484819832 : Int) * ((55789947509765625 * 2 ^ 442 : Nat) : Int) ≤ (520637049114703896908713339922807309505071185858015706325534818694079753467115441271957539634063767131253229615841172417300825581169263153161860588643 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 203406511259792449056884382497664250710107185202497663384816464075214236889369315458416713836897042051811758835663321240649890623495737019646468947968 rfl
  have hInt13 : (520637049114703896908713339922807309505071185858015706325534818694079753467115441271957539634063767131253229615841172417300825581169263153161860588643 : Int) * 1099511627776 < ((903484819832 : Int)+1) * ((55789947509765625 * 2 ^ 442 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 430191836810784384088964171300657611207984880850179171175625158838673835402150602306577437557994228724349904606688666853080532160504262980353531052031 rfl
  have hBridge14 : (rdn q11EdgeS004G039082P02AtanPositive.lo) = N3.frac (903484819832) 1099511627776 := root129_rdn_cert (903484819832 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((55789947509765625 * 2 ^ 442) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 55789947509765625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt16 : ((903484819834 : Int)-1) * ((55789947509765625 * 2 ^ 442 : Nat) : Int) < (520637049115300877729408932190149411276235480571924642595752654352767032450689141205546821970881566832765803341186002209702076502433002805418090781597 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 226195517103278658364748712169248728413021865449679504015282111734679744241584318075606608182822637360752247342070889324233463896819587511857574838271 rfl
  have hInt17 : (520637049115300877729408932190149411276235480571924642595752654352767032450689141205546821970881566832765803341186002209702076502433002805418090781597 : Int) * 1099511627776 ≤ (903484819834 : Int) * ((55789947509765625 * 2 ^ 442 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 407402830967298174781099841629073133505070200602997330545159511179208328049935599689387543212068633415409416100281098769496958887180412488142425161728 rfl
  have hBridge18 : (rup q11EdgeS004G039082P02AtanPositive.hi) = N3.frac (903484819834) 1099511627776 := root129_rup_cert (903484819834 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G039082P02AtanValue.lo = N3.frac (112935602479) (137438953472) := rfl
  have hBridge20 : q11EdgeS004G039082P02AtanValue.hi = N3.frac (451742409917) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (903484819832 : Int) * 137438953472 = (112935602479 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G039082P02AtanPositive.lo) = q11EdgeS004G039082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (903484819834 : Int) * 549755813888 = (451742409917 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G039082P02AtanPositive.hi) = q11EdgeS004G039082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G039082P02 : EV := ⟨⟨((124062592729 : Rat) / 549755813888), ((124062592731 : Rat) / 549755813888)⟩, ⟨((239309511479 : Rat) / 549755813888), ((478619022959 : Rat) / 1099511627776)⟩, ⟨((112935602479 : Rat) / 137438953472), ((451742409917 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G039082P02AtU_exact : edge q11EdgeS004G039082P02U q11EdgeS004G039082Y = q11EdgeS004G039082P02 := by
  refine q11Edge082_exact q11EdgeS004G039082P02U q11EdgeS004G039082Y q11EdgeS004G039082P02LogArgument q11EdgeS004G039082P02AtanArgument q11EdgeS004G039082P02LogValue q11EdgeS004G039082P02AtanValue q11EdgeS004G039082P02
    q11EdgeS004G039082P02LogArgument_exact q11EdgeS004G039082P02AtanArgument_exact q11EdgeS004G039082P02LogValue_exact q11EdgeS004G039082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G039082P02U = N3.frac (8118697900159857940061) (7173642109874103445000) := rfl
  have hBridge5 : q11EdgeS004G039082Y = N3.frac (1509887187070000000) (1434728421974820689) := rfl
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
  have hInt17 : 0 < (7173642109874103445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7173642109874103444999 rfl
  have hInt18 : (0 : Int) * 7173642109874103445000 ≤ (8118697900159857940061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8118697900159857940061 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G039082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1434728421974820689 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1434728421974820688 rfl
  have hInt22 : (0 : Int) * 1434728421974820689 ≤ (1509887187070000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1509887187070000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G039082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G039082P02LogValue.lo = N3.frac (239309511479) (274877906944) := rfl
  have hBridge25 : q11EdgeS004G039082P02LogValue.hi = N3.frac (478619022959) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (239309511479 : Int) * (549755813888 : Int) = (239309511479 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082P02LogValue.lo) = N3.frac (239309511479) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (478619022959 : Int) * (1099511627776 : Int) = (478619022959 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082P02LogValue.hi) = N3.frac (478619022959) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G039082P02AtanValue.lo = N3.frac (112935602479) (137438953472) := rfl
  have hBridge37 : q11EdgeS004G039082P02AtanValue.hi = N3.frac (451742409917) (549755813888) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((239309511479 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-310446302409 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082P02LogValue.lo) - (1 : Rat)) = N3.frac (-310446302409) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (7173642109874103445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (3943751456655067260620279644160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8118697900159857940061 : Int) * (-310446302409 : Int) * (3943751456655067260620279644160000 : Int) = (-2520419743480340547502657001906949 : Int) * 7173642109874103445000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS004G039082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082P02LogValue.lo) - (1 : Rat))) = N3.frac (-2520419743480340547502657001906949) (3943751456655067260620279644160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1434728421974820689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1540527912755885648679796736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1509887187070000000 : Int) * (112935602479 : Int) * (1540527912755885648679796736 : Int) = (1332187649586508037082265625 : Int) * 1434728421974820689 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS004G039082Y * q11EdgeS004G039082P02AtanValue.lo) = N3.frac (1332187649586508037082265625) (1540527912755885648679796736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (3943751456655067260620279644160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1540527912755885648679796736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (3943751456655067260620279644160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2520419743480340547502657001906949 : Int) * 1540527912755885648679796736 + (1332187649586508037082265625 : Int) * 3943751456655067260620279644160000) * (3943751456655067260620279644160000 : Int) = (889980639461120027427942998093051 : Int) * 3943751456655067260620279644160000 * 1540527912755885648679796736 := rfl
  have hBridge57 : ((q11EdgeS004G039082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G039082Y * q11EdgeS004G039082P02AtanValue.lo)) = N3.frac (889980639461120027427942998093051) (3943751456655067260620279644160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((478619022959 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-620892604817 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082P02LogValue.hi) - (1 : Rat)) = N3.frac (-620892604817) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (7173642109874103445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (7887502913310134521240559288320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (8118697900159857940061 : Int) * (-620892604817 : Int) * (7887502913310134521240559288320000 : Int) = (-5040839486952562397105154145873837 : Int) * 7173642109874103445000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G039082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082P02LogValue.hi) - (1 : Rat))) = N3.frac (-5040839486952562397105154145873837) (7887502913310134521240559288320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1434728421974820689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (6162111651023542594719186944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1509887187070000000 : Int) * (451742409917 : Int) * (6162111651023542594719186944 : Int) = (5328750598357828141978046875 : Int) * 1434728421974820689 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G039082Y * q11EdgeS004G039082P02AtanValue.hi) = N3.frac (5328750598357828141978046875) (6162111651023542594719186944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (7887502913310134521240559288320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (6162111651023542594719186944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (7887502913310134521240559288320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-5040839486952562397105154145873837 : Int) * 6162111651023542594719186944 + (5328750598357828141978046875 : Int) * 7887502913310134521240559288320000) * (7887502913310134521240559288320000 : Int) = (1779961278945457624626745854126163 : Int) * 7887502913310134521240559288320000 * 6162111651023542594719186944 := rfl
  have hBridge77 : ((q11EdgeS004G039082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G039082Y * q11EdgeS004G039082P02AtanValue.hi)) = N3.frac (1779961278945457624626745854126163) (7887502913310134521240559288320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (3943751456655067260620279644160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (248125185458 : Int) * 3943751456655067260620279644160000 ≤ (889980639461120027427942998093051 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 225248444540465557609922298904576 rfl
  have hInt80 : (889980639461120027427942998093051 : Int) * 1099511627776 < ((248125185458 : Int)+1) * 3943751456655067260620279644160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3718503012114601703010357345255423 rfl
  have hBridge81 : (rdn ((q11EdgeS004G039082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G039082Y * q11EdgeS004G039082P02AtanValue.lo))) = N3.frac (248125185458) 1099511627776 := root129_rdn_cert (248125185458 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (7887502913310134521240559288320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((248125185462 : Int)-1) * 7887502913310134521240559288320000 < (1779961278945457624626745854126163 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2315976080911501286350755083583487 rfl
  have hInt84 : (1779961278945457624626745854126163 : Int) * 1099511627776 ≤ (248125185462 : Int) * 7887502913310134521240559288320000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5571526832398633234889804204736512 rfl
  have hBridge85 : (rup ((q11EdgeS004G039082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G039082Y * q11EdgeS004G039082P02AtanValue.hi))) = N3.frac (248125185462) 1099511627776 := root129_rup_cert (248125185462 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G039082P02.g.lo = N3.frac (124062592729) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (248125185458 : Int) * 549755813888 = (124062592729 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G039082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G039082Y * q11EdgeS004G039082P02AtanValue.lo))) = q11EdgeS004G039082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G039082P02.g.hi = N3.frac (124062592731) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (248125185462 : Int) * 549755813888 = (124062592731 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G039082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G039082Y * q11EdgeS004G039082P02AtanValue.hi))) = q11EdgeS004G039082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G039082P02.l.lo = N3.frac (239309511479) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (239309511479 : Int) * 549755813888 = (239309511479 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082P02LogValue.lo) = q11EdgeS004G039082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G039082P02.l.hi = N3.frac (478619022959) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (478619022959 : Int) * 1099511627776 = (478619022959 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082P02LogValue.hi) = q11EdgeS004G039082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G039082P02.a.lo = N3.frac (112935602479) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (112935602479 : Int) * 137438953472 = (112935602479 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS004G039082P02AtanValue.lo = q11EdgeS004G039082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G039082P02.a.hi = N3.frac (451742409917) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (451742409917 : Int) * 549755813888 = (451742409917 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G039082P02AtanValue.hi = q11EdgeS004G039082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G039082P02_exact : edge (q11EdgeS004G039082X - pinnedEdge 2) q11EdgeS004G039082Y = q11EdgeS004G039082P02 := by
  rw [q11EdgeS004G039082P02U_exact]
  exact q11EdgeS004G039082P02AtU_exact

end Li2Lean.P0.Q11Data
end
