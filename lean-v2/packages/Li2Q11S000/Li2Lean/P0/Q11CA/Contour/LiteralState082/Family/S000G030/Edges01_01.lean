/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G030.Coordinates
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
def q11EdgeS000G030082P01U : Rat := ((8124449934190142087 : Rat) / 4002189767345502500)
def q11EdgeS000G030082P01LogArgument : Rat := ((66052620168908402729391698529248715569 : Rat) / 16017522933845047429065206977506250000)
def q11EdgeS000G030082P01AtanArgument : Rat := ((8124449934190142087 : Rat) / 214320871000000000)
theorem q11EdgeS000G030082P01U_exact : q11EdgeS000G030082X - pinnedEdge 1 = q11EdgeS000G030082P01U := by
  have hBridge1 : q11EdgeS000G030082X = N3.frac (19250542193889411049) (8004379534691005000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (8004379534691005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4002189767345502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((19250542193889411049 : Int) * 32 - (12 : Int) * 8004379534691005000) * (4002189767345502500 : Int) = (8124449934190142087 : Int) * 8004379534691005000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G030082X - pinnedEdge 1) = N3.frac (8124449934190142087) (4002189767345502500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G030082P01U = N3.frac (8124449934190142087) (4002189767345502500) := rfl
  have hInt9 : (4002189767345502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4002189767345502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8124449934190142087 : Int) * 4002189767345502500 = (8124449934190142087 : Int) * 4002189767345502500 := rfl
  have hBridge12 : (q11EdgeS000G030082X - pinnedEdge 1) = q11EdgeS000G030082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G030082P01LogArgument_exact : q11EdgeS000G030082P01U ^ 2 + q11EdgeS000G030082Y ^ 2 = q11EdgeS000G030082P01LogArgument := by
  have hBridge1 : q11EdgeS000G030082P01U = N3.frac (8124449934190142087) (4002189767345502500) := rfl
  have hInt2 : (4002189767345502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (4002189767345502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (16017522933845047429065206977506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8124449934190142087 : Int) * (8124449934190142087 : Int) * (16017522933845047429065206977506250000 : Int) = (66006686733162204088391698529248715569 : Int) * 4002189767345502500 * 4002189767345502500 := rfl
  have hBridge6 : (q11EdgeS000G030082P01U * q11EdgeS000G030082P01U) = N3.frac (66006686733162204088391698529248715569) (16017522933845047429065206977506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P01U ^ 2) = (q11EdgeS000G030082P01U * q11EdgeS000G030082P01U) := pow_two q11EdgeS000G030082P01U
  have hBridge8 : (q11EdgeS000G030082P01U ^ 2) = N3.frac (66006686733162204088391698529248715569) (16017522933845047429065206977506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082Y = N3.frac (85728348400000) (1600875906938201) := rfl
  have hInt10 : (1600875906938201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1600875906938201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2562803669415207588650433116401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (85728348400000 : Int) * (85728348400000 : Int) * (2562803669415207588650433116401 : Int) = (7349349719391782560000000000 : Int) * 1600875906938201 * 1600875906938201 := rfl
  have hBridge14 : (q11EdgeS000G030082Y * q11EdgeS000G030082Y) = N3.frac (7349349719391782560000000000) (2562803669415207588650433116401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G030082Y ^ 2) = (q11EdgeS000G030082Y * q11EdgeS000G030082Y) := pow_two q11EdgeS000G030082Y
  have hBridge16 : (q11EdgeS000G030082Y ^ 2) = N3.frac (7349349719391782560000000000) (2562803669415207588650433116401) := hBridge15.trans hBridge14
  have hInt17 : (16017522933845047429065206977506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2562803669415207588650433116401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (16017522933845047429065206977506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((66006686733162204088391698529248715569 : Int) * 2562803669415207588650433116401 + (7349349719391782560000000000 : Int) * 16017522933845047429065206977506250000) * (16017522933845047429065206977506250000 : Int) = (66052620168908402729391698529248715569 : Int) * 16017522933845047429065206977506250000 * 2562803669415207588650433116401 := rfl
  have hBridge21 : ((q11EdgeS000G030082P01U ^ 2) + (q11EdgeS000G030082Y ^ 2)) = N3.frac (66052620168908402729391698529248715569) (16017522933845047429065206977506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G030082P01LogArgument = N3.frac (66052620168908402729391698529248715569) (16017522933845047429065206977506250000) := rfl
  have hInt23 : (16017522933845047429065206977506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (16017522933845047429065206977506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (66052620168908402729391698529248715569 : Int) * 16017522933845047429065206977506250000 = (66052620168908402729391698529248715569 : Int) * 16017522933845047429065206977506250000 := rfl
  have hBridge26 : ((q11EdgeS000G030082P01U ^ 2) + (q11EdgeS000G030082Y ^ 2)) = q11EdgeS000G030082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G030082P01AtanArgument_exact : q11EdgeS000G030082P01U / q11EdgeS000G030082Y = q11EdgeS000G030082P01AtanArgument := by
  have hBridge1 : q11EdgeS000G030082P01U = N3.frac (8124449934190142087) (4002189767345502500) := rfl
  have hBridge2 : q11EdgeS000G030082Y = N3.frac (85728348400000) (1600875906938201) := rfl
  have hInt3 : (4002189767345502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1600875906938201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (214320871000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (85728348400000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8124449934190142087 : Int) * 1600875906938201 * (214320871000000000 : Int) = (8124449934190142087 : Int) * 4002189767345502500 * (85728348400000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G030082P01U / q11EdgeS000G030082Y) = N3.frac (8124449934190142087) (214320871000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G030082P01AtanArgument = N3.frac (8124449934190142087) (214320871000000000) := rfl
  have hInt10 : (214320871000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (214320871000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8124449934190142087 : Int) * 214320871000000000 = (8124449934190142087 : Int) * 214320871000000000 := rfl
  have hBridge13 : (q11EdgeS000G030082P01U / q11EdgeS000G030082Y) = q11EdgeS000G030082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G030082P01LogK : Int := 2
def q11EdgeS000G030082P01LogDown : Rat := ((8855733955 : Rat) / 8589934592)
def q11EdgeS000G030082P01LogUp : Rat := ((1133533946241 : Rat) / 1099511627776)
def q11EdgeS000G030082P01LogY : Rat := ((265799363 : Rat) / 17445668547)
theorem q11EdgeS000G030082P01LogK_exact : logRed q11EdgeS000G030082P01LogArgument = q11EdgeS000G030082P01LogK := by
  have hBridge1 : q11EdgeS000G030082P01LogArgument = N3.frac (66052620168908402729391698529248715569) (16017522933845047429065206977506250000) := rfl
  have hInt2 : (16017522933845047429065206977506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (3618949277418962542461823123445456529 : Int) * 66052620168908402729391698529248715569 + (-14923723413362882026875093756751243532 : Int) * 16017522933845047429065206977506250000 = 1 := rfl
  have hBridge4 : q11EdgeS000G030082P01LogArgument.num = (66052620168908402729391698529248715569 : Int) ∧ q11EdgeS000G030082P01LogArgument.den = (16017522933845047429065206977506250000 : Nat) := N3.canonical hInt2 (3618949277418962542461823123445456529) (-14923723413362882026875093756751243532) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 125 ≤ 66052620168908402729391698529248715569 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (66052620168908402729391698529248715569 : Nat) < 2 ^ (125 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 66052620168908402729391698529248715569 = 125 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 123 ≤ 16017522933845047429065206977506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (16017522933845047429065206977506250000 : Nat) < 2 ^ (123 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 16017522933845047429065206977506250000 = 123 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (16017522933845047429065206977506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (64070091735380189716260827910025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (66052620168908402729391698529248715569 : Int) * 1 * (64070091735380189716260827910025000000 : Int) = (66052620168908402729391698529248715569 : Int) * 16017522933845047429065206977506250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G030082P01LogArgument / pow2z (2 : Int)) = N3.frac (66052620168908402729391698529248715569) (64070091735380189716260827910025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (64070091735380189716260827910025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64070091735380189716260827910024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (66052620168908402729391698529248715569 : Int) * 3 ≤ (4 : Int) * 64070091735380189716260827910025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 58122506434795550676868216052353853293 rfl
  have hBridge42 : (q11EdgeS000G030082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (64070091735380189716260827910025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64070091735380189716260827910024999999 rfl
  have hInt45 : (2 : Int) * 64070091735380189716260827910025000000 ≤ (66052620168908402729391698529248715569 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 70017677035964828755653439767696146707 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G030082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (125 : Int) - 123 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G030082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G030082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 66052620168908402729391698529248715569 : Int) - (Nat.log2 16017522933845047429065206977506250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G030082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS000G030082P01LogDown_exact : rdn (q11EdgeS000G030082P01LogArgument / pow2z q11EdgeS000G030082P01LogK) = q11EdgeS000G030082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G030082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G030082P01LogK]
  have hBridge8 : pow2z q11EdgeS000G030082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082P01LogArgument = N3.frac (66052620168908402729391698529248715569) (16017522933845047429065206977506250000) := rfl
  have hInt10 : (16017522933845047429065206977506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (64070091735380189716260827910025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (66052620168908402729391698529248715569 : Int) * 1 * (64070091735380189716260827910025000000 : Int) = (66052620168908402729391698529248715569 : Int) * 16017522933845047429065206977506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G030082P01LogArgument / pow2z q11EdgeS000G030082P01LogK) = N3.frac (66052620168908402729391698529248715569) (64070091735380189716260827910025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (64070091735380189716260827910025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1133533946240 : Int) * 64070091735380189716260827910025000000 ≤ (66052620168908402729391698529248715569 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22009674244625530215550494572424044544 rfl
  have hInt18 : (66052620168908402729391698529248715569 : Int) * 1099511627776 < ((1133533946240 : Int)+1) * 64070091735380189716260827910025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42060417490754659500710333337600955455 rfl
  have hBridge19 : (rdn (q11EdgeS000G030082P01LogArgument / pow2z q11EdgeS000G030082P01LogK)) = N3.frac (1133533946240) 1099511627776 := root129_rdn_cert (1133533946240 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G030082P01LogDown = N3.frac (8855733955) (8589934592) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1133533946240 : Int) * 8589934592 = (8855733955 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G030082P01LogArgument / pow2z q11EdgeS000G030082P01LogK)) = q11EdgeS000G030082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G030082P01LogUp_exact : rup (q11EdgeS000G030082P01LogArgument / pow2z q11EdgeS000G030082P01LogK) = q11EdgeS000G030082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G030082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G030082P01LogK]
  have hBridge8 : pow2z q11EdgeS000G030082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082P01LogArgument = N3.frac (66052620168908402729391698529248715569) (16017522933845047429065206977506250000) := rfl
  have hInt10 : (16017522933845047429065206977506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (64070091735380189716260827910025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (66052620168908402729391698529248715569 : Int) * 1 * (64070091735380189716260827910025000000 : Int) = (66052620168908402729391698529248715569 : Int) * 16017522933845047429065206977506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G030082P01LogArgument / pow2z q11EdgeS000G030082P01LogK) = N3.frac (66052620168908402729391698529248715569) (64070091735380189716260827910025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (64070091735380189716260827910025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1133533946241 : Int)-1) * 64070091735380189716260827910025000000 < (66052620168908402729391698529248715569 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22009674244625530215550494572424044543 rfl
  have hInt18 : (66052620168908402729391698529248715569 : Int) * 1099511627776 ≤ (1133533946241 : Int) * 64070091735380189716260827910025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42060417490754659500710333337600955456 rfl
  have hBridge19 : (rup (q11EdgeS000G030082P01LogArgument / pow2z q11EdgeS000G030082P01LogK)) = N3.frac (1133533946241) 1099511627776 := root129_rup_cert (1133533946241 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G030082P01LogUp = N3.frac (1133533946241) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1133533946241 : Int) * 1099511627776 = (1133533946241 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G030082P01LogArgument / pow2z q11EdgeS000G030082P01LogK)) = q11EdgeS000G030082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G030082P01LogY_exact : logCoordinate q11EdgeS000G030082P01LogDown = q11EdgeS000G030082P01LogY := by
  have hBridge1 : q11EdgeS000G030082P01LogDown = N3.frac (8855733955) (8589934592) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((8855733955 : Int) * 1 - (1 : Int) * 8589934592) * (8589934592 : Int) = (265799363 : Int) * 8589934592 * 1 := rfl
  have hBridge7 : (q11EdgeS000G030082P01LogDown - (1 : Rat)) = N3.frac (265799363) (8589934592) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((8855733955 : Int) * 1 + (1 : Int) * 8589934592) * (8589934592 : Int) = (17445668547 : Int) * 8589934592 * 1 := rfl
  have hBridge13 : (q11EdgeS000G030082P01LogDown + (1 : Rat)) = N3.frac (17445668547) (8589934592) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (17445668547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (17445668547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (265799363 : Int) * 8589934592 * (17445668547 : Int) = (265799363 : Int) * 8589934592 * (17445668547 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G030082P01LogDown - (1 : Rat)) / (q11EdgeS000G030082P01LogDown + (1 : Rat))) = N3.frac (265799363) (17445668547) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G030082P01LogDown = ((q11EdgeS000G030082P01LogDown - (1 : Rat)) / (q11EdgeS000G030082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G030082P01LogDown = N3.frac (265799363) (17445668547) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G030082P01LogY = N3.frac (265799363) (17445668547) := rfl
  have hInt23 : (17445668547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (17445668547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (265799363 : Int) * 17445668547 = (265799363 : Int) * 17445668547 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G030082P01LogDown = q11EdgeS000G030082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G030082P01LogH0 : Rat := ((37239748816421093658329605082614976464875897282381666362583392102306056174723706652301982820685406501764 : Rat) / 37236867141334700950526489860665404278117449226733897060252475199547100373066145465985970918927324921995)
def q11EdgeS000G030082P01LogH1 : Rat := ((40788444194965241190561300318589192156992601781638219736287515738566432139605046001 : Rat) / 122348289280302500220808640076055013838409699184184313348059485507428563222991389555)
def q11EdgeS000G030082P01LogH2 : Rat := ((80412706436045131738674160769026744756316594572960712497874464 : Rat) / 401996865982320071417005294634930011472510040485244846195418395)
def q11EdgeS000G030082P01LogH3 : Rat := ((37744858964880369542020052531004672639653 : Rat) / 264166309492689381398465409777532688121831)
def q11EdgeS000G030082P01LogH4 : Rat := ((41339514880024405620 : Rat) / 371984984618848444811)
def q11EdgeS000G030082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G030082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G030082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G030082P01LogP1 : Rat := ((70649301371205769 : Rat) / 304351351051785091209)
def q11EdgeS000G030082P01LogP2 : Rat := ((4991323784239457351828660938881361 : Rat) / 92629744887046925944916442389524449081681)
def q11EdgeS000G030082P01LogP3 : Rat := ((352633538274000662182603813526233516636378609771609 : Rat) / 28191988003954914099374397286086000804565639202861326876042329)
def q11EdgeS000G030082P01LogP4 : Rat := ((24913313119114497006929442297565410135470134168297160710730033212321 : Rat) / 8580269637839396119381385148190871100356004877851886910123652230391094044209785761)
def q11EdgeS000G030082P01LogP5 : Rat := ((1760108166707534507224842715148272184658175182503996094973663008300391767596157079849 : Rat) / 2611416656665030975751208379838872507816028906809909663965758001007199246942301110601613544963734475049)
def q11EdgeS000G030082P01LogP6 : Rat := ((124350412315641089914665132508601337184505325906802674574730120953675488149823257069333805819142448881 : Rat) / 794788187615137781676828977126568603312487586783624728747266198519117770268051288928944682562458387774955753586670199744241)
theorem q11EdgeS000G030082P01LogH6_exact : hsum (q11EdgeS000G030082P01LogY ^ 2) 6 0 = q11EdgeS000G030082P01LogH6 := by
  have hBridge1 : q11EdgeS000G030082P01LogY = N3.frac (265799363) (17445668547) := rfl
  have hInt2 : (17445668547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17445668547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (304351351051785091209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (265799363 : Int) * (265799363 : Int) * (304351351051785091209 : Int) = (70649301371205769 : Int) * 17445668547 * 17445668547 := rfl
  have hBridge6 : (q11EdgeS000G030082P01LogY * q11EdgeS000G030082P01LogY) = N3.frac (70649301371205769) (304351351051785091209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P01LogY ^ 2) = (q11EdgeS000G030082P01LogY * q11EdgeS000G030082P01LogY) := pow_two q11EdgeS000G030082P01LogY
  have hBridge8 : (q11EdgeS000G030082P01LogY ^ 2) = N3.frac (70649301371205769) (304351351051785091209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G030082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G030082P01LogH5_exact : hsum (q11EdgeS000G030082P01LogY ^ 2) 5 1 = q11EdgeS000G030082P01LogH5 := by
  have hBridge1 : q11EdgeS000G030082P01LogY = N3.frac (265799363) (17445668547) := rfl
  have hInt2 : (17445668547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17445668547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (304351351051785091209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (265799363 : Int) * (265799363 : Int) * (304351351051785091209 : Int) = (70649301371205769 : Int) * 17445668547 * 17445668547 := rfl
  have hBridge6 : (q11EdgeS000G030082P01LogY * q11EdgeS000G030082P01LogY) = N3.frac (70649301371205769) (304351351051785091209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P01LogY ^ 2) = (q11EdgeS000G030082P01LogY * q11EdgeS000G030082P01LogY) := pow_two q11EdgeS000G030082P01LogY
  have hBridge8 : (q11EdgeS000G030082P01LogY ^ 2) = N3.frac (70649301371205769) (304351351051785091209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G030082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (304351351051785091209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (70649301371205769 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 304351351051785091209 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G030082P01LogY ^ 2) * q11EdgeS000G030082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G030082P01LogY ^ 2) * q11EdgeS000G030082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G030082P01LogY ^ 2) * q11EdgeS000G030082P01LogH6)) = q11EdgeS000G030082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G030082P01LogY ^ 2) 5 0 q11EdgeS000G030082P01LogH6 q11EdgeS000G030082P01LogH5 q11EdgeS000G030082P01LogH6_exact hBridge32
theorem q11EdgeS000G030082P01LogH4_exact : hsum (q11EdgeS000G030082P01LogY ^ 2) 4 2 = q11EdgeS000G030082P01LogH4 := by
  have hBridge1 : q11EdgeS000G030082P01LogY = N3.frac (265799363) (17445668547) := rfl
  have hInt2 : (17445668547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17445668547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (304351351051785091209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (265799363 : Int) * (265799363 : Int) * (304351351051785091209 : Int) = (70649301371205769 : Int) * 17445668547 * 17445668547 := rfl
  have hBridge6 : (q11EdgeS000G030082P01LogY * q11EdgeS000G030082P01LogY) = N3.frac (70649301371205769) (304351351051785091209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P01LogY ^ 2) = (q11EdgeS000G030082P01LogY * q11EdgeS000G030082P01LogY) := pow_two q11EdgeS000G030082P01LogY
  have hBridge8 : (q11EdgeS000G030082P01LogY ^ 2) = N3.frac (70649301371205769) (304351351051785091209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082P01LogH4 = N3.frac (41339514880024405620) (371984984618848444811) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G030082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (304351351051785091209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3347864861569636003299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (70649301371205769 : Int) * (1 : Int) * (3347864861569636003299 : Int) = (70649301371205769 : Int) * 304351351051785091209 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G030082P01LogY ^ 2) * q11EdgeS000G030082P01LogH5) = N3.frac (70649301371205769) (3347864861569636003299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3347864861569636003299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (371984984618848444811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3347864861569636003299 + (70649301371205769 : Int) * 9) * (371984984618848444811 : Int) = (41339514880024405620 : Int) * 9 * 3347864861569636003299 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G030082P01LogY ^ 2) * q11EdgeS000G030082P01LogH5)) = N3.frac (41339514880024405620) (371984984618848444811) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (371984984618848444811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (371984984618848444811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41339514880024405620 : Int) * 371984984618848444811 = (41339514880024405620 : Int) * 371984984618848444811 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G030082P01LogY ^ 2) * q11EdgeS000G030082P01LogH5)) = q11EdgeS000G030082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G030082P01LogY ^ 2) 4 1 q11EdgeS000G030082P01LogH5 q11EdgeS000G030082P01LogH4 q11EdgeS000G030082P01LogH5_exact hBridge32
theorem q11EdgeS000G030082P01LogH3_exact : hsum (q11EdgeS000G030082P01LogY ^ 2) 3 3 = q11EdgeS000G030082P01LogH3 := by
  have hBridge1 : q11EdgeS000G030082P01LogY = N3.frac (265799363) (17445668547) := rfl
  have hInt2 : (17445668547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17445668547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (304351351051785091209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (265799363 : Int) * (265799363 : Int) * (304351351051785091209 : Int) = (70649301371205769 : Int) * 17445668547 * 17445668547 := rfl
  have hBridge6 : (q11EdgeS000G030082P01LogY * q11EdgeS000G030082P01LogY) = N3.frac (70649301371205769) (304351351051785091209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P01LogY ^ 2) = (q11EdgeS000G030082P01LogY * q11EdgeS000G030082P01LogY) := pow_two q11EdgeS000G030082P01LogY
  have hBridge8 : (q11EdgeS000G030082P01LogY ^ 2) = N3.frac (70649301371205769) (304351351051785091209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082P01LogH3 = N3.frac (37744858964880369542020052531004672639653) (264166309492689381398465409777532688121831) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G030082P01LogH4 = N3.frac (41339514880024405620) (371984984618848444811) := rfl
  have hInt19 : (304351351051785091209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (371984984618848444811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37738044213241340199780772825361812588833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (70649301371205769 : Int) * (41339514880024405620 : Int) * (37738044213241340199780772825361812588833 : Int) = (973535948432763177039957948980007260 : Int) * 304351351051785091209 * 371984984618848444811 := rfl
  have hBridge23 : ((q11EdgeS000G030082P01LogY ^ 2) * q11EdgeS000G030082P01LogH4) = N3.frac (973535948432763177039957948980007260) (37738044213241340199780772825361812588833) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37738044213241340199780772825361812588833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (264166309492689381398465409777532688121831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37738044213241340199780772825361812588833 + (973535948432763177039957948980007260 : Int) * 7) * (264166309492689381398465409777532688121831 : Int) = (37744858964880369542020052531004672639653 : Int) * 7 * 37738044213241340199780772825361812588833 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G030082P01LogY ^ 2) * q11EdgeS000G030082P01LogH4)) = N3.frac (37744858964880369542020052531004672639653) (264166309492689381398465409777532688121831) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (264166309492689381398465409777532688121831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (264166309492689381398465409777532688121831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (37744858964880369542020052531004672639653 : Int) * 264166309492689381398465409777532688121831 = (37744858964880369542020052531004672639653 : Int) * 264166309492689381398465409777532688121831 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G030082P01LogY ^ 2) * q11EdgeS000G030082P01LogH4)) = q11EdgeS000G030082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G030082P01LogY ^ 2) 3 2 q11EdgeS000G030082P01LogH4 q11EdgeS000G030082P01LogH3 q11EdgeS000G030082P01LogH4_exact hBridge32
theorem q11EdgeS000G030082P01LogH2_exact : hsum (q11EdgeS000G030082P01LogY ^ 2) 2 4 = q11EdgeS000G030082P01LogH2 := by
  have hBridge1 : q11EdgeS000G030082P01LogY = N3.frac (265799363) (17445668547) := rfl
  have hInt2 : (17445668547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17445668547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (304351351051785091209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (265799363 : Int) * (265799363 : Int) * (304351351051785091209 : Int) = (70649301371205769 : Int) * 17445668547 * 17445668547 := rfl
  have hBridge6 : (q11EdgeS000G030082P01LogY * q11EdgeS000G030082P01LogY) = N3.frac (70649301371205769) (304351351051785091209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P01LogY ^ 2) = (q11EdgeS000G030082P01LogY * q11EdgeS000G030082P01LogY) := pow_two q11EdgeS000G030082P01LogY
  have hBridge8 : (q11EdgeS000G030082P01LogY ^ 2) = N3.frac (70649301371205769) (304351351051785091209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082P01LogH2 = N3.frac (80412706436045131738674160769026744756316594572960712497874464) (401996865982320071417005294634930011472510040485244846195418395) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G030082P01LogH3 = N3.frac (37744858964880369542020052531004672639653) (264166309492689381398465409777532688121831) := rfl
  have hInt19 : (304351351051785091209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (264166309492689381398465409777532688121831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (80399373196464014283401058926986002294502008097048969239083679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (70649301371205769 : Int) * (37744858964880369542020052531004672639653 : Int) * (80399373196464014283401058926986002294502008097048969239083679 : Int) = (2666647916223491054620368408148492362917295182348651758157 : Int) * 304351351051785091209 * 264166309492689381398465409777532688121831 := rfl
  have hBridge23 : ((q11EdgeS000G030082P01LogY ^ 2) * q11EdgeS000G030082P01LogH3) = N3.frac (2666647916223491054620368408148492362917295182348651758157) (80399373196464014283401058926986002294502008097048969239083679) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (80399373196464014283401058926986002294502008097048969239083679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (401996865982320071417005294634930011472510040485244846195418395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 80399373196464014283401058926986002294502008097048969239083679 + (2666647916223491054620368408148492362917295182348651758157 : Int) * 5) * (401996865982320071417005294634930011472510040485244846195418395 : Int) = (80412706436045131738674160769026744756316594572960712497874464 : Int) * 5 * 80399373196464014283401058926986002294502008097048969239083679 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G030082P01LogY ^ 2) * q11EdgeS000G030082P01LogH3)) = N3.frac (80412706436045131738674160769026744756316594572960712497874464) (401996865982320071417005294634930011472510040485244846195418395) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (401996865982320071417005294634930011472510040485244846195418395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (401996865982320071417005294634930011472510040485244846195418395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (80412706436045131738674160769026744756316594572960712497874464 : Int) * 401996865982320071417005294634930011472510040485244846195418395 = (80412706436045131738674160769026744756316594572960712497874464 : Int) * 401996865982320071417005294634930011472510040485244846195418395 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G030082P01LogY ^ 2) * q11EdgeS000G030082P01LogH3)) = q11EdgeS000G030082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G030082P01LogY ^ 2) 2 3 q11EdgeS000G030082P01LogH3 q11EdgeS000G030082P01LogH2 q11EdgeS000G030082P01LogH3_exact hBridge32
theorem q11EdgeS000G030082P01LogH1_exact : hsum (q11EdgeS000G030082P01LogY ^ 2) 1 5 = q11EdgeS000G030082P01LogH1 := by
  have hBridge1 : q11EdgeS000G030082P01LogY = N3.frac (265799363) (17445668547) := rfl
  have hInt2 : (17445668547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17445668547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (304351351051785091209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (265799363 : Int) * (265799363 : Int) * (304351351051785091209 : Int) = (70649301371205769 : Int) * 17445668547 * 17445668547 := rfl
  have hBridge6 : (q11EdgeS000G030082P01LogY * q11EdgeS000G030082P01LogY) = N3.frac (70649301371205769) (304351351051785091209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P01LogY ^ 2) = (q11EdgeS000G030082P01LogY * q11EdgeS000G030082P01LogY) := pow_two q11EdgeS000G030082P01LogY
  have hBridge8 : (q11EdgeS000G030082P01LogY ^ 2) = N3.frac (70649301371205769) (304351351051785091209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082P01LogH1 = N3.frac (40788444194965241190561300318589192156992601781638219736287515738566432139605046001) (122348289280302500220808640076055013838409699184184313348059485507428563222991389555) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G030082P01LogH2 = N3.frac (80412706436045131738674160769026744756316594572960712497874464) (401996865982320071417005294634930011472510040485244846195418395) := rfl
  have hInt19 : (304351351051785091209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (401996865982320071417005294634930011472510040485244846195418395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (122348289280302500220808640076055013838409699184184313348059485507428563222991389555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (70649301371205769 : Int) * (80412706436045131738674160769026744756316594572960712497874464 : Int) * (122348289280302500220808640076055013838409699184184313348059485507428563222991389555 : Int) = (5681101531074450291753626570854210856035386910115286934353902756911065274582816 : Int) * 304351351051785091209 * 401996865982320071417005294634930011472510040485244846195418395 := rfl
  have hBridge23 : ((q11EdgeS000G030082P01LogY ^ 2) * q11EdgeS000G030082P01LogH2) = N3.frac (5681101531074450291753626570854210856035386910115286934353902756911065274582816) (122348289280302500220808640076055013838409699184184313348059485507428563222991389555) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (122348289280302500220808640076055013838409699184184313348059485507428563222991389555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (122348289280302500220808640076055013838409699184184313348059485507428563222991389555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 122348289280302500220808640076055013838409699184184313348059485507428563222991389555 + (5681101531074450291753626570854210856035386910115286934353902756911065274582816 : Int) * 3) * (122348289280302500220808640076055013838409699184184313348059485507428563222991389555 : Int) = (40788444194965241190561300318589192156992601781638219736287515738566432139605046001 : Int) * 3 * 122348289280302500220808640076055013838409699184184313348059485507428563222991389555 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G030082P01LogY ^ 2) * q11EdgeS000G030082P01LogH2)) = N3.frac (40788444194965241190561300318589192156992601781638219736287515738566432139605046001) (122348289280302500220808640076055013838409699184184313348059485507428563222991389555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (122348289280302500220808640076055013838409699184184313348059485507428563222991389555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (122348289280302500220808640076055013838409699184184313348059485507428563222991389555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (40788444194965241190561300318589192156992601781638219736287515738566432139605046001 : Int) * 122348289280302500220808640076055013838409699184184313348059485507428563222991389555 = (40788444194965241190561300318589192156992601781638219736287515738566432139605046001 : Int) * 122348289280302500220808640076055013838409699184184313348059485507428563222991389555 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G030082P01LogY ^ 2) * q11EdgeS000G030082P01LogH2)) = q11EdgeS000G030082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G030082P01LogY ^ 2) 1 4 q11EdgeS000G030082P01LogH2 q11EdgeS000G030082P01LogH1 q11EdgeS000G030082P01LogH2_exact hBridge32
theorem q11EdgeS000G030082P01LogH0_exact : hsum (q11EdgeS000G030082P01LogY ^ 2) 0 6 = q11EdgeS000G030082P01LogH0 := by
  have hBridge1 : q11EdgeS000G030082P01LogY = N3.frac (265799363) (17445668547) := rfl
  have hInt2 : (17445668547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17445668547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (304351351051785091209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (265799363 : Int) * (265799363 : Int) * (304351351051785091209 : Int) = (70649301371205769 : Int) * 17445668547 * 17445668547 := rfl
  have hBridge6 : (q11EdgeS000G030082P01LogY * q11EdgeS000G030082P01LogY) = N3.frac (70649301371205769) (304351351051785091209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P01LogY ^ 2) = (q11EdgeS000G030082P01LogY * q11EdgeS000G030082P01LogY) := pow_two q11EdgeS000G030082P01LogY
  have hBridge8 : (q11EdgeS000G030082P01LogY ^ 2) = N3.frac (70649301371205769) (304351351051785091209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082P01LogH0 = N3.frac (37239748816421093658329605082614976464875897282381666362583392102306056174723706652301982820685406501764) (37236867141334700950526489860665404278117449226733897060252475199547100373066145465985970918927324921995) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G030082P01LogH1 = N3.frac (40788444194965241190561300318589192156992601781638219736287515738566432139605046001) (122348289280302500220808640076055013838409699184184313348059485507428563222991389555) := rfl
  have hInt19 : (304351351051785091209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (122348289280302500220808640076055013838409699184184313348059485507428563222991389555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37236867141334700950526489860665404278117449226733897060252475199547100373066145465985970918927324921995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (70649301371205769 : Int) * (40788444194965241190561300318589192156992601781638219736287515738566432139605046001 : Int) * (37236867141334700950526489860665404278117449226733897060252475199547100373066145465985970918927324921995 : Int) = (2881675086392707803115221949572186758448055647769302330916902758955801657561186316011901758081579769 : Int) * 304351351051785091209 * 122348289280302500220808640076055013838409699184184313348059485507428563222991389555 := rfl
  have hBridge23 : ((q11EdgeS000G030082P01LogY ^ 2) * q11EdgeS000G030082P01LogH1) = N3.frac (2881675086392707803115221949572186758448055647769302330916902758955801657561186316011901758081579769) (37236867141334700950526489860665404278117449226733897060252475199547100373066145465985970918927324921995) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37236867141334700950526489860665404278117449226733897060252475199547100373066145465985970918927324921995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (37236867141334700950526489860665404278117449226733897060252475199547100373066145465985970918927324921995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37236867141334700950526489860665404278117449226733897060252475199547100373066145465985970918927324921995 + (2881675086392707803115221949572186758448055647769302330916902758955801657561186316011901758081579769 : Int) * 1) * (37236867141334700950526489860665404278117449226733897060252475199547100373066145465985970918927324921995 : Int) = (37239748816421093658329605082614976464875897282381666362583392102306056174723706652301982820685406501764 : Int) * 1 * 37236867141334700950526489860665404278117449226733897060252475199547100373066145465985970918927324921995 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G030082P01LogY ^ 2) * q11EdgeS000G030082P01LogH1)) = N3.frac (37239748816421093658329605082614976464875897282381666362583392102306056174723706652301982820685406501764) (37236867141334700950526489860665404278117449226733897060252475199547100373066145465985970918927324921995) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (37236867141334700950526489860665404278117449226733897060252475199547100373066145465985970918927324921995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (37236867141334700950526489860665404278117449226733897060252475199547100373066145465985970918927324921995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (37239748816421093658329605082614976464875897282381666362583392102306056174723706652301982820685406501764 : Int) * 37236867141334700950526489860665404278117449226733897060252475199547100373066145465985970918927324921995 = (37239748816421093658329605082614976464875897282381666362583392102306056174723706652301982820685406501764 : Int) * 37236867141334700950526489860665404278117449226733897060252475199547100373066145465985970918927324921995 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G030082P01LogY ^ 2) * q11EdgeS000G030082P01LogH1)) = q11EdgeS000G030082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G030082P01LogY ^ 2) 0 5 q11EdgeS000G030082P01LogH1 q11EdgeS000G030082P01LogH0 q11EdgeS000G030082P01LogH1_exact hBridge32
theorem q11EdgeS000G030082P01LogP0_exact : (q11EdgeS000G030082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G030082P01LogP0 := by
  have hBridge1 : q11EdgeS000G030082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G030082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G030082P01LogP1_exact : (q11EdgeS000G030082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G030082P01LogP1 := by
  have hBridge1 : q11EdgeS000G030082P01LogP1 = N3.frac (70649301371205769) (304351351051785091209) := rfl
  have hBridge2 : q11EdgeS000G030082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G030082P01LogY = N3.frac (265799363) (17445668547) := rfl
  have hInt4 : (17445668547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17445668547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (304351351051785091209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (265799363 : Int) * (265799363 : Int) * (304351351051785091209 : Int) = (70649301371205769 : Int) * 17445668547 * 17445668547 := rfl
  have hBridge8 : (q11EdgeS000G030082P01LogY * q11EdgeS000G030082P01LogY) = N3.frac (70649301371205769) (304351351051785091209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082P01LogY ^ 2) = (q11EdgeS000G030082P01LogY * q11EdgeS000G030082P01LogY) := pow_two q11EdgeS000G030082P01LogY
  have hBridge10 : (q11EdgeS000G030082P01LogY ^ 2) = N3.frac (70649301371205769) (304351351051785091209) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (304351351051785091209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (304351351051785091209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (70649301371205769 : Int) * (304351351051785091209 : Int) = (70649301371205769 : Int) * 1 * 304351351051785091209 := rfl
  have hBridge15 : (q11EdgeS000G030082P01LogP0 * (q11EdgeS000G030082P01LogY ^ 2)) = N3.frac (70649301371205769) (304351351051785091209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (304351351051785091209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (304351351051785091209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (70649301371205769 : Int) * 304351351051785091209 = (70649301371205769 : Int) * 304351351051785091209 := rfl
  have hBridge19 : (q11EdgeS000G030082P01LogP0 * (q11EdgeS000G030082P01LogY ^ 2)) = q11EdgeS000G030082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082P01LogY ^ 2) 0 q11EdgeS000G030082P01LogP0 q11EdgeS000G030082P01LogP1 q11EdgeS000G030082P01LogP0_exact hBridge19
theorem q11EdgeS000G030082P01LogP2_exact : (q11EdgeS000G030082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G030082P01LogP2 := by
  have hBridge1 : q11EdgeS000G030082P01LogP2 = N3.frac (4991323784239457351828660938881361) (92629744887046925944916442389524449081681) := rfl
  have hBridge2 : q11EdgeS000G030082P01LogP1 = N3.frac (70649301371205769) (304351351051785091209) := rfl
  have hBridge3 : q11EdgeS000G030082P01LogY = N3.frac (265799363) (17445668547) := rfl
  have hInt4 : (17445668547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17445668547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (304351351051785091209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (265799363 : Int) * (265799363 : Int) * (304351351051785091209 : Int) = (70649301371205769 : Int) * 17445668547 * 17445668547 := rfl
  have hBridge8 : (q11EdgeS000G030082P01LogY * q11EdgeS000G030082P01LogY) = N3.frac (70649301371205769) (304351351051785091209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082P01LogY ^ 2) = (q11EdgeS000G030082P01LogY * q11EdgeS000G030082P01LogY) := pow_two q11EdgeS000G030082P01LogY
  have hBridge10 : (q11EdgeS000G030082P01LogY ^ 2) = N3.frac (70649301371205769) (304351351051785091209) := hBridge9.trans hBridge8
  have hInt11 : (304351351051785091209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (304351351051785091209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (92629744887046925944916442389524449081681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (70649301371205769 : Int) * (70649301371205769 : Int) * (92629744887046925944916442389524449081681 : Int) = (4991323784239457351828660938881361 : Int) * 304351351051785091209 * 304351351051785091209 := rfl
  have hBridge15 : (q11EdgeS000G030082P01LogP1 * (q11EdgeS000G030082P01LogY ^ 2)) = N3.frac (4991323784239457351828660938881361) (92629744887046925944916442389524449081681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (92629744887046925944916442389524449081681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (92629744887046925944916442389524449081681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4991323784239457351828660938881361 : Int) * 92629744887046925944916442389524449081681 = (4991323784239457351828660938881361 : Int) * 92629744887046925944916442389524449081681 := rfl
  have hBridge19 : (q11EdgeS000G030082P01LogP1 * (q11EdgeS000G030082P01LogY ^ 2)) = q11EdgeS000G030082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082P01LogY ^ 2) 1 q11EdgeS000G030082P01LogP1 q11EdgeS000G030082P01LogP2 q11EdgeS000G030082P01LogP1_exact hBridge19
theorem q11EdgeS000G030082P01LogP3_exact : (q11EdgeS000G030082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G030082P01LogP3 := by
  have hBridge1 : q11EdgeS000G030082P01LogP3 = N3.frac (352633538274000662182603813526233516636378609771609) (28191988003954914099374397286086000804565639202861326876042329) := rfl
  have hBridge2 : q11EdgeS000G030082P01LogP2 = N3.frac (4991323784239457351828660938881361) (92629744887046925944916442389524449081681) := rfl
  have hBridge3 : q11EdgeS000G030082P01LogY = N3.frac (265799363) (17445668547) := rfl
  have hInt4 : (17445668547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17445668547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (304351351051785091209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (265799363 : Int) * (265799363 : Int) * (304351351051785091209 : Int) = (70649301371205769 : Int) * 17445668547 * 17445668547 := rfl
  have hBridge8 : (q11EdgeS000G030082P01LogY * q11EdgeS000G030082P01LogY) = N3.frac (70649301371205769) (304351351051785091209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082P01LogY ^ 2) = (q11EdgeS000G030082P01LogY * q11EdgeS000G030082P01LogY) := pow_two q11EdgeS000G030082P01LogY
  have hBridge10 : (q11EdgeS000G030082P01LogY ^ 2) = N3.frac (70649301371205769) (304351351051785091209) := hBridge9.trans hBridge8
  have hInt11 : (92629744887046925944916442389524449081681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (304351351051785091209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (28191988003954914099374397286086000804565639202861326876042329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4991323784239457351828660938881361 : Int) * (70649301371205769 : Int) * (28191988003954914099374397286086000804565639202861326876042329 : Int) = (352633538274000662182603813526233516636378609771609 : Int) * 92629744887046925944916442389524449081681 * 304351351051785091209 := rfl
  have hBridge15 : (q11EdgeS000G030082P01LogP2 * (q11EdgeS000G030082P01LogY ^ 2)) = N3.frac (352633538274000662182603813526233516636378609771609) (28191988003954914099374397286086000804565639202861326876042329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (28191988003954914099374397286086000804565639202861326876042329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (28191988003954914099374397286086000804565639202861326876042329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (352633538274000662182603813526233516636378609771609 : Int) * 28191988003954914099374397286086000804565639202861326876042329 = (352633538274000662182603813526233516636378609771609 : Int) * 28191988003954914099374397286086000804565639202861326876042329 := rfl
  have hBridge19 : (q11EdgeS000G030082P01LogP2 * (q11EdgeS000G030082P01LogY ^ 2)) = q11EdgeS000G030082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082P01LogY ^ 2) 2 q11EdgeS000G030082P01LogP2 q11EdgeS000G030082P01LogP3 q11EdgeS000G030082P01LogP2_exact hBridge19
theorem q11EdgeS000G030082P01LogP4_exact : (q11EdgeS000G030082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G030082P01LogP4 := by
  have hBridge1 : q11EdgeS000G030082P01LogP4 = N3.frac (24913313119114497006929442297565410135470134168297160710730033212321) (8580269637839396119381385148190871100356004877851886910123652230391094044209785761) := rfl
  have hBridge2 : q11EdgeS000G030082P01LogP3 = N3.frac (352633538274000662182603813526233516636378609771609) (28191988003954914099374397286086000804565639202861326876042329) := rfl
  have hBridge3 : q11EdgeS000G030082P01LogY = N3.frac (265799363) (17445668547) := rfl
  have hInt4 : (17445668547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17445668547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (304351351051785091209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (265799363 : Int) * (265799363 : Int) * (304351351051785091209 : Int) = (70649301371205769 : Int) * 17445668547 * 17445668547 := rfl
  have hBridge8 : (q11EdgeS000G030082P01LogY * q11EdgeS000G030082P01LogY) = N3.frac (70649301371205769) (304351351051785091209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082P01LogY ^ 2) = (q11EdgeS000G030082P01LogY * q11EdgeS000G030082P01LogY) := pow_two q11EdgeS000G030082P01LogY
  have hBridge10 : (q11EdgeS000G030082P01LogY ^ 2) = N3.frac (70649301371205769) (304351351051785091209) := hBridge9.trans hBridge8
  have hInt11 : (28191988003954914099374397286086000804565639202861326876042329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (304351351051785091209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8580269637839396119381385148190871100356004877851886910123652230391094044209785761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (352633538274000662182603813526233516636378609771609 : Int) * (70649301371205769 : Int) * (8580269637839396119381385148190871100356004877851886910123652230391094044209785761 : Int) = (24913313119114497006929442297565410135470134168297160710730033212321 : Int) * 28191988003954914099374397286086000804565639202861326876042329 * 304351351051785091209 := rfl
  have hBridge15 : (q11EdgeS000G030082P01LogP3 * (q11EdgeS000G030082P01LogY ^ 2)) = N3.frac (24913313119114497006929442297565410135470134168297160710730033212321) (8580269637839396119381385148190871100356004877851886910123652230391094044209785761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8580269637839396119381385148190871100356004877851886910123652230391094044209785761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (8580269637839396119381385148190871100356004877851886910123652230391094044209785761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24913313119114497006929442297565410135470134168297160710730033212321 : Int) * 8580269637839396119381385148190871100356004877851886910123652230391094044209785761 = (24913313119114497006929442297565410135470134168297160710730033212321 : Int) * 8580269637839396119381385148190871100356004877851886910123652230391094044209785761 := rfl
  have hBridge19 : (q11EdgeS000G030082P01LogP3 * (q11EdgeS000G030082P01LogY ^ 2)) = q11EdgeS000G030082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082P01LogY ^ 2) 3 q11EdgeS000G030082P01LogP3 q11EdgeS000G030082P01LogP4 q11EdgeS000G030082P01LogP3_exact hBridge19
theorem q11EdgeS000G030082P01LogP5_exact : (q11EdgeS000G030082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G030082P01LogP5 := by
  have hBridge1 : q11EdgeS000G030082P01LogP5 = N3.frac (1760108166707534507224842715148272184658175182503996094973663008300391767596157079849) (2611416656665030975751208379838872507816028906809909663965758001007199246942301110601613544963734475049) := rfl
  have hBridge2 : q11EdgeS000G030082P01LogP4 = N3.frac (24913313119114497006929442297565410135470134168297160710730033212321) (8580269637839396119381385148190871100356004877851886910123652230391094044209785761) := rfl
  have hBridge3 : q11EdgeS000G030082P01LogY = N3.frac (265799363) (17445668547) := rfl
  have hInt4 : (17445668547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17445668547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (304351351051785091209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (265799363 : Int) * (265799363 : Int) * (304351351051785091209 : Int) = (70649301371205769 : Int) * 17445668547 * 17445668547 := rfl
  have hBridge8 : (q11EdgeS000G030082P01LogY * q11EdgeS000G030082P01LogY) = N3.frac (70649301371205769) (304351351051785091209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082P01LogY ^ 2) = (q11EdgeS000G030082P01LogY * q11EdgeS000G030082P01LogY) := pow_two q11EdgeS000G030082P01LogY
  have hBridge10 : (q11EdgeS000G030082P01LogY ^ 2) = N3.frac (70649301371205769) (304351351051785091209) := hBridge9.trans hBridge8
  have hInt11 : (8580269637839396119381385148190871100356004877851886910123652230391094044209785761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (304351351051785091209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2611416656665030975751208379838872507816028906809909663965758001007199246942301110601613544963734475049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24913313119114497006929442297565410135470134168297160710730033212321 : Int) * (70649301371205769 : Int) * (2611416656665030975751208379838872507816028906809909663965758001007199246942301110601613544963734475049 : Int) = (1760108166707534507224842715148272184658175182503996094973663008300391767596157079849 : Int) * 8580269637839396119381385148190871100356004877851886910123652230391094044209785761 * 304351351051785091209 := rfl
  have hBridge15 : (q11EdgeS000G030082P01LogP4 * (q11EdgeS000G030082P01LogY ^ 2)) = N3.frac (1760108166707534507224842715148272184658175182503996094973663008300391767596157079849) (2611416656665030975751208379838872507816028906809909663965758001007199246942301110601613544963734475049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2611416656665030975751208379838872507816028906809909663965758001007199246942301110601613544963734475049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2611416656665030975751208379838872507816028906809909663965758001007199246942301110601613544963734475049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1760108166707534507224842715148272184658175182503996094973663008300391767596157079849 : Int) * 2611416656665030975751208379838872507816028906809909663965758001007199246942301110601613544963734475049 = (1760108166707534507224842715148272184658175182503996094973663008300391767596157079849 : Int) * 2611416656665030975751208379838872507816028906809909663965758001007199246942301110601613544963734475049 := rfl
  have hBridge19 : (q11EdgeS000G030082P01LogP4 * (q11EdgeS000G030082P01LogY ^ 2)) = q11EdgeS000G030082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082P01LogY ^ 2) 4 q11EdgeS000G030082P01LogP4 q11EdgeS000G030082P01LogP5 q11EdgeS000G030082P01LogP4_exact hBridge19
theorem q11EdgeS000G030082P01LogP6_exact : (q11EdgeS000G030082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G030082P01LogP6 := by
  have hBridge1 : q11EdgeS000G030082P01LogP6 = N3.frac (124350412315641089914665132508601337184505325906802674574730120953675488149823257069333805819142448881) (794788187615137781676828977126568603312487586783624728747266198519117770268051288928944682562458387774955753586670199744241) := rfl
  have hBridge2 : q11EdgeS000G030082P01LogP5 = N3.frac (1760108166707534507224842715148272184658175182503996094973663008300391767596157079849) (2611416656665030975751208379838872507816028906809909663965758001007199246942301110601613544963734475049) := rfl
  have hBridge3 : q11EdgeS000G030082P01LogY = N3.frac (265799363) (17445668547) := rfl
  have hInt4 : (17445668547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17445668547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (304351351051785091209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (265799363 : Int) * (265799363 : Int) * (304351351051785091209 : Int) = (70649301371205769 : Int) * 17445668547 * 17445668547 := rfl
  have hBridge8 : (q11EdgeS000G030082P01LogY * q11EdgeS000G030082P01LogY) = N3.frac (70649301371205769) (304351351051785091209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082P01LogY ^ 2) = (q11EdgeS000G030082P01LogY * q11EdgeS000G030082P01LogY) := pow_two q11EdgeS000G030082P01LogY
  have hBridge10 : (q11EdgeS000G030082P01LogY ^ 2) = N3.frac (70649301371205769) (304351351051785091209) := hBridge9.trans hBridge8
  have hInt11 : (2611416656665030975751208379838872507816028906809909663965758001007199246942301110601613544963734475049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (304351351051785091209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (794788187615137781676828977126568603312487586783624728747266198519117770268051288928944682562458387774955753586670199744241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1760108166707534507224842715148272184658175182503996094973663008300391767596157079849 : Int) * (70649301371205769 : Int) * (794788187615137781676828977126568603312487586783624728747266198519117770268051288928944682562458387774955753586670199744241 : Int) = (124350412315641089914665132508601337184505325906802674574730120953675488149823257069333805819142448881 : Int) * 2611416656665030975751208379838872507816028906809909663965758001007199246942301110601613544963734475049 * 304351351051785091209 := rfl
  have hBridge15 : (q11EdgeS000G030082P01LogP5 * (q11EdgeS000G030082P01LogY ^ 2)) = N3.frac (124350412315641089914665132508601337184505325906802674574730120953675488149823257069333805819142448881) (794788187615137781676828977126568603312487586783624728747266198519117770268051288928944682562458387774955753586670199744241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (794788187615137781676828977126568603312487586783624728747266198519117770268051288928944682562458387774955753586670199744241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (794788187615137781676828977126568603312487586783624728747266198519117770268051288928944682562458387774955753586670199744241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (124350412315641089914665132508601337184505325906802674574730120953675488149823257069333805819142448881 : Int) * 794788187615137781676828977126568603312487586783624728747266198519117770268051288928944682562458387774955753586670199744241 = (124350412315641089914665132508601337184505325906802674574730120953675488149823257069333805819142448881 : Int) * 794788187615137781676828977126568603312487586783624728747266198519117770268051288928944682562458387774955753586670199744241 := rfl
  have hBridge19 : (q11EdgeS000G030082P01LogP5 * (q11EdgeS000G030082P01LogY ^ 2)) = q11EdgeS000G030082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082P01LogY ^ 2) 5 q11EdgeS000G030082P01LogP5 q11EdgeS000G030082P01LogP6 q11EdgeS000G030082P01LogP5_exact hBridge19
def q11EdgeS000G030082P01LogPositive : QI := ⟨((1557753322329 : Rat) / 1099511627776), ((1557753322331 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G030082P01LogPositive_exact : logPos q11EdgeS000G030082P01LogArgument q11EdgeS000G030082P01LogK = q11EdgeS000G030082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G030082P01LogArgument q11EdgeS000G030082P01LogK q11EdgeS000G030082P01LogDown q11EdgeS000G030082P01LogUp q11EdgeS000G030082P01LogY q11EdgeS000G030082P01LogH0 q11EdgeS000G030082P01LogP6 q11EdgeS000G030082P01LogPositive
    q11EdgeS000G030082P01LogDown_exact q11EdgeS000G030082P01LogUp_exact q11EdgeS000G030082P01LogY_exact q11EdgeS000G030082P01LogH0_exact q11EdgeS000G030082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G030082P01LogDown = N3.frac (8855733955) (8589934592) := rfl
  have hBridge5 : q11EdgeS000G030082P01LogUp = N3.frac (1133533946241) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G030082P01LogY = N3.frac (265799363) (17445668547) := rfl
  have hBridge7 : q11EdgeS000G030082P01LogH0 = N3.frac (37239748816421093658329605082614976464875897282381666362583392102306056174723706652301982820685406501764) (37236867141334700950526489860665404278117449226733897060252475199547100373066145465985970918927324921995) := rfl
  have hBridge8 : q11EdgeS000G030082P01LogP6 = N3.frac (124350412315641089914665132508601337184505325906802674574730120953675488149823257069333805819142448881) (794788187615137781676828977126568603312487586783624728747266198519117770268051288928944682562458387774955753586670199744241) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (8589934592 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8589934591 rfl
  have hInt11 : (0 : Int) * 8589934592 < (8855733955 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8855733954 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G030082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (17445668547 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17445668546 rfl
  have hInt15 : (0 : Int) * 17445668547 ≤ (265799363 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 265799363 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G030082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (17445668547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (37236867141334700950526489860665404278117449226733897060252475199547100373066145465985970918927324921995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (649622041876400595972250987252524855905792824346701019482782370467636397623452019906478111203587119370497399991265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (265799363 : Int) * (37239748816421093658329605082614976464875897282381666362583392102306056174723706652301982820685406501764 : Int) * (649622041876400595972250987252524855905792824346701019482782370467636397623452019906478111203587119370497399991265 : Int) = (9898301513684730634147348675000623118624005371710478042053192655172180562283777929180729517375124271564929576332 : Int) * 17445668547 * 37236867141334700950526489860665404278117449226733897060252475199547100373066145465985970918927324921995 := rfl
  have hBridge21 : (q11EdgeS000G030082P01LogY * q11EdgeS000G030082P01LogH0) = N3.frac (9898301513684730634147348675000623118624005371710478042053192655172180562283777929180729517375124271564929576332) (649622041876400595972250987252524855905792824346701019482782370467636397623452019906478111203587119370497399991265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (649622041876400595972250987252524855905792824346701019482782370467636397623452019906478111203587119370497399991265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (649622041876400595972250987252524855905792824346701019482782370467636397623452019906478111203587119370497399991265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (9898301513684730634147348675000623118624005371710478042053192655172180562283777929180729517375124271564929576332 : Int) * (649622041876400595972250987252524855905792824346701019482782370467636397623452019906478111203587119370497399991265 : Int) = (19796603027369461268294697350001246237248010743420956084106385310344361124567555858361459034750248543129859152664 : Int) * 1 * 649622041876400595972250987252524855905792824346701019482782370467636397623452019906478111203587119370497399991265 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G030082P01LogY * q11EdgeS000G030082P01LogH0)) = N3.frac (19796603027369461268294697350001246237248010743420956084106385310344361124567555858361459034750248543129859152664) (649622041876400595972250987252524855905792824346701019482782370467636397623452019906478111203587119370497399991265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (17445668547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (794788187615137781676828977126568603312487586783624728747266198519117770268051288928944682562458387774955753586670199744241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (13865611286204544138870808204955160320846384705079014824957588631741230862954114130250499566482779658601874904663654742140312658087827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (265799363 : Int) * (124350412315641089914665132508601337184505325906802674574730120953675488149823257069333805819142448881 : Int) * (13865611286204544138870808204955160320846384705079014824957588631741230862954114130250499566482779658601874904663654742140312658087827 : Int) = (33052260382284756635943716579096827444589729096135548268659562046399897258937070291614172421093756118829862803 : Int) * 17445668547 * 794788187615137781676828977126568603312487586783624728747266198519117770268051288928944682562458387774955753586670199744241 := rfl
  have hBridge31 : (q11EdgeS000G030082P01LogY * q11EdgeS000G030082P01LogP6) = N3.frac (33052260382284756635943716579096827444589729096135548268659562046399897258937070291614172421093756118829862803) (13865611286204544138870808204955160320846384705079014824957588631741230862954114130250499566482779658601874904663654742140312658087827) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (17445668547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (17445668547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (304351351051785091209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (265799363 : Int) * (265799363 : Int) * (304351351051785091209 : Int) = (70649301371205769 : Int) * 17445668547 * 17445668547 := rfl
  have hBridge36 : (q11EdgeS000G030082P01LogY * q11EdgeS000G030082P01LogY) = N3.frac (70649301371205769) (304351351051785091209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G030082P01LogY ^ 2) = (q11EdgeS000G030082P01LogY * q11EdgeS000G030082P01LogY) := pow_two q11EdgeS000G030082P01LogY
  have hBridge38 : (q11EdgeS000G030082P01LogY ^ 2) = N3.frac (70649301371205769) (304351351051785091209) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (304351351051785091209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (304351351051785091209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 304351351051785091209 - (70649301371205769 : Int) * 1) * (304351351051785091209 : Int) = (304280701750413885440 : Int) * 1 * 304351351051785091209 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G030082P01LogY ^ 2)) = N3.frac (304280701750413885440) (304351351051785091209) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (13865611286204544138870808204955160320846384705079014824957588631741230862954114130250499566482779658601874904663654742140312658087827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (304351351051785091209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (13862392651731361269356214527777760346580536076188329307837676642585155544250243756912442114087629859176596059506576157298586361528320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (304280701750413885440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (33052260382284756635943716579096827444589729096135548268659562046399897258937070291614172421093756118829862803 : Int) * 304351351051785091209 * (13862392651731361269356214527777760346580536076188329307837676642585155544250243756912442114087629859176596059506576157298586361528320 : Int) = (33052260382284756635943716579096827444589729096135548268659562046399897258937070291614172421093756118829862803 : Int) * 13865611286204544138870808204955160320846384705079014824957588631741230862954114130250499566482779658601874904663654742140312658087827 * (304280701750413885440 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G030082P01LogY * q11EdgeS000G030082P01LogP6) / ((1 : Rat) - (q11EdgeS000G030082P01LogY ^ 2))) = N3.frac (33052260382284756635943716579096827444589729096135548268659562046399897258937070291614172421093756118829862803) (13862392651731361269356214527777760346580536076188329307837676642585155544250243756912442114087629859176596059506576157298586361528320) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (13862392651731361269356214527777760346580536076188329307837676642585155544250243756912442114087629859176596059506576157298586361528320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (6931196325865680634678107263888880173290268038094164653918838321292577772125121878456221057043814929588298029753288078649293180764160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (33052260382284756635943716579096827444589729096135548268659562046399897258937070291614172421093756118829862803 : Int) * (6931196325865680634678107263888880173290268038094164653918838321292577772125121878456221057043814929588298029753288078649293180764160 : Int) = (33052260382284756635943716579096827444589729096135548268659562046399897258937070291614172421093756118829862803 : Int) * 1 * 13862392651731361269356214527777760346580536076188329307837676642585155544250243756912442114087629859176596059506576157298586361528320 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G030082P01LogY * q11EdgeS000G030082P01LogP6) / ((1 : Rat) - (q11EdgeS000G030082P01LogY ^ 2)))) = N3.frac (33052260382284756635943716579096827444589729096135548268659562046399897258937070291614172421093756118829862803) (6931196325865680634678107263888880173290268038094164653918838321292577772125121878456221057043814929588298029753288078649293180764160) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS000G030082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G030082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G030082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G030082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1133533946241 : Int) * 8589934592 - (8855733955 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 8589934592 := rfl
  have hBridge70 : (q11EdgeS000G030082P01LogUp - q11EdgeS000G030082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1133533946240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8855733955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 8589934592 * (1133533946240 : Int) = (1 : Int) * 1099511627776 * (8855733955 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G030082P01LogUp - q11EdgeS000G030082P01LogDown) / q11EdgeS000G030082P01LogDown) = N3.frac (1) (1133533946240) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (649622041876400595972250987252524855905792824346701019482782370467636397623452019906478111203587119370497399991265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (6931196325865680634678107263888880173290268038094164653918838321292577772125121878456221057043814929588298029753288078649293180764160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (533702117091657408870214259319443773343350638933250678351750550739528488453634384641129021392373749578298948291003182055995574918840320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((19796603027369461268294697350001246237248010743420956084106385310344361124567555858361459034750248543129859152664 : Int) * 6931196325865680634678107263888880173290268038094164653918838321292577772125121878456221057043814929588298029753288078649293180764160 - (33052260382284756635943716579096827444589729096135548268659562046399897258937070291614172421093756118829862803 : Int) * 649622041876400595972250987252524855905792824346701019482782370467636397623452019906478111203587119370497399991265) * (533702117091657408870214259319443773343350638933250678351750550739528488453634384641129021392373749578298948291003182055995574918840320 : Int) = (16264055505894338673872192903801520402467240587341032059944185415043822483443817694386721232278445432261238027624617180054103690957001 : Int) * 649622041876400595972250987252524855905792824346701019482782370467636397623452019906478111203587119370497399991265 * 6931196325865680634678107263888880173290268038094164653918838321292577772125121878456221057043814929588298029753288078649293180764160 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G030082P01LogY * q11EdgeS000G030082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G030082P01LogY * q11EdgeS000G030082P01LogP6) / ((1 : Rat) - (q11EdgeS000G030082P01LogY ^ 2))))) = N3.frac (16264055505894338673872192903801520402467240587341032059944185415043822483443817694386721232278445432261238027624617180054103690957001) (533702117091657408870214259319443773343350638933250678351750550739528488453634384641129021392373749578298948291003182055995574918840320) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G030082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (533702117091657408870214259319443773343350638933250678351750550739528488453634384641129021392373749578298948291003182055995574918840320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (50897800168195477377911973888344170889220298665356700740027480195954178662646711792099859370458006818609137372112577634429509632000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((16264055505894338673872192903801520402467240587341032059944185415043822483443817694386721232278445432261238027624617180054103690957001 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 533702117091657408870214259319443773343350638933250678351750550739528488453634384641129021392373749578298948291003182055995574918840320) * (50897800168195477377911973888344170889220298665356700740027480195954178662646711792099859370458006818609137372112577634429509632000000000000000000000 : Int) = (72110394568234119589391358996230036676873723398309311305919405539583035133450809660355352626131085039162798994143688482761086812329754180185403374713 : Int) * 533702117091657408870214259319443773343350638933250678351750550739528488453634384641129021392373749578298948291003182055995574918840320 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G030082P01LogY * q11EdgeS000G030082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G030082P01LogY * q11EdgeS000G030082P01LogP6) / ((1 : Rat) - (q11EdgeS000G030082P01LogY ^ 2))))) + ((q11EdgeS000G030082P01LogK : Rat) * L2.lo)) = N3.frac (72110394568234119589391358996230036676873723398309311305919405539583035133450809660355352626131085039162798994143688482761086812329754180185403374713) (50897800168195477377911973888344170889220298665356700740027480195954178662646711792099859370458006818609137372112577634429509632000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (649622041876400595972250987252524855905792824346701019482782370467636397623452019906478111203587119370497399991265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (6931196325865680634678107263888880173290268038094164653918838321292577772125121878456221057043814929588298029753288078649293180764160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (533702117091657408870214259319443773343350638933250678351750550739528488453634384641129021392373749578298948291003182055995574918840320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((19796603027369461268294697350001246237248010743420956084106385310344361124567555858361459034750248543129859152664 : Int) * 6931196325865680634678107263888880173290268038094164653918838321292577772125121878456221057043814929588298029753288078649293180764160 + (33052260382284756635943716579096827444589729096135548268659562046399897258937070291614172421093756118829862803 : Int) * 649622041876400595972250987252524855905792824346701019482782370467636397623452019906478111203587119370497399991265) * (533702117091657408870214259319443773343350638933250678351750550739528488453634384641129021392373749578298948291003182055995574918840320 : Int) = (16264055505894338673877282951900392254989175919694212971370652233324627357877191266941866816456321741086146610177465618496403489828663 : Int) * 649622041876400595972250987252524855905792824346701019482782370467636397623452019906478111203587119370497399991265 * 6931196325865680634678107263888880173290268038094164653918838321292577772125121878456221057043814929588298029753288078649293180764160 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G030082P01LogY * q11EdgeS000G030082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G030082P01LogY * q11EdgeS000G030082P01LogP6) / ((1 : Rat) - (q11EdgeS000G030082P01LogY ^ 2))))) = N3.frac (16264055505894338673877282951900392254989175919694212971370652233324627357877191266941866816456321741086146610177465618496403489828663) (533702117091657408870214259319443773343350638933250678351750550739528488453634384641129021392373749578298948291003182055995574918840320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (533702117091657408870214259319443773343350638933250678351750550739528488453634384641129021392373749578298948291003182055995574918840320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1133533946240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (533702117091657408870214259319443773343350638933250678351750550739528488453634384641129021392373749578298948291003182055995574918840320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((16264055505894338673877282951900392254989175919694212971370652233324627357877191266941866816456321741086146610177465618496403489828663 : Int) * 1133533946240 + (1 : Int) * 533702117091657408870214259319443773343350638933250678351750550739528488453634384641129021392373749578298948291003182055995574918840320) * (533702117091657408870214259319443773343350638933250678351750550739528488453634384641129021392373749578298948291003182055995574918840320 : Int) = (16264055506365168964281888213870296239185046501179508603952245627028046396243341722965138196452156369750521376682119555282771453816631 : Int) * 533702117091657408870214259319443773343350638933250678351750550739528488453634384641129021392373749578298948291003182055995574918840320 * 1133533946240 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G030082P01LogY * q11EdgeS000G030082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G030082P01LogY * q11EdgeS000G030082P01LogP6) / ((1 : Rat) - (q11EdgeS000G030082P01LogY ^ 2))))) + ((q11EdgeS000G030082P01LogUp - q11EdgeS000G030082P01LogDown) / q11EdgeS000G030082P01LogDown)) = N3.frac (16264055506365168964281888213870296239185046501179508603952245627028046396243341722965138196452156369750521376682119555282771453816631) (533702117091657408870214259319443773343350638933250678351750550739528488453634384641129021392373749578298948291003182055995574918840320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G030082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (533702117091657408870214259319443773343350638933250678351750550739528488453634384641129021392373749578298948291003182055995574918840320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (50897800168195477377911973888344170889220298665356700740027480195954178662646711792099859370458006818609137372112577634429509632000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((16264055506365168964281888213870296239185046501179508603952245627028046396243341722965138196452156369750521376682119555282771453816631 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 533702117091657408870214259319443773343350638933250678351750550739528488453634384641129021392373749578298948291003182055995574918840320) * (50897800168195477377911973888344170889220298665356700740027480195954178662646711792099859370458006818609137372112577634429509632000000000000000000000 : Int) = (72110394568279021465028136830574146274505009488442726918206427318629162955325716689512750272184492680265736825244366914690223628301284747746742862727 : Int) * 533702117091657408870214259319443773343350638933250678351750550739528488453634384641129021392373749578298948291003182055995574918840320 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G030082P01LogY * q11EdgeS000G030082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G030082P01LogY * q11EdgeS000G030082P01LogP6) / ((1 : Rat) - (q11EdgeS000G030082P01LogY ^ 2))))) + ((q11EdgeS000G030082P01LogUp - q11EdgeS000G030082P01LogDown) / q11EdgeS000G030082P01LogDown)) + ((q11EdgeS000G030082P01LogK : Rat) * L2.hi)) = N3.frac (72110394568279021465028136830574146274505009488442726918206427318629162955325716689512750272184492680265736825244366914690223628301284747746742862727) (50897800168195477377911973888344170889220298665356700740027480195954178662646711792099859370458006818609137372112577634429509632000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (50897800168195477377911973888344170889220298665356700740027480195954178662646711792099859370458006818609137372112577634429509632000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1557753322329 : Int) * 50897800168195477377911973888344170889220298665356700740027480195954178662646711792099859370458006818609137372112577634429509632000000000000000000000 ≤ (72110394568234119589391358996230036676873723398309311305919405539583035133450809660355352626131085039162798994143688482761086812329754180185403374713 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44685645439403065575240382649762890132004126668945699087340803906739731151561990887223148495250426030098251476798030129228872605593270005854306828288 rfl
  have hInt114 : (72110394568234119589391358996230036676873723398309311305919405539583035133450809660355352626131085039162798994143688482761086812329754180185403374713 : Int) * 1099511627776 < ((1557753322329 : Int)+1) * 50897800168195477377911973888344170889220298665356700740027480195954178662646711792099859370458006818609137372112577634429509632000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6212154728792411802671591238581280757216171996411001652686676289214447511084720904876710875207580788510885895314547505200637026406729994145693171711 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G030082P01LogY * q11EdgeS000G030082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G030082P01LogY * q11EdgeS000G030082P01LogP6) / ((1 : Rat) - (q11EdgeS000G030082P01LogY ^ 2))))) + ((q11EdgeS000G030082P01LogK : Rat) * L2.lo))) = N3.frac (1557753322329) 1099511627776 := root129_rdn_cert (1557753322329 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (50897800168195477377911973888344170889220298665356700740027480195954178662646711792099859370458006818609137372112577634429509632000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1557753322331 : Int)-1) * 50897800168195477377911973888344170889220298665356700740027480195954178662646711792099859370458006818609137372112577634429509632000000000000000000000 < (72110394568279021465028136830574146274505009488442726918206427318629162955325716689512750272184492680265736825244366914690223628301284747746742862727 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43157979642796701368696429770338482069722280880024020745484733730225960366429858619416226825559997860727014533025884906266692187102793199073888305151 rfl
  have hInt118 : (72110394568279021465028136830574146274505009488442726918206427318629162955325716689512750272184492680265736825244366914690223628301284747746742862727 : Int) * 1099511627776 ≤ (1557753322331 : Int) * 50897800168195477377911973888344170889220298665356700740027480195954178662646711792099859370458006818609137372112577634429509632000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7739820525398776009215544118005688819498017785332679994542746465728218296216853172683632544898008957882122839086692728162817444897206800926111694848 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G030082P01LogY * q11EdgeS000G030082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G030082P01LogY * q11EdgeS000G030082P01LogP6) / ((1 : Rat) - (q11EdgeS000G030082P01LogY ^ 2))))) + ((q11EdgeS000G030082P01LogUp - q11EdgeS000G030082P01LogDown) / q11EdgeS000G030082P01LogDown)) + ((q11EdgeS000G030082P01LogK : Rat) * L2.hi))) = N3.frac (1557753322331) 1099511627776 := root129_rup_cert (1557753322331 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G030082P01LogPositive.lo = N3.frac (1557753322329) (1099511627776) := rfl
  have hBridge121 : q11EdgeS000G030082P01LogPositive.hi = N3.frac (1557753322331) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1557753322329 : Int) * 1099511627776 = (1557753322329 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G030082P01LogY * q11EdgeS000G030082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G030082P01LogY * q11EdgeS000G030082P01LogP6) / ((1 : Rat) - (q11EdgeS000G030082P01LogY ^ 2))))) + ((q11EdgeS000G030082P01LogK : Rat) * L2.lo))) = q11EdgeS000G030082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1557753322331 : Int) * 1099511627776 = (1557753322331 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G030082P01LogY * q11EdgeS000G030082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G030082P01LogY * q11EdgeS000G030082P01LogP6) / ((1 : Rat) - (q11EdgeS000G030082P01LogY ^ 2))))) + ((q11EdgeS000G030082P01LogUp - q11EdgeS000G030082P01LogDown) / q11EdgeS000G030082P01LogDown)) + ((q11EdgeS000G030082P01LogK : Rat) * L2.hi))) = q11EdgeS000G030082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G030082P01LogValue : QI := ⟨((1557753322329 : Rat) / 1099511627776), ((1557753322331 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G030082P01LogValue_exact : logI q11EdgeS000G030082P01LogArgument = q11EdgeS000G030082P01LogValue := by
  refine q11LogI082_exact q11EdgeS000G030082P01LogArgument q11EdgeS000G030082P01LogK q11EdgeS000G030082P01LogPositive q11EdgeS000G030082P01LogValue q11EdgeS000G030082P01LogK_exact q11EdgeS000G030082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G030082P01LogArgument = N3.frac (66052620168908402729391698529248715569) (16017522933845047429065206977506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (16017522933845047429065206977506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16017522933845047429065206977506249999 rfl
  have hInt7 : (0 : Int) * 16017522933845047429065206977506250000 < (66052620168908402729391698529248715569 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 66052620168908402729391698529248715568 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G030082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G030082P01LogPositive.lo = N3.frac (1557753322329) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G030082P01LogPositive.hi = N3.frac (1557753322331) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G030082P01LogValue.lo = N3.frac (1557753322329) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G030082P01LogValue.hi = N3.frac (1557753322331) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1557753322329 : Int) * 1099511627776 = (1557753322329 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G030082P01LogPositive.lo = q11EdgeS000G030082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1557753322331 : Int) * 1099511627776 = (1557753322331 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G030082P01LogPositive.hi = q11EdgeS000G030082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G030082P01AtanMagnitude : Rat := ((8124449934190142087 : Rat) / 214320871000000000)
def q11EdgeS000G030082P01AtanReduced : Rat := ((214320871000000000 : Rat) / 8124449934190142087)
def q11EdgeS000G030082P01AtanRatio : Rat := ((214320871000000000 : Rat) / 8124449934190142087)
def q11EdgeS000G030082P01AtanDown : Rat := ((7251207517 : Rat) / 274877906944)
def q11EdgeS000G030082P01AtanUp : Rat := ((29004830069 : Rat) / 1099511627776)
def q11EdgeS000G030082P01AtanIndex : Nat := 0
theorem q11EdgeS000G030082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G030082P01AtanArgument = q11EdgeS000G030082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS000G030082P01AtanArgument = N3.frac (8124449934190142087) (214320871000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (214320871000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 214320870999999999 rfl
  have hInt5 : (0 : Int) * 214320871000000000 ≤ (8124449934190142087 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8124449934190142087 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G030082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G030082P01AtanMagnitude = N3.frac (8124449934190142087) (214320871000000000) := rfl
  have hInt8 : (214320871000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (214320871000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8124449934190142087 : Int) * 214320871000000000 = (8124449934190142087 : Int) * 214320871000000000 := rfl
  have hBridge11 : q11EdgeS000G030082P01AtanArgument = q11EdgeS000G030082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G030082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS000G030082P01AtanMagnitude = q11EdgeS000G030082P01AtanReduced := by
  have hBridge1 : q11EdgeS000G030082P01AtanMagnitude = N3.frac (8124449934190142087) (214320871000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (214320871000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 214320870999999999 rfl
  have hInt5 : (1 : Int) * 214320871000000000 < (8124449934190142087 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7910129063190142086 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G030082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (214320871000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8124449934190142087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8124449934190142087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 214320871000000000 * (8124449934190142087 : Int) = (214320871000000000 : Int) * 1 * (8124449934190142087 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G030082P01AtanMagnitude) = N3.frac (214320871000000000) (8124449934190142087) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G030082P01AtanReduced = N3.frac (214320871000000000) (8124449934190142087) := rfl
  have hInt14 : (8124449934190142087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (8124449934190142087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (214320871000000000 : Int) * 8124449934190142087 = (214320871000000000 : Int) * 8124449934190142087 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G030082P01AtanMagnitude) = q11EdgeS000G030082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G030082P01AtanIndex_exact : atIdx q11EdgeS000G030082P01AtanReduced = q11EdgeS000G030082P01AtanIndex := by
  have hBridge1 : q11EdgeS000G030082P01AtanReduced = N3.frac (214320871000000000) (8124449934190142087) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8124449934190142087 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8124449934190142086 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (214320871000000000 : Int) * 8 < (1 : Int) * 8124449934190142087 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6409882966190142086 rfl
  have hBridge13 : q11EdgeS000G030082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G030082P01AtanIndex]
theorem q11EdgeS000G030082P01AtanRatio_exact : (q11EdgeS000G030082P01AtanReduced - (q11EdgeS000G030082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS000G030082P01AtanReduced * ((q11EdgeS000G030082P01AtanIndex : Rat) / 4)) = q11EdgeS000G030082P01AtanRatio := by
  have hBridge1 : q11EdgeS000G030082P01AtanReduced = N3.frac (214320871000000000) (8124449934190142087) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G030082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G030082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G030082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G030082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8124449934190142087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8124449934190142087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((214320871000000000 : Int) * 1 - (0 : Int) * 8124449934190142087) * (8124449934190142087 : Int) = (214320871000000000 : Int) * 8124449934190142087 * 1 := rfl
  have hBridge16 : (q11EdgeS000G030082P01AtanReduced - ((q11EdgeS000G030082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (214320871000000000) (8124449934190142087) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8124449934190142087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (214320871000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 8124449934190142087 * 1 := rfl
  have hBridge22 : (q11EdgeS000G030082P01AtanReduced * ((q11EdgeS000G030082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G030082P01AtanReduced * ((q11EdgeS000G030082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8124449934190142087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8124449934190142087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (214320871000000000 : Int) * 1 * (8124449934190142087 : Int) = (214320871000000000 : Int) * 8124449934190142087 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G030082P01AtanReduced - ((q11EdgeS000G030082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G030082P01AtanReduced * ((q11EdgeS000G030082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (214320871000000000) (8124449934190142087) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G030082P01AtanRatio = N3.frac (214320871000000000) (8124449934190142087) := rfl
  have hInt35 : (8124449934190142087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (8124449934190142087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (214320871000000000 : Int) * 8124449934190142087 = (214320871000000000 : Int) * 8124449934190142087 := rfl
  have hBridge38 : ((q11EdgeS000G030082P01AtanReduced - ((q11EdgeS000G030082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G030082P01AtanReduced * ((q11EdgeS000G030082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G030082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G030082P01AtanDown_exact : rdn q11EdgeS000G030082P01AtanRatio = q11EdgeS000G030082P01AtanDown := by
  have hBridge1 : q11EdgeS000G030082P01AtanRatio = N3.frac (214320871000000000) (8124449934190142087) := rfl
  have hInt2 : 0 < (8124449934190142087 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (29004830068 : Int) * 8124449934190142087 ≤ (214320871000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2421258461790128084 rfl
  have hInt4 : (214320871000000000 : Int) * 1099511627776 < ((29004830068 : Int)+1) * 8124449934190142087 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5703191472400014002 rfl
  have hBridge5 : (rdn q11EdgeS000G030082P01AtanRatio) = N3.frac (29004830068) 1099511627776 := root129_rdn_cert (29004830068 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G030082P01AtanDown = N3.frac (7251207517) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (29004830068 : Int) * 274877906944 = (7251207517 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G030082P01AtanRatio) = q11EdgeS000G030082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G030082P01AtanUp_exact : rup q11EdgeS000G030082P01AtanRatio = q11EdgeS000G030082P01AtanUp := by
  have hBridge1 : q11EdgeS000G030082P01AtanRatio = N3.frac (214320871000000000) (8124449934190142087) := rfl
  have hInt2 : 0 < (8124449934190142087 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((29004830069 : Int)-1) * 8124449934190142087 < (214320871000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2421258461790128083 rfl
  have hInt4 : (214320871000000000 : Int) * 1099511627776 ≤ (29004830069 : Int) * 8124449934190142087 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5703191472400014003 rfl
  have hBridge5 : (rup q11EdgeS000G030082P01AtanRatio) = N3.frac (29004830069) 1099511627776 := root129_rup_cert (29004830069 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G030082P01AtanUp = N3.frac (29004830069) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (29004830069 : Int) * 1099511627776 = (29004830069 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G030082P01AtanRatio) = q11EdgeS000G030082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G030082P01AtanH0 : Rat := ((8531018448688608621876430334158259977285513806616730493489415145943255920436843622686965936358261514108708027409142733 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS000G030082P01AtanH1 : Rat := ((37628714809389921738553146579289828214377385281195621347426206748576956515203773833126542235163 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS000G030082P01AtanH2 : Rat := ((298783380519612225984288096708310390909284707083957078722582563635637053 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS000G030082P01AtanH3 : Rat := ((564884352323605633200148283644807915796173201519 : Rat) / (693 * 2 ^ 152))
def q11EdgeS000G030082P01AtanH4 : Rat := ((830663280890966181862895 : Rat) / (99 * 2 ^ 76))
def q11EdgeS000G030082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G030082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G030082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G030082P01AtanP1 : Rat := ((52580010454597305289 : Rat) / (1 * 2 ^ 76))
def q11EdgeS000G030082P01AtanP2 : Rat := ((2764657499405561922796055756020267373521 : Rat) / (1 * 2 ^ 152))
def q11EdgeS000G030082P01AtanP3 : Rat := ((145365720222125289233029409054015625707019102081932231852569 : Rat) / (1 * 2 ^ 228))
def q11EdgeS000G030082P01AtanP4 : Rat := ((7643331089019414623498429660229127069874923548569136789425198840181439731937441 : Rat) / (1 * 2 ^ 304))
def q11EdgeS000G030082P01AtanP5 : Rat := ((401886428568589427597557331765730725088567199206905353533763945454256926899158645125529189726425449 : Rat) / (1 * 2 ^ 380))
def q11EdgeS000G030082P01AtanP6 : Rat := ((21131192615697205248474779773479971361850262081225790179312075266941247039857010534506554766481152162419122229751899761 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS000G030082P01AtanH6_exact : hsum (-q11EdgeS000G030082P01AtanDown ^ 2) 6 0 = q11EdgeS000G030082P01AtanH6 := by
  have hBridge1 : q11EdgeS000G030082P01AtanDown = N3.frac (7251207517) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7251207517 : Int) * (7251207517 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (52580010454597305289 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G030082P01AtanDown * q11EdgeS000G030082P01AtanDown) = N3.frac (52580010454597305289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P01AtanDown ^ 2) = (q11EdgeS000G030082P01AtanDown * q11EdgeS000G030082P01AtanDown) := pow_two q11EdgeS000G030082P01AtanDown
  have hBridge8 : (q11EdgeS000G030082P01AtanDown ^ 2) = N3.frac (52580010454597305289) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G030082P01AtanDown ^ 2)) = N3.frac (-52580010454597305289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (52580010454597305289) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G030082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G030082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G030082P01AtanH5_exact : hsum (-q11EdgeS000G030082P01AtanDown ^ 2) 5 1 = q11EdgeS000G030082P01AtanH5 := by
  have hBridge1 : q11EdgeS000G030082P01AtanDown = N3.frac (7251207517) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7251207517 : Int) * (7251207517 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (52580010454597305289 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G030082P01AtanDown * q11EdgeS000G030082P01AtanDown) = N3.frac (52580010454597305289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P01AtanDown ^ 2) = (q11EdgeS000G030082P01AtanDown * q11EdgeS000G030082P01AtanDown) := pow_two q11EdgeS000G030082P01AtanDown
  have hBridge8 : (q11EdgeS000G030082P01AtanDown ^ 2) = N3.frac (52580010454597305289) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G030082P01AtanDown ^ 2)) = N3.frac (-52580010454597305289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (52580010454597305289) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G030082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G030082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-52580010454597305289 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G030082P01AtanDown ^ 2)) * q11EdgeS000G030082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G030082P01AtanDown ^ 2)) * q11EdgeS000G030082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G030082P01AtanDown ^ 2)) * q11EdgeS000G030082P01AtanH6)) = q11EdgeS000G030082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G030082P01AtanDown ^ 2) 5 0 q11EdgeS000G030082P01AtanH6 q11EdgeS000G030082P01AtanH5 q11EdgeS000G030082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_6f36b9a4f180ff3b : q11EdgeS000G030082P01AtanH4 = N3.frac (830663280890966181862895) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G030082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082P01AtanH4_exact : hsum (-q11EdgeS000G030082P01AtanDown ^ 2) 4 2 = q11EdgeS000G030082P01AtanH4 := by
  have hBridge1 : q11EdgeS000G030082P01AtanDown = N3.frac (7251207517) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7251207517 : Int) * (7251207517 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (52580010454597305289 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G030082P01AtanDown * q11EdgeS000G030082P01AtanDown) = N3.frac (52580010454597305289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P01AtanDown ^ 2) = (q11EdgeS000G030082P01AtanDown * q11EdgeS000G030082P01AtanDown) := pow_two q11EdgeS000G030082P01AtanDown
  have hBridge8 : (q11EdgeS000G030082P01AtanDown ^ 2) = N3.frac (52580010454597305289) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G030082P01AtanDown ^ 2)) = N3.frac (-52580010454597305289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (52580010454597305289) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G030082P01AtanH4 = N3.frac (830663280890966181862895) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_6f36b9a4f180ff3b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G030082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-52580010454597305289 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-52580010454597305289 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G030082P01AtanDown ^ 2)) * q11EdgeS000G030082P01AtanH5) = N3.frac (-52580010454597305289) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-52580010454597305289 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (830663280890966181862895 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G030082P01AtanDown ^ 2)) * q11EdgeS000G030082P01AtanH5)) = N3.frac (830663280890966181862895) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (830663280890966181862895 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (830663280890966181862895 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G030082P01AtanDown ^ 2)) * q11EdgeS000G030082P01AtanH5)) = q11EdgeS000G030082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G030082P01AtanDown ^ 2) 4 1 q11EdgeS000G030082P01AtanH5 q11EdgeS000G030082P01AtanH4 q11EdgeS000G030082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_09b34996a62ad373 : q11EdgeS000G030082P01AtanH3 = N3.frac (564884352323605633200148283644807915796173201519) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G030082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082P01AtanH3_exact : hsum (-q11EdgeS000G030082P01AtanDown ^ 2) 3 3 = q11EdgeS000G030082P01AtanH3 := by
  have hBridge1 : q11EdgeS000G030082P01AtanDown = N3.frac (7251207517) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7251207517 : Int) * (7251207517 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (52580010454597305289 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G030082P01AtanDown * q11EdgeS000G030082P01AtanDown) = N3.frac (52580010454597305289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P01AtanDown ^ 2) = (q11EdgeS000G030082P01AtanDown * q11EdgeS000G030082P01AtanDown) := pow_two q11EdgeS000G030082P01AtanDown
  have hBridge8 : (q11EdgeS000G030082P01AtanDown ^ 2) = N3.frac (52580010454597305289) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G030082P01AtanDown ^ 2)) = N3.frac (-52580010454597305289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (52580010454597305289) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G030082P01AtanH3 = N3.frac (564884352323605633200148283644807915796173201519) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_09b34996a62ad373
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G030082P01AtanH4 = N3.frac (830663280890966181862895) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_6f36b9a4f180ff3b
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-52580010454597305289 : Int) * (830663280890966181862895 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-43676283993497099847565751027451173056351655 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G030082P01AtanDown ^ 2)) * q11EdgeS000G030082P01AtanH4) = N3.frac (-43676283993497099847565751027451173056351655) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-43676283993497099847565751027451173056351655 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (564884352323605633200148283644807915796173201519 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G030082P01AtanDown ^ 2)) * q11EdgeS000G030082P01AtanH4)) = N3.frac (564884352323605633200148283644807915796173201519) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (564884352323605633200148283644807915796173201519 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (564884352323605633200148283644807915796173201519 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G030082P01AtanDown ^ 2)) * q11EdgeS000G030082P01AtanH4)) = q11EdgeS000G030082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G030082P01AtanDown ^ 2) 3 2 q11EdgeS000G030082P01AtanH4 q11EdgeS000G030082P01AtanH3 q11EdgeS000G030082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_3a1ff0e1de889ec5 : q11EdgeS000G030082P01AtanH2 = N3.frac (298783380519612225984288096708310390909284707083957078722582563635637053) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G030082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082P01AtanH2_exact : hsum (-q11EdgeS000G030082P01AtanDown ^ 2) 2 4 = q11EdgeS000G030082P01AtanH2 := by
  have hBridge1 : q11EdgeS000G030082P01AtanDown = N3.frac (7251207517) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7251207517 : Int) * (7251207517 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (52580010454597305289 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G030082P01AtanDown * q11EdgeS000G030082P01AtanDown) = N3.frac (52580010454597305289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P01AtanDown ^ 2) = (q11EdgeS000G030082P01AtanDown * q11EdgeS000G030082P01AtanDown) := pow_two q11EdgeS000G030082P01AtanDown
  have hBridge8 : (q11EdgeS000G030082P01AtanDown ^ 2) = N3.frac (52580010454597305289) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G030082P01AtanDown ^ 2)) = N3.frac (-52580010454597305289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (52580010454597305289) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G030082P01AtanH2 = N3.frac (298783380519612225984288096708310390909284707083957078722582563635637053) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_3a1ff0e1de889ec5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G030082P01AtanH3 = N3.frac (564884352323605633200148283644807915796173201519) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_09b34996a62ad373
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-52580010454597305289 : Int) * (564884352323605633200148283644807915796173201519 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-29701625150813611795953315312654800000790054634557789578853361533991 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G030082P01AtanDown ^ 2)) * q11EdgeS000G030082P01AtanH3) = N3.frac (-29701625150813611795953315312654800000790054634557789578853361533991) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-29701625150813611795953315312654800000790054634557789578853361533991 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298783380519612225984288096708310390909284707083957078722582563635637053 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G030082P01AtanDown ^ 2)) * q11EdgeS000G030082P01AtanH3)) = N3.frac (298783380519612225984288096708310390909284707083957078722582563635637053) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298783380519612225984288096708310390909284707083957078722582563635637053 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298783380519612225984288096708310390909284707083957078722582563635637053 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G030082P01AtanDown ^ 2)) * q11EdgeS000G030082P01AtanH3)) = q11EdgeS000G030082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G030082P01AtanDown ^ 2) 2 3 q11EdgeS000G030082P01AtanH3 q11EdgeS000G030082P01AtanH2 q11EdgeS000G030082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_bf314da3c1ddf8f1 : q11EdgeS000G030082P01AtanH1 = N3.frac (37628714809389921738553146579289828214377385281195621347426206748576956515203773833126542235163) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G030082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082P01AtanH1_exact : hsum (-q11EdgeS000G030082P01AtanDown ^ 2) 1 5 = q11EdgeS000G030082P01AtanH1 := by
  have hBridge1 : q11EdgeS000G030082P01AtanDown = N3.frac (7251207517) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7251207517 : Int) * (7251207517 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (52580010454597305289 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G030082P01AtanDown * q11EdgeS000G030082P01AtanDown) = N3.frac (52580010454597305289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P01AtanDown ^ 2) = (q11EdgeS000G030082P01AtanDown * q11EdgeS000G030082P01AtanDown) := pow_two q11EdgeS000G030082P01AtanDown
  have hBridge8 : (q11EdgeS000G030082P01AtanDown ^ 2) = N3.frac (52580010454597305289) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G030082P01AtanDown ^ 2)) = N3.frac (-52580010454597305289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (52580010454597305289) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G030082P01AtanH1 = N3.frac (37628714809389921738553146579289828214377385281195621347426206748576956515203773833126542235163) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_bf314da3c1ddf8f1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G030082P01AtanH2 = N3.frac (298783380519612225984288096708310390909284707083957078722582563635637053) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_3a1ff0e1de889ec5
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-52580010454597305289 : Int) * (298783380519612225984288096708310390909284707083957078722582563635637053 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-15710033271381135687729742515480201853750633750880564329668755492009904422688497142641273317 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G030082P01AtanDown ^ 2)) * q11EdgeS000G030082P01AtanH2) = N3.frac (-15710033271381135687729742515480201853750633750880564329668755492009904422688497142641273317) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-15710033271381135687729742515480201853750633750880564329668755492009904422688497142641273317 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37628714809389921738553146579289828214377385281195621347426206748576956515203773833126542235163 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G030082P01AtanDown ^ 2)) * q11EdgeS000G030082P01AtanH2)) = N3.frac (37628714809389921738553146579289828214377385281195621347426206748576956515203773833126542235163) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37628714809389921738553146579289828214377385281195621347426206748576956515203773833126542235163 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37628714809389921738553146579289828214377385281195621347426206748576956515203773833126542235163 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G030082P01AtanDown ^ 2)) * q11EdgeS000G030082P01AtanH2)) = q11EdgeS000G030082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G030082P01AtanDown ^ 2) 1 4 q11EdgeS000G030082P01AtanH2 q11EdgeS000G030082P01AtanH1 q11EdgeS000G030082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_7f0d68d3109d06ba : q11EdgeS000G030082P01AtanH0 = N3.frac (8531018448688608621876430334158259977285513806616730493489415145943255920436843622686965936358261514108708027409142733) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G030082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082P01AtanH0_exact : hsum (-q11EdgeS000G030082P01AtanDown ^ 2) 0 6 = q11EdgeS000G030082P01AtanH0 := by
  have hBridge1 : q11EdgeS000G030082P01AtanDown = N3.frac (7251207517) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7251207517 : Int) * (7251207517 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (52580010454597305289 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G030082P01AtanDown * q11EdgeS000G030082P01AtanDown) = N3.frac (52580010454597305289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P01AtanDown ^ 2) = (q11EdgeS000G030082P01AtanDown * q11EdgeS000G030082P01AtanDown) := pow_two q11EdgeS000G030082P01AtanDown
  have hBridge8 : (q11EdgeS000G030082P01AtanDown ^ 2) = N3.frac (52580010454597305289) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G030082P01AtanDown ^ 2)) = N3.frac (-52580010454597305289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (52580010454597305289) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G030082P01AtanH0 = N3.frac (8531018448688608621876430334158259977285513806616730493489415145943255920436843622686965936358261514108708027409142733) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_7f0d68d3109d06ba
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G030082P01AtanH1 = N3.frac (37628714809389921738553146579289828214377385281195621347426206748576956515203773833126542235163) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_bf314da3c1ddf8f1
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-52580010454597305289 : Int) * (37628714809389921738553146579289828214377385281195621347426206748576956515203773833126542235163 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-1978518218070782532749287529091387377067229143442800538137144413708200703021050347436099465253029353477346741677107 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G030082P01AtanDown ^ 2)) * q11EdgeS000G030082P01AtanH1) = N3.frac (-1978518218070782532749287529091387377067229143442800538137144413708200703021050347436099465253029353477346741677107) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-1978518218070782532749287529091387377067229143442800538137144413708200703021050347436099465253029353477346741677107 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8531018448688608621876430334158259977285513806616730493489415145943255920436843622686965936358261514108708027409142733 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G030082P01AtanDown ^ 2)) * q11EdgeS000G030082P01AtanH1)) = N3.frac (8531018448688608621876430334158259977285513806616730493489415145943255920436843622686965936358261514108708027409142733) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8531018448688608621876430334158259977285513806616730493489415145943255920436843622686965936358261514108708027409142733 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8531018448688608621876430334158259977285513806616730493489415145943255920436843622686965936358261514108708027409142733 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G030082P01AtanDown ^ 2)) * q11EdgeS000G030082P01AtanH1)) = q11EdgeS000G030082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G030082P01AtanDown ^ 2) 0 5 q11EdgeS000G030082P01AtanH1 q11EdgeS000G030082P01AtanH0 q11EdgeS000G030082P01AtanH1_exact hBridge33
theorem q11EdgeS000G030082P01AtanP0_exact : (q11EdgeS000G030082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G030082P01AtanP0 := by
  have hBridge1 : q11EdgeS000G030082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G030082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_838eb63355b05b20 : q11EdgeS000G030082P01AtanP1 = N3.frac (52580010454597305289) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G030082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082P01AtanP1_exact : (q11EdgeS000G030082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G030082P01AtanP1 := by
  have hBridge1 : q11EdgeS000G030082P01AtanP1 = N3.frac (52580010454597305289) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_838eb63355b05b20
  have hBridge2 : q11EdgeS000G030082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G030082P01AtanDown = N3.frac (7251207517) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7251207517 : Int) * (7251207517 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (52580010454597305289 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G030082P01AtanDown * q11EdgeS000G030082P01AtanDown) = N3.frac (52580010454597305289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082P01AtanDown ^ 2) = (q11EdgeS000G030082P01AtanDown * q11EdgeS000G030082P01AtanDown) := pow_two q11EdgeS000G030082P01AtanDown
  have hBridge10 : (q11EdgeS000G030082P01AtanDown ^ 2) = N3.frac (52580010454597305289) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (52580010454597305289 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (52580010454597305289 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G030082P01AtanP0 * (q11EdgeS000G030082P01AtanDown ^ 2)) = N3.frac (52580010454597305289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (52580010454597305289 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (52580010454597305289 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G030082P01AtanP0 * (q11EdgeS000G030082P01AtanDown ^ 2)) = q11EdgeS000G030082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082P01AtanDown ^ 2) 0 q11EdgeS000G030082P01AtanP0 q11EdgeS000G030082P01AtanP1 q11EdgeS000G030082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_928a67cdae611440 : q11EdgeS000G030082P01AtanP2 = N3.frac (2764657499405561922796055756020267373521) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G030082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082P01AtanP2_exact : (q11EdgeS000G030082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G030082P01AtanP2 := by
  have hBridge1 : q11EdgeS000G030082P01AtanP2 = N3.frac (2764657499405561922796055756020267373521) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_928a67cdae611440
  have hBridge2 : q11EdgeS000G030082P01AtanP1 = N3.frac (52580010454597305289) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_838eb63355b05b20
  have hBridge3 : q11EdgeS000G030082P01AtanDown = N3.frac (7251207517) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7251207517 : Int) * (7251207517 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (52580010454597305289 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G030082P01AtanDown * q11EdgeS000G030082P01AtanDown) = N3.frac (52580010454597305289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082P01AtanDown ^ 2) = (q11EdgeS000G030082P01AtanDown * q11EdgeS000G030082P01AtanDown) := pow_two q11EdgeS000G030082P01AtanDown
  have hBridge10 : (q11EdgeS000G030082P01AtanDown ^ 2) = N3.frac (52580010454597305289) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (52580010454597305289 : Int) * (52580010454597305289 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (2764657499405561922796055756020267373521 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G030082P01AtanP1 * (q11EdgeS000G030082P01AtanDown ^ 2)) = N3.frac (2764657499405561922796055756020267373521) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2764657499405561922796055756020267373521 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (2764657499405561922796055756020267373521 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G030082P01AtanP1 * (q11EdgeS000G030082P01AtanDown ^ 2)) = q11EdgeS000G030082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082P01AtanDown ^ 2) 1 q11EdgeS000G030082P01AtanP1 q11EdgeS000G030082P01AtanP2 q11EdgeS000G030082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_65773efed3cda9c7 : q11EdgeS000G030082P01AtanP3 = N3.frac (145365720222125289233029409054015625707019102081932231852569) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G030082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082P01AtanP3_exact : (q11EdgeS000G030082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G030082P01AtanP3 := by
  have hBridge1 : q11EdgeS000G030082P01AtanP3 = N3.frac (145365720222125289233029409054015625707019102081932231852569) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_65773efed3cda9c7
  have hBridge2 : q11EdgeS000G030082P01AtanP2 = N3.frac (2764657499405561922796055756020267373521) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_928a67cdae611440
  have hBridge3 : q11EdgeS000G030082P01AtanDown = N3.frac (7251207517) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7251207517 : Int) * (7251207517 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (52580010454597305289 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G030082P01AtanDown * q11EdgeS000G030082P01AtanDown) = N3.frac (52580010454597305289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082P01AtanDown ^ 2) = (q11EdgeS000G030082P01AtanDown * q11EdgeS000G030082P01AtanDown) := pow_two q11EdgeS000G030082P01AtanDown
  have hBridge10 : (q11EdgeS000G030082P01AtanDown ^ 2) = N3.frac (52580010454597305289) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2764657499405561922796055756020267373521 : Int) * (52580010454597305289 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (145365720222125289233029409054015625707019102081932231852569 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G030082P01AtanP2 * (q11EdgeS000G030082P01AtanDown ^ 2)) = N3.frac (145365720222125289233029409054015625707019102081932231852569) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (145365720222125289233029409054015625707019102081932231852569 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (145365720222125289233029409054015625707019102081932231852569 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G030082P01AtanP2 * (q11EdgeS000G030082P01AtanDown ^ 2)) = q11EdgeS000G030082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082P01AtanDown ^ 2) 2 q11EdgeS000G030082P01AtanP2 q11EdgeS000G030082P01AtanP3 q11EdgeS000G030082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e791a3e282142653 : q11EdgeS000G030082P01AtanP4 = N3.frac (7643331089019414623498429660229127069874923548569136789425198840181439731937441) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G030082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082P01AtanP4_exact : (q11EdgeS000G030082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G030082P01AtanP4 := by
  have hBridge1 : q11EdgeS000G030082P01AtanP4 = N3.frac (7643331089019414623498429660229127069874923548569136789425198840181439731937441) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_e791a3e282142653
  have hBridge2 : q11EdgeS000G030082P01AtanP3 = N3.frac (145365720222125289233029409054015625707019102081932231852569) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_65773efed3cda9c7
  have hBridge3 : q11EdgeS000G030082P01AtanDown = N3.frac (7251207517) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7251207517 : Int) * (7251207517 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (52580010454597305289 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G030082P01AtanDown * q11EdgeS000G030082P01AtanDown) = N3.frac (52580010454597305289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082P01AtanDown ^ 2) = (q11EdgeS000G030082P01AtanDown * q11EdgeS000G030082P01AtanDown) := pow_two q11EdgeS000G030082P01AtanDown
  have hBridge10 : (q11EdgeS000G030082P01AtanDown ^ 2) = N3.frac (52580010454597305289) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (145365720222125289233029409054015625707019102081932231852569 : Int) * (52580010454597305289 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (7643331089019414623498429660229127069874923548569136789425198840181439731937441 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G030082P01AtanP3 * (q11EdgeS000G030082P01AtanDown ^ 2)) = N3.frac (7643331089019414623498429660229127069874923548569136789425198840181439731937441) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7643331089019414623498429660229127069874923548569136789425198840181439731937441 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (7643331089019414623498429660229127069874923548569136789425198840181439731937441 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G030082P01AtanP3 * (q11EdgeS000G030082P01AtanDown ^ 2)) = q11EdgeS000G030082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082P01AtanDown ^ 2) 3 q11EdgeS000G030082P01AtanP3 q11EdgeS000G030082P01AtanP4 q11EdgeS000G030082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_218fa9b7509d8000 : q11EdgeS000G030082P01AtanP5 = N3.frac (401886428568589427597557331765730725088567199206905353533763945454256926899158645125529189726425449) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G030082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082P01AtanP5_exact : (q11EdgeS000G030082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G030082P01AtanP5 := by
  have hBridge1 : q11EdgeS000G030082P01AtanP5 = N3.frac (401886428568589427597557331765730725088567199206905353533763945454256926899158645125529189726425449) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_218fa9b7509d8000
  have hBridge2 : q11EdgeS000G030082P01AtanP4 = N3.frac (7643331089019414623498429660229127069874923548569136789425198840181439731937441) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_e791a3e282142653
  have hBridge3 : q11EdgeS000G030082P01AtanDown = N3.frac (7251207517) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7251207517 : Int) * (7251207517 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (52580010454597305289 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G030082P01AtanDown * q11EdgeS000G030082P01AtanDown) = N3.frac (52580010454597305289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082P01AtanDown ^ 2) = (q11EdgeS000G030082P01AtanDown * q11EdgeS000G030082P01AtanDown) := pow_two q11EdgeS000G030082P01AtanDown
  have hBridge10 : (q11EdgeS000G030082P01AtanDown ^ 2) = N3.frac (52580010454597305289) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7643331089019414623498429660229127069874923548569136789425198840181439731937441 : Int) * (52580010454597305289 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (401886428568589427597557331765730725088567199206905353533763945454256926899158645125529189726425449 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G030082P01AtanP4 * (q11EdgeS000G030082P01AtanDown ^ 2)) = N3.frac (401886428568589427597557331765730725088567199206905353533763945454256926899158645125529189726425449) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (401886428568589427597557331765730725088567199206905353533763945454256926899158645125529189726425449 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (401886428568589427597557331765730725088567199206905353533763945454256926899158645125529189726425449 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G030082P01AtanP4 * (q11EdgeS000G030082P01AtanDown ^ 2)) = q11EdgeS000G030082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082P01AtanDown ^ 2) 4 q11EdgeS000G030082P01AtanP4 q11EdgeS000G030082P01AtanP5 q11EdgeS000G030082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_415bdf244617dbc8 : q11EdgeS000G030082P01AtanP6 = N3.frac (21131192615697205248474779773479971361850262081225790179312075266941247039857010534506554766481152162419122229751899761) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS000G030082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082P01AtanP6_exact : (q11EdgeS000G030082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G030082P01AtanP6 := by
  have hBridge1 : q11EdgeS000G030082P01AtanP6 = N3.frac (21131192615697205248474779773479971361850262081225790179312075266941247039857010534506554766481152162419122229751899761) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_415bdf244617dbc8
  have hBridge2 : q11EdgeS000G030082P01AtanP5 = N3.frac (401886428568589427597557331765730725088567199206905353533763945454256926899158645125529189726425449) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_218fa9b7509d8000
  have hBridge3 : q11EdgeS000G030082P01AtanDown = N3.frac (7251207517) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7251207517 : Int) * (7251207517 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (52580010454597305289 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G030082P01AtanDown * q11EdgeS000G030082P01AtanDown) = N3.frac (52580010454597305289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082P01AtanDown ^ 2) = (q11EdgeS000G030082P01AtanDown * q11EdgeS000G030082P01AtanDown) := pow_two q11EdgeS000G030082P01AtanDown
  have hBridge10 : (q11EdgeS000G030082P01AtanDown ^ 2) = N3.frac (52580010454597305289) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (401886428568589427597557331765730725088567199206905353533763945454256926899158645125529189726425449 : Int) * (52580010454597305289 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (21131192615697205248474779773479971361850262081225790179312075266941247039857010534506554766481152162419122229751899761 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G030082P01AtanP5 * (q11EdgeS000G030082P01AtanDown ^ 2)) = N3.frac (21131192615697205248474779773479971361850262081225790179312075266941247039857010534506554766481152162419122229751899761) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21131192615697205248474779773479971361850262081225790179312075266941247039857010534506554766481152162419122229751899761 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (21131192615697205248474779773479971361850262081225790179312075266941247039857010534506554766481152162419122229751899761 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G030082P01AtanP5 * (q11EdgeS000G030082P01AtanDown ^ 2)) = q11EdgeS000G030082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082P01AtanDown ^ 2) 5 q11EdgeS000G030082P01AtanP5 q11EdgeS000G030082P01AtanP6 q11EdgeS000G030082P01AtanP5_exact hBridge19
def q11EdgeS000G030082P01AtanSeries : QI := ⟨((60762304668740149949436546644018404743663637592221798511059728773959482644754303761680071370977507517805280998526888623588432033274641359931753238520843 : Rat) / (45045 * 2 ^ 494)), ((60762304670835538771995726609420400338520679083056380369282778161286190394423058164183507050456179687100203182823468231555458276352916714057370222828533 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS000G030082P01AtanShifted : QI := ⟨((60762304668740149949436546644018404743663637592221798511059728773959482644754303761680071370977507517805280998526888623588432033274641359931753238520843 : Rat) / (45045 * 2 ^ 494)), ((60762304670835538771995726609420400338520679083056380369282778161286190394423058164183507050456179687100203182823468231555458276352916714057370222828533 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS000G030082P01AtanPositive : QI := ⟨((67867321457168905382848370008364641352781356775165694128049530227304653929651957989805434651902222041753636376940557055855614788803677047601749308563805618713751196063 : Rat) / (859165191650390625 * 2 ^ 494)), ((67867321457208871753127275911897485023252241606380065230497119972113613462386761720096464944944249349937085742538247059579772042602411992558376928903568544115211103841 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS000G030082P01AtanValue : QI := ⟨((1698110721365 : Rat) / 1099511627776), ((1698110721367 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_cce249f80ae5febd : q11EdgeS000G030082P01AtanSeries.lo = N3.frac (60762304668740149949436546644018404743663637592221798511059728773959482644754303761680071370977507517805280998526888623588432033274641359931753238520843) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G030082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3e64c3e979bccc7f : q11EdgeS000G030082P01AtanSeries.hi = N3.frac (60762304670835538771995726609420400338520679083056380369282778161286190394423058164183507050456179687100203182823468231555458276352916714057370222828533) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G030082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082P01AtanSeries_exact : atser q11EdgeS000G030082P01AtanRatio = q11EdgeS000G030082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G030082P01AtanRatio q11EdgeS000G030082P01AtanDown q11EdgeS000G030082P01AtanUp q11EdgeS000G030082P01AtanH0 q11EdgeS000G030082P01AtanP6 q11EdgeS000G030082P01AtanSeries
    q11EdgeS000G030082P01AtanDown_exact q11EdgeS000G030082P01AtanUp_exact q11EdgeS000G030082P01AtanH0_exact q11EdgeS000G030082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G030082P01AtanDown = N3.frac (7251207517) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G030082P01AtanUp = N3.frac (29004830069) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G030082P01AtanH0 = N3.frac (8531018448688608621876430334158259977285513806616730493489415145943255920436843622686965936358261514108708027409142733) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_7f0d68d3109d06ba
  have hBridge7 : q11EdgeS000G030082P01AtanP6 = N3.frac (21131192615697205248474779773479971361850262081225790179312075266941247039857010534506554766481152162419122229751899761) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_415bdf244617dbc8
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (7251207517 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7251207517 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G030082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (7251207517 : Int) * (8531018448688608621876430334158259977285513806616730493489415145943255920436843622686965936358261514108708027409142733 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (61860185102796517631221382284175196614932966969746520492353566666197389385726394400581239135643969496156865203507417820055523961 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G030082P01AtanDown * q11EdgeS000G030082P01AtanH0) = N3.frac (61860185102796517631221382284175196614932966969746520492353566666197389385726394400581239135643969496156865203507417820055523961) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (7251207517 : Int) * (21131192615697205248474779773479971361850262081225790179312075266941247039857010534506554766481152162419122229751899761 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (153226662738118466893632175878377525587993347431804514322492498064514152132765153392962117808480310198954344016918776591993703437 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G030082P01AtanDown * q11EdgeS000G030082P01AtanP6) = N3.frac (153226662738118466893632175878377525587993347431804514322492498064514152132765153392962117808480310198954344016918776591993703437) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (153226662738118466893632175878377525587993347431804514322492498064514152132765153392962117808480310198954344016918776591993703437 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (153226662738118466893632175878377525587993347431804514322492498064514152132765153392962117808480310198954344016918776591993703437 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G030082P01AtanDown * q11EdgeS000G030082P01AtanP6) / (13 : Rat)) = N3.frac (153226662738118466893632175878377525587993347431804514322492498064514152132765153392962117808480310198954344016918776591993703437) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((61860185102796517631221382284175196614932966969746520492353566666197389385726394400581239135643969496156865203507417820055523961 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (153226662738118466893632175878377525587993347431804514322492498064514152132765153392962117808480310198954344016918776591993703437 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (60762304668740149949436546644018404743663637592221798511059728773959482644754303761680071370977507517805280998526888623588432033274641359931753238520843 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G030082P01AtanDown * q11EdgeS000G030082P01AtanH0) - ((q11EdgeS000G030082P01AtanDown * q11EdgeS000G030082P01AtanP6) / (13 : Rat))) = N3.frac (60762304668740149949436546644018404743663637592221798511059728773959482644754303761680071370977507517805280998526888623588432033274641359931753238520843) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((61860185102796517631221382284175196614932966969746520492353566666197389385726394400581239135643969496156865203507417820055523961 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (153226662738118466893632175878377525587993347431804514322492498064514152132765153392962117808480310198954344016918776591993703437 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (60762304668740149950498407416793565719236508571058954763384522671661887929009176773267154445257570030818508474939657173267185637311888481714269603339253 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G030082P01AtanDown * q11EdgeS000G030082P01AtanH0) + ((q11EdgeS000G030082P01AtanDown * q11EdgeS000G030082P01AtanP6) / (13 : Rat))) = N3.frac (60762304668740149950498407416793565719236508571058954763384522671661887929009176773267154445257570030818508474939657173267185637311888481714269603339253) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((29004830069 : Int) * 274877906944 - (7251207517 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS000G030082P01AtanUp - q11EdgeS000G030082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((60762304668740149950498407416793565719236508571058954763384522671661887929009176773267154445257570030818508474939657173267185637311888481714269603339253 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (60762304670835538771995726609420400338520679083056380369282778161286190394423058164183507050456179687100203182823468231555458276352916714057370222828533 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G030082P01AtanDown * q11EdgeS000G030082P01AtanH0) + ((q11EdgeS000G030082P01AtanDown * q11EdgeS000G030082P01AtanP6) / (13 : Rat))) + (q11EdgeS000G030082P01AtanUp - q11EdgeS000G030082P01AtanDown)) = N3.frac (60762304670835538771995726609420400338520679083056380369282778161286190394423058164183507050456179687100203182823468231555458276352916714057370222828533) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G030082P01AtanSeries.lo = N3.frac (60762304668740149949436546644018404743663637592221798511059728773959482644754303761680071370977507517805280998526888623588432033274641359931753238520843) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_cce249f80ae5febd
  have hBridge52 : q11EdgeS000G030082P01AtanSeries.hi = N3.frac (60762304670835538771995726609420400338520679083056380369282778161286190394423058164183507050456179687100203182823468231555458276352916714057370222828533) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3e64c3e979bccc7f
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (60762304668740149949436546644018404743663637592221798511059728773959482644754303761680071370977507517805280998526888623588432033274641359931753238520843 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (60762304668740149949436546644018404743663637592221798511059728773959482644754303761680071370977507517805280998526888623588432033274641359931753238520843 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G030082P01AtanDown * q11EdgeS000G030082P01AtanH0) - ((q11EdgeS000G030082P01AtanDown * q11EdgeS000G030082P01AtanP6) / (13 : Rat))) = q11EdgeS000G030082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (60762304670835538771995726609420400338520679083056380369282778161286190394423058164183507050456179687100203182823468231555458276352916714057370222828533 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (60762304670835538771995726609420400338520679083056380369282778161286190394423058164183507050456179687100203182823468231555458276352916714057370222828533 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G030082P01AtanDown * q11EdgeS000G030082P01AtanH0) + ((q11EdgeS000G030082P01AtanDown * q11EdgeS000G030082P01AtanP6) / (13 : Rat))) + (q11EdgeS000G030082P01AtanUp - q11EdgeS000G030082P01AtanDown)) = q11EdgeS000G030082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_8bb1c44fac7153fe : q11EdgeS000G030082P01AtanShifted.lo = N3.frac (60762304668740149949436546644018404743663637592221798511059728773959482644754303761680071370977507517805280998526888623588432033274641359931753238520843) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G030082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ee0a4e7c3f899e0d : q11EdgeS000G030082P01AtanShifted.hi = N3.frac (60762304670835538771995726609420400338520679083056380369282778161286190394423058164183507050456179687100203182823468231555458276352916714057370222828533) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G030082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082P01AtanShifted_exact : atanS q11EdgeS000G030082P01AtanReduced = q11EdgeS000G030082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G030082P01AtanReduced q11EdgeS000G030082P01AtanRatio q11EdgeS000G030082P01AtanIndex q11EdgeS000G030082P01AtanSeries q11EdgeS000G030082P01AtanShifted
    q11EdgeS000G030082P01AtanIndex_exact q11EdgeS000G030082P01AtanRatio_exact q11EdgeS000G030082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G030082P01AtanSeries.lo = N3.frac (60762304668740149949436546644018404743663637592221798511059728773959482644754303761680071370977507517805280998526888623588432033274641359931753238520843) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_cce249f80ae5febd
  have hBridge5 : q11EdgeS000G030082P01AtanSeries.hi = N3.frac (60762304670835538771995726609420400338520679083056380369282778161286190394423058164183507050456179687100203182823468231555458276352916714057370222828533) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3e64c3e979bccc7f
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (60762304668740149949436546644018404743663637592221798511059728773959482644754303761680071370977507517805280998526888623588432033274641359931753238520843 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (60762304668740149949436546644018404743663637592221798511059728773959482644754303761680071370977507517805280998526888623588432033274641359931753238520843 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G030082P01AtanSeries.lo) = N3.frac (60762304668740149949436546644018404743663637592221798511059728773959482644754303761680071370977507517805280998526888623588432033274641359931753238520843) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (60762304670835538771995726609420400338520679083056380369282778161286190394423058164183507050456179687100203182823468231555458276352916714057370222828533 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (60762304670835538771995726609420400338520679083056380369282778161286190394423058164183507050456179687100203182823468231555458276352916714057370222828533 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G030082P01AtanSeries.hi) = N3.frac (60762304670835538771995726609420400338520679083056380369282778161286190394423058164183507050456179687100203182823468231555458276352916714057370222828533) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G030082P01AtanShifted.lo = N3.frac (60762304668740149949436546644018404743663637592221798511059728773959482644754303761680071370977507517805280998526888623588432033274641359931753238520843) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8bb1c44fac7153fe
  have hBridge17 : q11EdgeS000G030082P01AtanShifted.hi = N3.frac (60762304670835538771995726609420400338520679083056380369282778161286190394423058164183507050456179687100203182823468231555458276352916714057370222828533) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ee0a4e7c3f899e0d
  have hInt18 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (60762304668740149949436546644018404743663637592221798511059728773959482644754303761680071370977507517805280998526888623588432033274641359931753238520843 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (60762304668740149949436546644018404743663637592221798511059728773959482644754303761680071370977507517805280998526888623588432033274641359931753238520843 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G030082P01AtanSeries.lo) = q11EdgeS000G030082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (60762304670835538771995726609420400338520679083056380369282778161286190394423058164183507050456179687100203182823468231555458276352916714057370222828533 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (60762304670835538771995726609420400338520679083056380369282778161286190394423058164183507050456179687100203182823468231555458276352916714057370222828533 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G030082P01AtanSeries.hi) = q11EdgeS000G030082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G030082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_49d8e68b8639cc36 : q11EdgeS000G030082P01AtanPositive.lo = N3.frac (67867321457168905382848370008364641352781356775165694128049530227304653929651957989805434651902222041753636376940557055855614788803677047601749308563805618713751196063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G030082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b663917ee7f7166d : q11EdgeS000G030082P01AtanPositive.hi = N3.frac (67867321457208871753127275911897485023252241606380065230497119972113613462386761720096464944944249349937085742538247059579772042602411992558376928903568544115211103841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G030082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082P01AtanPositive_exact : atanP q11EdgeS000G030082P01AtanMagnitude = q11EdgeS000G030082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G030082P01AtanMagnitude q11EdgeS000G030082P01AtanReduced q11EdgeS000G030082P01AtanShifted q11EdgeS000G030082P01AtanPositive
    q11EdgeS000G030082P01AtanReduced_exact q11EdgeS000G030082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G030082P01AtanMagnitude = N3.frac (8124449934190142087) (214320871000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (214320871000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 214320870999999999 rfl
  have hInt7 : (1 : Int) * 214320871000000000 < (8124449934190142087 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7910129063190142086 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G030082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G030082P01AtanShifted.lo = N3.frac (60762304668740149949436546644018404743663637592221798511059728773959482644754303761680071370977507517805280998526888623588432033274641359931753238520843) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8bb1c44fac7153fe
  have hBridge24 : q11EdgeS000G030082P01AtanShifted.hi = N3.frac (60762304670835538771995726609420400338520679083056380369282778161286190394423058164183507050456179687100203182823468231555458276352916714057370222828533) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ee0a4e7c3f899e0d
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (60762304670835538771995726609420400338520679083056380369282778161286190394423058164183507050456179687100203182823468231555458276352916714057370222828533 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (67867321457168905382848370008364641352781356775165694128049530227304653929651957989805434651902222041753636376940557055855614788803677047601749308563805618713751196063 : Int) * 100000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G030082P01AtanShifted.hi) = N3.frac (67867321457168905382848370008364641352781356775165694128049530227304653929651957989805434651902222041753636376940557055855614788803677047601749308563805618713751196063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (60762304668740149949436546644018404743663637592221798511059728773959482644754303761680071370977507517805280998526888623588432033274641359931753238520843 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (67867321457208871753127275911897485023252241606380065230497119972113613462386761720096464944944249349937085742538247059579772042602411992558376928903568544115211103841 : Int) * 200000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G030082P01AtanShifted.lo) = N3.frac (67867321457208871753127275911897485023252241606380065230497119972113613462386761720096464944944249349937085742538247059579772042602411992558376928903568544115211103841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G030082P01AtanPositive.lo = N3.frac (67867321457168905382848370008364641352781356775165694128049530227304653929651957989805434651902222041753636376940557055855614788803677047601749308563805618713751196063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_49d8e68b8639cc36
  have hBridge46 : q11EdgeS000G030082P01AtanPositive.hi = N3.frac (67867321457208871753127275911897485023252241606380065230497119972113613462386761720096464944944249349937085742538247059579772042602411992558376928903568544115211103841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b663917ee7f7166d
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (67867321457168905382848370008364641352781356775165694128049530227304653929651957989805434651902222041753636376940557055855614788803677047601749308563805618713751196063 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (67867321457168905382848370008364641352781356775165694128049530227304653929651957989805434651902222041753636376940557055855614788803677047601749308563805618713751196063 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G030082P01AtanShifted.hi) = q11EdgeS000G030082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (67867321457208871753127275911897485023252241606380065230497119972113613462386761720096464944944249349937085742538247059579772042602411992558376928903568544115211103841 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (67867321457208871753127275911897485023252241606380065230497119972113613462386761720096464944944249349937085742538247059579772042602411992558376928903568544115211103841 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G030082P01AtanShifted.lo) = q11EdgeS000G030082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G030082P01AtanValue_exact : atanI q11EdgeS000G030082P01AtanArgument = q11EdgeS000G030082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G030082P01AtanArgument q11EdgeS000G030082P01AtanMagnitude q11EdgeS000G030082P01AtanPositive q11EdgeS000G030082P01AtanValue
    q11EdgeS000G030082P01AtanMagnitude_exact q11EdgeS000G030082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G030082P01AtanArgument = N3.frac (8124449934190142087) (214320871000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (214320871000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 214320870999999999 rfl
  have hInt7 : (0 : Int) * 214320871000000000 ≤ (8124449934190142087 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8124449934190142087 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G030082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G030082P01AtanPositive.lo = N3.frac (67867321457168905382848370008364641352781356775165694128049530227304653929651957989805434651902222041753636376940557055855614788803677047601749308563805618713751196063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_49d8e68b8639cc36
  have hBridge10 : q11EdgeS000G030082P01AtanPositive.hi = N3.frac (67867321457208871753127275911897485023252241606380065230497119972113613462386761720096464944944249349937085742538247059579772042602411992558376928903568544115211103841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b663917ee7f7166d
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1698110721365 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (67867321457168905382848370008364641352781356775165694128049530227304653929651957989805434651902222041753636376940557055855614788803677047601749308563805618713751196063 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 13572619497732243673059017424233623747261964373200532980810864308665592418729035124449789784342178490291104111188103581019533246892982179994838445211384978296052645888 rfl
  have hInt13 : (67867321457168905382848370008364641352781356775165694128049530227304653929651957989805434651902222041753636376940557055855614788803677047601749308563805618713751196063 : Int) * 1099511627776 < ((1698110721365 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 30370869080075215721498497330776743828502286669406849984954987330810929448501071862524956594562507709988397173925571834082171148254999323636986860388615021703947354111 rfl
  have hBridge14 : (rdn q11EdgeS000G030082P01AtanPositive.lo) = N3.frac (1698110721365) 1099511627776 := root129_rdn_cert (1698110721365 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1698110721367 : Int)-1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) < (67867321457208871753127275911897485023252241606380065230497119972113613462386761720096464944944249349937085742538247059579772042602411992558376928903568544115211103841 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 13572619761582961388234475866804381355037898986878208057788554655345476971666523852240775805265509880802273966266072383962847670580397235617073425706226466087675887615 rfl
  have hInt17 : (67867321457208871753127275911897485023252241606380065230497119972113613462386761720096464944944249349937085742538247059579772042602411992558376928903568544115211103841 : Int) * 1099511627776 ≤ (1698110721367 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 30370868816224498006323038888205986220726352055729174907977296984131044895563583134733970573639176319477227318847603031138856724567584268014751879893773533912324112384 rfl
  have hBridge18 : (rup q11EdgeS000G030082P01AtanPositive.hi) = N3.frac (1698110721367) 1099511627776 := root129_rup_cert (1698110721367 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G030082P01AtanValue.lo = N3.frac (1698110721365) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G030082P01AtanValue.hi = N3.frac (1698110721367) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1698110721365 : Int) * 1099511627776 = (1698110721365 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G030082P01AtanPositive.lo) = q11EdgeS000G030082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1698110721367 : Int) * 1099511627776 = (1698110721367 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G030082P01AtanPositive.hi) = q11EdgeS000G030082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G030082P01 : EV := ⟨⟨((-559953998887 : Rat) / 1099511627776), ((-139988499721 : Rat) / 274877906944)⟩, ⟨((1557753322329 : Rat) / 2199023255552), ((1557753322331 : Rat) / 2199023255552)⟩, ⟨((1698110721365 : Rat) / 1099511627776), ((1698110721367 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G030082P01AtU_exact : edge q11EdgeS000G030082P01U q11EdgeS000G030082Y = q11EdgeS000G030082P01 := by
  refine q11Edge082_exact q11EdgeS000G030082P01U q11EdgeS000G030082Y q11EdgeS000G030082P01LogArgument q11EdgeS000G030082P01AtanArgument q11EdgeS000G030082P01LogValue q11EdgeS000G030082P01AtanValue q11EdgeS000G030082P01
    q11EdgeS000G030082P01LogArgument_exact q11EdgeS000G030082P01AtanArgument_exact q11EdgeS000G030082P01LogValue_exact q11EdgeS000G030082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G030082P01U = N3.frac (8124449934190142087) (4002189767345502500) := rfl
  have hBridge5 : q11EdgeS000G030082Y = N3.frac (85728348400000) (1600875906938201) := rfl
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
  have hInt17 : 0 < (4002189767345502500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4002189767345502499 rfl
  have hInt18 : (0 : Int) * 4002189767345502500 ≤ (8124449934190142087 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8124449934190142087 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G030082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1600875906938201 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1600875906938200 rfl
  have hInt22 : (0 : Int) * 1600875906938201 ≤ (85728348400000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 85728348400000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G030082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G030082P01LogValue.lo = N3.frac (1557753322329) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G030082P01LogValue.hi = N3.frac (1557753322331) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1557753322329 : Int) * (2199023255552 : Int) = (1557753322329 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082P01LogValue.lo) = N3.frac (1557753322329) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1557753322331 : Int) * (2199023255552 : Int) = (1557753322331 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082P01LogValue.hi) = N3.frac (1557753322331) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G030082P01AtanValue.lo = N3.frac (1698110721365) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G030082P01AtanValue.hi = N3.frac (1698110721367) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1557753322329 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-641269933223 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082P01LogValue.lo) - (1 : Rat)) = N3.frac (-641269933223) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (4002189767345502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (8800908371525008368735354880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8124449934190142087 : Int) * (-641269933223 : Int) * (8800908371525008368735354880000 : Int) = (-5209965466771719160715371856401 : Int) * 4002189767345502500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G030082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082P01LogValue.lo) - (1 : Rat))) = N3.frac (-5209965466771719160715371856401) (8800908371525008368735354880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1600875906938201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (13751419330507825576148992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (85728348400000 : Int) * (1698110721365 : Int) * (13751419330507825576148992 : Int) = (1137314277679328465359375 : Int) * 1600875906938201 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G030082Y * q11EdgeS000G030082P01AtanValue.lo) = N3.frac (1137314277679328465359375) (13751419330507825576148992) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (8800908371525008368735354880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (13751419330507825576148992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (8800908371525008368735354880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-5209965466771719160715371856401 : Int) * 13751419330507825576148992 + (1137314277679328465359375 : Int) * 8800908371525008368735354880000) * (8800908371525008368735354880000 : Int) = (-4482084329056948942885371856401 : Int) * 8800908371525008368735354880000 * 13751419330507825576148992 := rfl
  have hBridge57 : ((q11EdgeS000G030082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G030082Y * q11EdgeS000G030082P01AtanValue.lo)) = N3.frac (-4482084329056948942885371856401) (8800908371525008368735354880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1557753322331 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-641269933221 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082P01LogValue.hi) - (1 : Rat)) = N3.frac (-641269933221) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (4002189767345502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (8800908371525008368735354880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (8124449934190142087 : Int) * (-641269933221 : Int) * (8800908371525008368735354880000 : Int) = (-5209965466755470260846991572227 : Int) * 4002189767345502500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G030082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082P01LogValue.hi) - (1 : Rat))) = N3.frac (-5209965466755470260846991572227) (8800908371525008368735354880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1600875906938201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (13751419330507825576148992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (85728348400000 : Int) * (1698110721367 : Int) * (13751419330507825576148992 : Int) = (1137314277680667970803125 : Int) * 1600875906938201 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G030082Y * q11EdgeS000G030082P01AtanValue.hi) = N3.frac (1137314277680667970803125) (13751419330507825576148992) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (8800908371525008368735354880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (13751419330507825576148992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (8800908371525008368735354880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-5209965466755470260846991572227 : Int) * 13751419330507825576148992 + (1137314277680667970803125 : Int) * 8800908371525008368735354880000) * (8800908371525008368735354880000 : Int) = (-4482084329039842759532991572227 : Int) * 8800908371525008368735354880000 * 13751419330507825576148992 := rfl
  have hBridge77 : ((q11EdgeS000G030082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G030082Y * q11EdgeS000G030082P01AtanValue.hi)) = N3.frac (-4482084329039842759532991572227) (8800908371525008368735354880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (8800908371525008368735354880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-559953998887 : Int) * 8800908371525008368735354880000 ≤ (-4482084329056948942885371856401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2796771403484928062547583565824 rfl
  have hInt80 : (-4482084329056948942885371856401 : Int) * 1099511627776 < ((-559953998887 : Int)+1) * 8800908371525008368735354880000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6004136968040080306187771314175 rfl
  have hBridge81 : (rdn ((q11EdgeS000G030082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G030082Y * q11EdgeS000G030082P01AtanValue.lo))) = N3.frac (-559953998887) 1099511627776 := root129_rdn_cert (-559953998887 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (8800908371525008368735354880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-559953998884 : Int)-1) * 8800908371525008368735354880000 < (-4482084329039842759532991572227 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4003402163245270181401065422847 rfl
  have hInt84 : (-4482084329039842759532991572227 : Int) * 1099511627776 ≤ (-559953998884 : Int) * 8800908371525008368735354880000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4797506208279738187334289457152 rfl
  have hBridge85 : (rup ((q11EdgeS000G030082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G030082Y * q11EdgeS000G030082P01AtanValue.hi))) = N3.frac (-559953998884) 1099511627776 := root129_rup_cert (-559953998884 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G030082P01.g.lo = N3.frac (-559953998887) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-559953998887 : Int) * 1099511627776 = (-559953998887 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G030082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G030082Y * q11EdgeS000G030082P01AtanValue.lo))) = q11EdgeS000G030082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G030082P01.g.hi = N3.frac (-139988499721) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-559953998884 : Int) * 274877906944 = (-139988499721 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G030082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G030082Y * q11EdgeS000G030082P01AtanValue.hi))) = q11EdgeS000G030082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G030082P01.l.lo = N3.frac (1557753322329) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1557753322329 : Int) * 2199023255552 = (1557753322329 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082P01LogValue.lo) = q11EdgeS000G030082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G030082P01.l.hi = N3.frac (1557753322331) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1557753322331 : Int) * 2199023255552 = (1557753322331 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082P01LogValue.hi) = q11EdgeS000G030082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G030082P01.a.lo = N3.frac (1698110721365) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1698110721365 : Int) * 1099511627776 = (1698110721365 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G030082P01AtanValue.lo = q11EdgeS000G030082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G030082P01.a.hi = N3.frac (1698110721367) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1698110721367 : Int) * 1099511627776 = (1698110721367 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G030082P01AtanValue.hi = q11EdgeS000G030082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G030082P01_exact : edge (q11EdgeS000G030082X - pinnedEdge 1) q11EdgeS000G030082Y = q11EdgeS000G030082P01 := by
  rw [q11EdgeS000G030082P01U_exact]
  exact q11EdgeS000G030082P01AtU_exact

end Li2Lean.P0.Q11Data
end
