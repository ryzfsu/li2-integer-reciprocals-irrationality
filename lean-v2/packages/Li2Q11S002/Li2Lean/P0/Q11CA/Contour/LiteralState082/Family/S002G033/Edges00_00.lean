/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G033.Coordinates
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
def q11EdgeS002G033082P00U : Rat := ((41071925684681901 : Rat) / 19218764272370000)
def q11EdgeS002G033082P00LogArgument : Rat := ((1701434254439930511086656533536301 : Rat) / 369360900156925575545416900000000)
def q11EdgeS002G033082P00AtanArgument : Rat := ((13690641894893967 : Rat) / 1270659277343750)
theorem q11EdgeS002G033082P00U_exact : q11EdgeS002G033082X - pinnedEdge 0 = q11EdgeS002G033082P00U := by
  have hBridge1 : q11EdgeS002G033082X = N3.frac (45876616752774401) (19218764272370000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((45876616752774401 : Int) * 32 - (8 : Int) * 19218764272370000) * (19218764272370000 : Int) = (41071925684681901 : Int) * 19218764272370000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G033082X - pinnedEdge 0) = N3.frac (41071925684681901) (19218764272370000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G033082P00U = N3.frac (41071925684681901) (19218764272370000) := rfl
  have hInt9 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (41071925684681901 : Int) * 19218764272370000 = (41071925684681901 : Int) * 19218764272370000 := rfl
  have hBridge12 : (q11EdgeS002G033082X - pinnedEdge 0) = q11EdgeS002G033082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G033082P00LogArgument_exact : q11EdgeS002G033082P00U ^ 2 + q11EdgeS002G033082Y ^ 2 = q11EdgeS002G033082P00LogArgument := by
  have hBridge1 : q11EdgeS002G033082P00U = N3.frac (41071925684681901) (19218764272370000) := rfl
  have hInt2 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (369360900156925575545416900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (41071925684681901 : Int) * (41071925684681901 : Int) * (369360900156925575545416900000000 : Int) = (1686903079448032842248155556973801 : Int) * 19218764272370000 * 19218764272370000 := rfl
  have hBridge6 : (q11EdgeS002G033082P00U * q11EdgeS002G033082P00U) = N3.frac (1686903079448032842248155556973801) (369360900156925575545416900000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P00U ^ 2) = (q11EdgeS002G033082P00U * q11EdgeS002G033082P00U) := pow_two q11EdgeS002G033082P00U
  have hBridge8 : (q11EdgeS002G033082P00U ^ 2) = N3.frac (1686903079448032842248155556973801) (369360900156925575545416900000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082Y = N3.frac (3049582265625) (15375011417896) := rfl
  have hInt10 : (15375011417896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15375011417896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (236390976100432368349066816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3049582265625 : Int) * (3049582265625 : Int) * (236390976100432368349066816 : Int) = (9299951994814508056640625 : Int) * 15375011417896 * 15375011417896 := rfl
  have hBridge14 : (q11EdgeS002G033082Y * q11EdgeS002G033082Y) = N3.frac (9299951994814508056640625) (236390976100432368349066816) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G033082Y ^ 2) = (q11EdgeS002G033082Y * q11EdgeS002G033082Y) := pow_two q11EdgeS002G033082Y
  have hBridge16 : (q11EdgeS002G033082Y ^ 2) = N3.frac (9299951994814508056640625) (236390976100432368349066816) := hBridge15.trans hBridge14
  have hInt17 : (369360900156925575545416900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (236390976100432368349066816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (369360900156925575545416900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1686903079448032842248155556973801 : Int) * 236390976100432368349066816 + (9299951994814508056640625 : Int) * 369360900156925575545416900000000) * (369360900156925575545416900000000 : Int) = (1701434254439930511086656533536301 : Int) * 369360900156925575545416900000000 * 236390976100432368349066816 := rfl
  have hBridge21 : ((q11EdgeS002G033082P00U ^ 2) + (q11EdgeS002G033082Y ^ 2)) = N3.frac (1701434254439930511086656533536301) (369360900156925575545416900000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G033082P00LogArgument = N3.frac (1701434254439930511086656533536301) (369360900156925575545416900000000) := rfl
  have hInt23 : (369360900156925575545416900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (369360900156925575545416900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1701434254439930511086656533536301 : Int) * 369360900156925575545416900000000 = (1701434254439930511086656533536301 : Int) * 369360900156925575545416900000000 := rfl
  have hBridge26 : ((q11EdgeS002G033082P00U ^ 2) + (q11EdgeS002G033082Y ^ 2)) = q11EdgeS002G033082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G033082P00AtanArgument_exact : q11EdgeS002G033082P00U / q11EdgeS002G033082Y = q11EdgeS002G033082P00AtanArgument := by
  have hBridge1 : q11EdgeS002G033082P00U = N3.frac (41071925684681901) (19218764272370000) := rfl
  have hBridge2 : q11EdgeS002G033082Y = N3.frac (3049582265625) (15375011417896) := rfl
  have hInt3 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15375011417896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1270659277343750 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3049582265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (41071925684681901 : Int) * 15375011417896 * (1270659277343750 : Int) = (13690641894893967 : Int) * 19218764272370000 * (3049582265625 : Int) := rfl
  have hBridge8 : (q11EdgeS002G033082P00U / q11EdgeS002G033082Y) = N3.frac (13690641894893967) (1270659277343750) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G033082P00AtanArgument = N3.frac (13690641894893967) (1270659277343750) := rfl
  have hInt10 : (1270659277343750 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1270659277343750 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13690641894893967 : Int) * 1270659277343750 = (13690641894893967 : Int) * 1270659277343750 := rfl
  have hBridge13 : (q11EdgeS002G033082P00U / q11EdgeS002G033082Y) = q11EdgeS002G033082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G033082P00LogK : Int := 2
def q11EdgeS002G033082P00LogDown : Rat := ((633102592159 : Rat) / 549755813888)
def q11EdgeS002G033082P00LogUp : Rat := ((1266205184319 : Rat) / 1099511627776)
def q11EdgeS002G033082P00LogY : Rat := ((83346778271 : Rat) / 1182858406047)
theorem q11EdgeS002G033082P00LogK_exact : logRed q11EdgeS002G033082P00LogArgument = q11EdgeS002G033082P00LogK := by
  have hBridge1 : q11EdgeS002G033082P00LogArgument = N3.frac (1701434254439930511086656533536301) (369360900156925575545416900000000) := rfl
  have hInt2 : (369360900156925575545416900000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-88171433680336738549043862846299 : Int) * 1701434254439930511086656533536301 + (406155327927421008851698136102113 : Int) * 369360900156925575545416900000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G033082P00LogArgument.num = (1701434254439930511086656533536301 : Int) ∧ q11EdgeS002G033082P00LogArgument.den = (369360900156925575545416900000000 : Nat) := N3.canonical hInt2 (-88171433680336738549043862846299) (406155327927421008851698136102113) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 110 ≤ 1701434254439930511086656533536301 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1701434254439930511086656533536301 : Nat) < 2 ^ (110 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1701434254439930511086656533536301 = 110 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 108 ≤ 369360900156925575545416900000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (369360900156925575545416900000000 : Nat) < 2 ^ (108 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 369360900156925575545416900000000 = 108 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (369360900156925575545416900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1477443600627702302181667600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1701434254439930511086656533536301 : Int) * 1 * (1477443600627702302181667600000000 : Int) = (1701434254439930511086656533536301 : Int) * 369360900156925575545416900000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G033082P00LogArgument / pow2z (2 : Int)) = N3.frac (1701434254439930511086656533536301) (1477443600627702302181667600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1477443600627702302181667600000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1477443600627702302181667599999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1701434254439930511086656533536301 : Int) * 3 ≤ (4 : Int) * 1477443600627702302181667600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 805471639191017675466700799391097 rfl
  have hBridge42 : (q11EdgeS002G033082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1477443600627702302181667600000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1477443600627702302181667599999999 rfl
  have hInt45 : (2 : Int) * 1477443600627702302181667600000000 ≤ (1701434254439930511086656533536301 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2149415562064386928896634400608903 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G033082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (110 : Int) - 108 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G033082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G033082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1701434254439930511086656533536301 : Int) - (Nat.log2 369360900156925575545416900000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G033082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS002G033082P00LogDown_exact : rdn (q11EdgeS002G033082P00LogArgument / pow2z q11EdgeS002G033082P00LogK) = q11EdgeS002G033082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G033082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G033082P00LogK]
  have hBridge8 : pow2z q11EdgeS002G033082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082P00LogArgument = N3.frac (1701434254439930511086656533536301) (369360900156925575545416900000000) := rfl
  have hInt10 : (369360900156925575545416900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1477443600627702302181667600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1701434254439930511086656533536301 : Int) * 1 * (1477443600627702302181667600000000 : Int) = (1701434254439930511086656533536301 : Int) * 369360900156925575545416900000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G033082P00LogArgument / pow2z q11EdgeS002G033082P00LogK) = N3.frac (1701434254439930511086656533536301) (1477443600627702302181667600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1477443600627702302181667600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1266205184318 : Int) * 1477443600627702302181667600000000 ≤ (1701434254439930511086656533536301 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 843577426445982803315149295896576 rfl
  have hInt18 : (1701434254439930511086656533536301 : Int) * 1099511627776 < ((1266205184318 : Int)+1) * 1477443600627702302181667600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 633866174181719498866518304103423 rfl
  have hBridge19 : (rdn (q11EdgeS002G033082P00LogArgument / pow2z q11EdgeS002G033082P00LogK)) = N3.frac (1266205184318) 1099511627776 := root129_rdn_cert (1266205184318 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G033082P00LogDown = N3.frac (633102592159) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1266205184318 : Int) * 549755813888 = (633102592159 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G033082P00LogArgument / pow2z q11EdgeS002G033082P00LogK)) = q11EdgeS002G033082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G033082P00LogUp_exact : rup (q11EdgeS002G033082P00LogArgument / pow2z q11EdgeS002G033082P00LogK) = q11EdgeS002G033082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G033082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G033082P00LogK]
  have hBridge8 : pow2z q11EdgeS002G033082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082P00LogArgument = N3.frac (1701434254439930511086656533536301) (369360900156925575545416900000000) := rfl
  have hInt10 : (369360900156925575545416900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1477443600627702302181667600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1701434254439930511086656533536301 : Int) * 1 * (1477443600627702302181667600000000 : Int) = (1701434254439930511086656533536301 : Int) * 369360900156925575545416900000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G033082P00LogArgument / pow2z q11EdgeS002G033082P00LogK) = N3.frac (1701434254439930511086656533536301) (1477443600627702302181667600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1477443600627702302181667600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1266205184319 : Int)-1) * 1477443600627702302181667600000000 < (1701434254439930511086656533536301 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 843577426445982803315149295896575 rfl
  have hInt18 : (1701434254439930511086656533536301 : Int) * 1099511627776 ≤ (1266205184319 : Int) * 1477443600627702302181667600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 633866174181719498866518304103424 rfl
  have hBridge19 : (rup (q11EdgeS002G033082P00LogArgument / pow2z q11EdgeS002G033082P00LogK)) = N3.frac (1266205184319) 1099511627776 := root129_rup_cert (1266205184319 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G033082P00LogUp = N3.frac (1266205184319) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1266205184319 : Int) * 1099511627776 = (1266205184319 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G033082P00LogArgument / pow2z q11EdgeS002G033082P00LogK)) = q11EdgeS002G033082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G033082P00LogY_exact : logCoordinate q11EdgeS002G033082P00LogDown = q11EdgeS002G033082P00LogY := by
  have hBridge1 : q11EdgeS002G033082P00LogDown = N3.frac (633102592159) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((633102592159 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (83346778271 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G033082P00LogDown - (1 : Rat)) = N3.frac (83346778271) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((633102592159 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1182858406047 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G033082P00LogDown + (1 : Rat)) = N3.frac (1182858406047) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1182858406047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1182858406047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (83346778271 : Int) * 549755813888 * (1182858406047 : Int) = (83346778271 : Int) * 549755813888 * (1182858406047 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G033082P00LogDown - (1 : Rat)) / (q11EdgeS002G033082P00LogDown + (1 : Rat))) = N3.frac (83346778271) (1182858406047) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G033082P00LogDown = ((q11EdgeS002G033082P00LogDown - (1 : Rat)) / (q11EdgeS002G033082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G033082P00LogDown = N3.frac (83346778271) (1182858406047) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G033082P00LogY = N3.frac (83346778271) (1182858406047) := rfl
  have hInt23 : (1182858406047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1182858406047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (83346778271 : Int) * 1182858406047 = (83346778271 : Int) * 1182858406047 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G033082P00LogDown = q11EdgeS002G033082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G033082P00LogH0 : Rat := ((2067800479668622698537691822764252950442181101309318269115659155454503514721656865890526465132695682059705736483996278928908 : Rat) / 2064373783457735194481674219343449141478787237010302876647309748394513917031400430780077928313921008456703822686872692268865)
def q11EdgeS002G033082P00LogH1 : Rat := ((493285069039292362107122626478693327227086369170840771206256243520899044483854381790326303412086923 : Rat) / 1475444283144437265783596651894714867392907646016601720459192253962212682826118184324564738577017985)
def q11EdgeS002G033082P00LogH2 : Rat := ((211656048358582571784381835909464108173982516520815578547946250454420749408 : Rat) / 1054526002077652184792827316912427323196564183581778319626150859572022921665)
def q11EdgeS002G033082P00LogH3 : Rat := ((21617444712471616391150746447699956185957391615415 : Rat) / 150737659396795510588434676486656972346834994239437)
def q11EdgeS002G033082P00LogH4 : Rat := ((1717023807261104658619252 : Rat) / 15390694096316544787828299)
def q11EdgeS002G033082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G033082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G033082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G033082P00LogP1 : Rat := ((6946685448155237749441 : Rat) / 1399154008756049526166209)
def q11EdgeS002G033082P00LogP2 : Rat := ((48256438715611736334068228427987506695812481 : Rat) / 1957631940218123514135515279047493147361493431681)
def q11EdgeS002G033082P00LogP3 : Rat := ((335222300605535080152133735639907768206505802175799335729398573121 : Rat) / 2739028576825070609851499524447863177133932944368255375652339894992267329)
def q11EdgeS002G033082P00LogP4 : Rat := ((2328683877513591285054778684870019050477082248823383036943758983605469257879780715375361 : Rat) / 3832322813362174716321030264661597058163396483160004468725174685616136838509397881362505814485761)
def q11EdgeS002G033082P00LogP5 : Rat := ((16176634405277378646414402191028554050873484230411368090522850078782428770430470692381019730040192027182923201 : Rat) / 5362009827162948557095257712580387380464382433792994484798207138687049135146494625402799813802392229757672266719149850049)
def q11EdgeS002G033082P00LogP6 : Rat := ((112373990823267724965237974832454735278068976684282153280357894025758160304861117242371229349126628938913289825263627540950783680641 : Rat) / 7502277544664371731882750139066941072739853388533014480798830991598795188311136593563038925704168891745264877957196545280809115423640704200794241)
theorem q11EdgeS002G033082P00LogH6_exact : hsum (q11EdgeS002G033082P00LogY ^ 2) 6 0 = q11EdgeS002G033082P00LogH6 := by
  have hBridge1 : q11EdgeS002G033082P00LogY = N3.frac (83346778271) (1182858406047) := rfl
  have hInt2 : (1182858406047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1182858406047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1399154008756049526166209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (83346778271 : Int) * (83346778271 : Int) * (1399154008756049526166209 : Int) = (6946685448155237749441 : Int) * 1182858406047 * 1182858406047 := rfl
  have hBridge6 : (q11EdgeS002G033082P00LogY * q11EdgeS002G033082P00LogY) = N3.frac (6946685448155237749441) (1399154008756049526166209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P00LogY ^ 2) = (q11EdgeS002G033082P00LogY * q11EdgeS002G033082P00LogY) := pow_two q11EdgeS002G033082P00LogY
  have hBridge8 : (q11EdgeS002G033082P00LogY ^ 2) = N3.frac (6946685448155237749441) (1399154008756049526166209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G033082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G033082P00LogH5_exact : hsum (q11EdgeS002G033082P00LogY ^ 2) 5 1 = q11EdgeS002G033082P00LogH5 := by
  have hBridge1 : q11EdgeS002G033082P00LogY = N3.frac (83346778271) (1182858406047) := rfl
  have hInt2 : (1182858406047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1182858406047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1399154008756049526166209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (83346778271 : Int) * (83346778271 : Int) * (1399154008756049526166209 : Int) = (6946685448155237749441 : Int) * 1182858406047 * 1182858406047 := rfl
  have hBridge6 : (q11EdgeS002G033082P00LogY * q11EdgeS002G033082P00LogY) = N3.frac (6946685448155237749441) (1399154008756049526166209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P00LogY ^ 2) = (q11EdgeS002G033082P00LogY * q11EdgeS002G033082P00LogY) := pow_two q11EdgeS002G033082P00LogY
  have hBridge8 : (q11EdgeS002G033082P00LogY ^ 2) = N3.frac (6946685448155237749441) (1399154008756049526166209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G033082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1399154008756049526166209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6946685448155237749441 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1399154008756049526166209 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G033082P00LogY ^ 2) * q11EdgeS002G033082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G033082P00LogY ^ 2) * q11EdgeS002G033082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G033082P00LogY ^ 2) * q11EdgeS002G033082P00LogH6)) = q11EdgeS002G033082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G033082P00LogY ^ 2) 5 0 q11EdgeS002G033082P00LogH6 q11EdgeS002G033082P00LogH5 q11EdgeS002G033082P00LogH6_exact hBridge32
theorem q11EdgeS002G033082P00LogH4_exact : hsum (q11EdgeS002G033082P00LogY ^ 2) 4 2 = q11EdgeS002G033082P00LogH4 := by
  have hBridge1 : q11EdgeS002G033082P00LogY = N3.frac (83346778271) (1182858406047) := rfl
  have hInt2 : (1182858406047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1182858406047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1399154008756049526166209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (83346778271 : Int) * (83346778271 : Int) * (1399154008756049526166209 : Int) = (6946685448155237749441 : Int) * 1182858406047 * 1182858406047 := rfl
  have hBridge6 : (q11EdgeS002G033082P00LogY * q11EdgeS002G033082P00LogY) = N3.frac (6946685448155237749441) (1399154008756049526166209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P00LogY ^ 2) = (q11EdgeS002G033082P00LogY * q11EdgeS002G033082P00LogY) := pow_two q11EdgeS002G033082P00LogY
  have hBridge8 : (q11EdgeS002G033082P00LogY ^ 2) = N3.frac (6946685448155237749441) (1399154008756049526166209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082P00LogH4 = N3.frac (1717023807261104658619252) (15390694096316544787828299) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G033082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1399154008756049526166209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15390694096316544787828299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6946685448155237749441 : Int) * (1 : Int) * (15390694096316544787828299 : Int) = (6946685448155237749441 : Int) * 1399154008756049526166209 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G033082P00LogY ^ 2) * q11EdgeS002G033082P00LogH5) = N3.frac (6946685448155237749441) (15390694096316544787828299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15390694096316544787828299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (15390694096316544787828299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15390694096316544787828299 + (6946685448155237749441 : Int) * 9) * (15390694096316544787828299 : Int) = (1717023807261104658619252 : Int) * 9 * 15390694096316544787828299 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G033082P00LogY ^ 2) * q11EdgeS002G033082P00LogH5)) = N3.frac (1717023807261104658619252) (15390694096316544787828299) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15390694096316544787828299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15390694096316544787828299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1717023807261104658619252 : Int) * 15390694096316544787828299 = (1717023807261104658619252 : Int) * 15390694096316544787828299 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G033082P00LogY ^ 2) * q11EdgeS002G033082P00LogH5)) = q11EdgeS002G033082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G033082P00LogY ^ 2) 4 1 q11EdgeS002G033082P00LogH5 q11EdgeS002G033082P00LogH4 q11EdgeS002G033082P00LogH5_exact hBridge32
theorem q11EdgeS002G033082P00LogH3_exact : hsum (q11EdgeS002G033082P00LogY ^ 2) 3 3 = q11EdgeS002G033082P00LogH3 := by
  have hBridge1 : q11EdgeS002G033082P00LogY = N3.frac (83346778271) (1182858406047) := rfl
  have hInt2 : (1182858406047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1182858406047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1399154008756049526166209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (83346778271 : Int) * (83346778271 : Int) * (1399154008756049526166209 : Int) = (6946685448155237749441 : Int) * 1182858406047 * 1182858406047 := rfl
  have hBridge6 : (q11EdgeS002G033082P00LogY * q11EdgeS002G033082P00LogY) = N3.frac (6946685448155237749441) (1399154008756049526166209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P00LogY ^ 2) = (q11EdgeS002G033082P00LogY * q11EdgeS002G033082P00LogY) := pow_two q11EdgeS002G033082P00LogY
  have hBridge8 : (q11EdgeS002G033082P00LogY ^ 2) = N3.frac (6946685448155237749441) (1399154008756049526166209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082P00LogH3 = N3.frac (21617444712471616391150746447699956185957391615415) (150737659396795510588434676486656972346834994239437) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G033082P00LogH4 = N3.frac (1717023807261104658619252) (15390694096316544787828299) := rfl
  have hInt19 : (1399154008756049526166209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15390694096316544787828299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (21533951342399358655490668069522424620976427748491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6946685448155237749441 : Int) * (1717023807261104658619252 : Int) * (21533951342399358655490668069522424620976427748491 : Int) = (11927624296036819380011196882504509282994838132 : Int) * 1399154008756049526166209 * 15390694096316544787828299 := rfl
  have hBridge23 : ((q11EdgeS002G033082P00LogY ^ 2) * q11EdgeS002G033082P00LogH4) = N3.frac (11927624296036819380011196882504509282994838132) (21533951342399358655490668069522424620976427748491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (21533951342399358655490668069522424620976427748491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (150737659396795510588434676486656972346834994239437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 21533951342399358655490668069522424620976427748491 + (11927624296036819380011196882504509282994838132 : Int) * 7) * (150737659396795510588434676486656972346834994239437 : Int) = (21617444712471616391150746447699956185957391615415 : Int) * 7 * 21533951342399358655490668069522424620976427748491 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G033082P00LogY ^ 2) * q11EdgeS002G033082P00LogH4)) = N3.frac (21617444712471616391150746447699956185957391615415) (150737659396795510588434676486656972346834994239437) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (150737659396795510588434676486656972346834994239437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (150737659396795510588434676486656972346834994239437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (21617444712471616391150746447699956185957391615415 : Int) * 150737659396795510588434676486656972346834994239437 = (21617444712471616391150746447699956185957391615415 : Int) * 150737659396795510588434676486656972346834994239437 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G033082P00LogY ^ 2) * q11EdgeS002G033082P00LogH4)) = q11EdgeS002G033082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G033082P00LogY ^ 2) 3 2 q11EdgeS002G033082P00LogH4 q11EdgeS002G033082P00LogH3 q11EdgeS002G033082P00LogH4_exact hBridge32
theorem q11EdgeS002G033082P00LogH2_exact : hsum (q11EdgeS002G033082P00LogY ^ 2) 2 4 = q11EdgeS002G033082P00LogH2 := by
  have hBridge1 : q11EdgeS002G033082P00LogY = N3.frac (83346778271) (1182858406047) := rfl
  have hInt2 : (1182858406047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1182858406047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1399154008756049526166209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (83346778271 : Int) * (83346778271 : Int) * (1399154008756049526166209 : Int) = (6946685448155237749441 : Int) * 1182858406047 * 1182858406047 := rfl
  have hBridge6 : (q11EdgeS002G033082P00LogY * q11EdgeS002G033082P00LogY) = N3.frac (6946685448155237749441) (1399154008756049526166209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P00LogY ^ 2) = (q11EdgeS002G033082P00LogY * q11EdgeS002G033082P00LogY) := pow_two q11EdgeS002G033082P00LogY
  have hBridge8 : (q11EdgeS002G033082P00LogY ^ 2) = N3.frac (6946685448155237749441) (1399154008756049526166209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082P00LogH2 = N3.frac (211656048358582571784381835909464108173982516520815578547946250454420749408) (1054526002077652184792827316912427323196564183581778319626150859572022921665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G033082P00LogH3 = N3.frac (21617444712471616391150746447699956185957391615415) (150737659396795510588434676486656972346834994239437) := rfl
  have hInt19 : (1399154008756049526166209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (150737659396795510588434676486656972346834994239437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (210905200415530436958565463382485464639312836716355663925230171914404584333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6946685448155237749441 : Int) * (21617444712471616391150746447699956185957391615415 : Int) * (210905200415530436958565463382485464639312836716355663925230171914404584333 : Int) = (150169588610426965163274505395728706933935960891982924543215708003233015 : Int) * 1399154008756049526166209 * 150737659396795510588434676486656972346834994239437 := rfl
  have hBridge23 : ((q11EdgeS002G033082P00LogY ^ 2) * q11EdgeS002G033082P00LogH3) = N3.frac (150169588610426965163274505395728706933935960891982924543215708003233015) (210905200415530436958565463382485464639312836716355663925230171914404584333) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (210905200415530436958565463382485464639312836716355663925230171914404584333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1054526002077652184792827316912427323196564183581778319626150859572022921665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 210905200415530436958565463382485464639312836716355663925230171914404584333 + (150169588610426965163274505395728706933935960891982924543215708003233015 : Int) * 5) * (1054526002077652184792827316912427323196564183581778319626150859572022921665 : Int) = (211656048358582571784381835909464108173982516520815578547946250454420749408 : Int) * 5 * 210905200415530436958565463382485464639312836716355663925230171914404584333 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G033082P00LogY ^ 2) * q11EdgeS002G033082P00LogH3)) = N3.frac (211656048358582571784381835909464108173982516520815578547946250454420749408) (1054526002077652184792827316912427323196564183581778319626150859572022921665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1054526002077652184792827316912427323196564183581778319626150859572022921665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1054526002077652184792827316912427323196564183581778319626150859572022921665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (211656048358582571784381835909464108173982516520815578547946250454420749408 : Int) * 1054526002077652184792827316912427323196564183581778319626150859572022921665 = (211656048358582571784381835909464108173982516520815578547946250454420749408 : Int) * 1054526002077652184792827316912427323196564183581778319626150859572022921665 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G033082P00LogY ^ 2) * q11EdgeS002G033082P00LogH3)) = q11EdgeS002G033082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G033082P00LogY ^ 2) 2 3 q11EdgeS002G033082P00LogH3 q11EdgeS002G033082P00LogH2 q11EdgeS002G033082P00LogH3_exact hBridge32
theorem q11EdgeS002G033082P00LogH1_exact : hsum (q11EdgeS002G033082P00LogY ^ 2) 1 5 = q11EdgeS002G033082P00LogH1 := by
  have hBridge1 : q11EdgeS002G033082P00LogY = N3.frac (83346778271) (1182858406047) := rfl
  have hInt2 : (1182858406047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1182858406047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1399154008756049526166209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (83346778271 : Int) * (83346778271 : Int) * (1399154008756049526166209 : Int) = (6946685448155237749441 : Int) * 1182858406047 * 1182858406047 := rfl
  have hBridge6 : (q11EdgeS002G033082P00LogY * q11EdgeS002G033082P00LogY) = N3.frac (6946685448155237749441) (1399154008756049526166209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P00LogY ^ 2) = (q11EdgeS002G033082P00LogY * q11EdgeS002G033082P00LogY) := pow_two q11EdgeS002G033082P00LogY
  have hBridge8 : (q11EdgeS002G033082P00LogY ^ 2) = N3.frac (6946685448155237749441) (1399154008756049526166209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082P00LogH1 = N3.frac (493285069039292362107122626478693327227086369170840771206256243520899044483854381790326303412086923) (1475444283144437265783596651894714867392907646016601720459192253962212682826118184324564738577017985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G033082P00LogH2 = N3.frac (211656048358582571784381835909464108173982516520815578547946250454420749408) (1054526002077652184792827316912427323196564183581778319626150859572022921665) := rfl
  have hInt19 : (1399154008756049526166209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1054526002077652184792827316912427323196564183581778319626150859572022921665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1475444283144437265783596651894714867392907646016601720459192253962212682826118184324564738577017985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6946685448155237749441 : Int) * (211656048358582571784381835909464108173982516520815578547946250454420749408 : Int) * (1475444283144437265783596651894714867392907646016601720459192253962212682826118184324564738577017985 : Int) = (1470307991146606845923742513788371429450487165306864386525492200161483541814987015471390553080928 : Int) * 1399154008756049526166209 * 1054526002077652184792827316912427323196564183581778319626150859572022921665 := rfl
  have hBridge23 : ((q11EdgeS002G033082P00LogY ^ 2) * q11EdgeS002G033082P00LogH2) = N3.frac (1470307991146606845923742513788371429450487165306864386525492200161483541814987015471390553080928) (1475444283144437265783596651894714867392907646016601720459192253962212682826118184324564738577017985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1475444283144437265783596651894714867392907646016601720459192253962212682826118184324564738577017985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1475444283144437265783596651894714867392907646016601720459192253962212682826118184324564738577017985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1475444283144437265783596651894714867392907646016601720459192253962212682826118184324564738577017985 + (1470307991146606845923742513788371429450487165306864386525492200161483541814987015471390553080928 : Int) * 3) * (1475444283144437265783596651894714867392907646016601720459192253962212682826118184324564738577017985 : Int) = (493285069039292362107122626478693327227086369170840771206256243520899044483854381790326303412086923 : Int) * 3 * 1475444283144437265783596651894714867392907646016601720459192253962212682826118184324564738577017985 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G033082P00LogY ^ 2) * q11EdgeS002G033082P00LogH2)) = N3.frac (493285069039292362107122626478693327227086369170840771206256243520899044483854381790326303412086923) (1475444283144437265783596651894714867392907646016601720459192253962212682826118184324564738577017985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1475444283144437265783596651894714867392907646016601720459192253962212682826118184324564738577017985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1475444283144437265783596651894714867392907646016601720459192253962212682826118184324564738577017985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (493285069039292362107122626478693327227086369170840771206256243520899044483854381790326303412086923 : Int) * 1475444283144437265783596651894714867392907646016601720459192253962212682826118184324564738577017985 = (493285069039292362107122626478693327227086369170840771206256243520899044483854381790326303412086923 : Int) * 1475444283144437265783596651894714867392907646016601720459192253962212682826118184324564738577017985 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G033082P00LogY ^ 2) * q11EdgeS002G033082P00LogH2)) = q11EdgeS002G033082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G033082P00LogY ^ 2) 1 4 q11EdgeS002G033082P00LogH2 q11EdgeS002G033082P00LogH1 q11EdgeS002G033082P00LogH2_exact hBridge32
theorem q11EdgeS002G033082P00LogH0_exact : hsum (q11EdgeS002G033082P00LogY ^ 2) 0 6 = q11EdgeS002G033082P00LogH0 := by
  have hBridge1 : q11EdgeS002G033082P00LogY = N3.frac (83346778271) (1182858406047) := rfl
  have hInt2 : (1182858406047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1182858406047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1399154008756049526166209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (83346778271 : Int) * (83346778271 : Int) * (1399154008756049526166209 : Int) = (6946685448155237749441 : Int) * 1182858406047 * 1182858406047 := rfl
  have hBridge6 : (q11EdgeS002G033082P00LogY * q11EdgeS002G033082P00LogY) = N3.frac (6946685448155237749441) (1399154008756049526166209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P00LogY ^ 2) = (q11EdgeS002G033082P00LogY * q11EdgeS002G033082P00LogY) := pow_two q11EdgeS002G033082P00LogY
  have hBridge8 : (q11EdgeS002G033082P00LogY ^ 2) = N3.frac (6946685448155237749441) (1399154008756049526166209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082P00LogH0 = N3.frac (2067800479668622698537691822764252950442181101309318269115659155454503514721656865890526465132695682059705736483996278928908) (2064373783457735194481674219343449141478787237010302876647309748394513917031400430780077928313921008456703822686872692268865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G033082P00LogH1 = N3.frac (493285069039292362107122626478693327227086369170840771206256243520899044483854381790326303412086923) (1475444283144437265783596651894714867392907646016601720459192253962212682826118184324564738577017985) := rfl
  have hInt19 : (1399154008756049526166209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1475444283144437265783596651894714867392907646016601720459192253962212682826118184324564738577017985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2064373783457735194481674219343449141478787237010302876647309748394513917031400430780077928313921008456703822686872692268865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6946685448155237749441 : Int) * (493285069039292362107122626478693327227086369170840771206256243520899044483854381790326303412086923 : Int) * (2064373783457735194481674219343449141478787237010302876647309748394513917031400430780077928313921008456703822686872692268865 : Int) = (3426696210887504056017603420803808963393864299015392468349407059989597690256435110448536818774673603001913797123586660043 : Int) * 1399154008756049526166209 * 1475444283144437265783596651894714867392907646016601720459192253962212682826118184324564738577017985 := rfl
  have hBridge23 : ((q11EdgeS002G033082P00LogY ^ 2) * q11EdgeS002G033082P00LogH1) = N3.frac (3426696210887504056017603420803808963393864299015392468349407059989597690256435110448536818774673603001913797123586660043) (2064373783457735194481674219343449141478787237010302876647309748394513917031400430780077928313921008456703822686872692268865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2064373783457735194481674219343449141478787237010302876647309748394513917031400430780077928313921008456703822686872692268865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2064373783457735194481674219343449141478787237010302876647309748394513917031400430780077928313921008456703822686872692268865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2064373783457735194481674219343449141478787237010302876647309748394513917031400430780077928313921008456703822686872692268865 + (3426696210887504056017603420803808963393864299015392468349407059989597690256435110448536818774673603001913797123586660043 : Int) * 1) * (2064373783457735194481674219343449141478787237010302876647309748394513917031400430780077928313921008456703822686872692268865 : Int) = (2067800479668622698537691822764252950442181101309318269115659155454503514721656865890526465132695682059705736483996278928908 : Int) * 1 * 2064373783457735194481674219343449141478787237010302876647309748394513917031400430780077928313921008456703822686872692268865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G033082P00LogY ^ 2) * q11EdgeS002G033082P00LogH1)) = N3.frac (2067800479668622698537691822764252950442181101309318269115659155454503514721656865890526465132695682059705736483996278928908) (2064373783457735194481674219343449141478787237010302876647309748394513917031400430780077928313921008456703822686872692268865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2064373783457735194481674219343449141478787237010302876647309748394513917031400430780077928313921008456703822686872692268865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2064373783457735194481674219343449141478787237010302876647309748394513917031400430780077928313921008456703822686872692268865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2067800479668622698537691822764252950442181101309318269115659155454503514721656865890526465132695682059705736483996278928908 : Int) * 2064373783457735194481674219343449141478787237010302876647309748394513917031400430780077928313921008456703822686872692268865 = (2067800479668622698537691822764252950442181101309318269115659155454503514721656865890526465132695682059705736483996278928908 : Int) * 2064373783457735194481674219343449141478787237010302876647309748394513917031400430780077928313921008456703822686872692268865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G033082P00LogY ^ 2) * q11EdgeS002G033082P00LogH1)) = q11EdgeS002G033082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G033082P00LogY ^ 2) 0 5 q11EdgeS002G033082P00LogH1 q11EdgeS002G033082P00LogH0 q11EdgeS002G033082P00LogH1_exact hBridge32
theorem q11EdgeS002G033082P00LogP0_exact : (q11EdgeS002G033082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G033082P00LogP0 := by
  have hBridge1 : q11EdgeS002G033082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G033082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G033082P00LogP1_exact : (q11EdgeS002G033082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G033082P00LogP1 := by
  have hBridge1 : q11EdgeS002G033082P00LogP1 = N3.frac (6946685448155237749441) (1399154008756049526166209) := rfl
  have hBridge2 : q11EdgeS002G033082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G033082P00LogY = N3.frac (83346778271) (1182858406047) := rfl
  have hInt4 : (1182858406047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1182858406047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1399154008756049526166209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (83346778271 : Int) * (83346778271 : Int) * (1399154008756049526166209 : Int) = (6946685448155237749441 : Int) * 1182858406047 * 1182858406047 := rfl
  have hBridge8 : (q11EdgeS002G033082P00LogY * q11EdgeS002G033082P00LogY) = N3.frac (6946685448155237749441) (1399154008756049526166209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082P00LogY ^ 2) = (q11EdgeS002G033082P00LogY * q11EdgeS002G033082P00LogY) := pow_two q11EdgeS002G033082P00LogY
  have hBridge10 : (q11EdgeS002G033082P00LogY ^ 2) = N3.frac (6946685448155237749441) (1399154008756049526166209) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1399154008756049526166209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1399154008756049526166209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (6946685448155237749441 : Int) * (1399154008756049526166209 : Int) = (6946685448155237749441 : Int) * 1 * 1399154008756049526166209 := rfl
  have hBridge15 : (q11EdgeS002G033082P00LogP0 * (q11EdgeS002G033082P00LogY ^ 2)) = N3.frac (6946685448155237749441) (1399154008756049526166209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1399154008756049526166209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1399154008756049526166209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6946685448155237749441 : Int) * 1399154008756049526166209 = (6946685448155237749441 : Int) * 1399154008756049526166209 := rfl
  have hBridge19 : (q11EdgeS002G033082P00LogP0 * (q11EdgeS002G033082P00LogY ^ 2)) = q11EdgeS002G033082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082P00LogY ^ 2) 0 q11EdgeS002G033082P00LogP0 q11EdgeS002G033082P00LogP1 q11EdgeS002G033082P00LogP0_exact hBridge19
theorem q11EdgeS002G033082P00LogP2_exact : (q11EdgeS002G033082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G033082P00LogP2 := by
  have hBridge1 : q11EdgeS002G033082P00LogP2 = N3.frac (48256438715611736334068228427987506695812481) (1957631940218123514135515279047493147361493431681) := rfl
  have hBridge2 : q11EdgeS002G033082P00LogP1 = N3.frac (6946685448155237749441) (1399154008756049526166209) := rfl
  have hBridge3 : q11EdgeS002G033082P00LogY = N3.frac (83346778271) (1182858406047) := rfl
  have hInt4 : (1182858406047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1182858406047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1399154008756049526166209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (83346778271 : Int) * (83346778271 : Int) * (1399154008756049526166209 : Int) = (6946685448155237749441 : Int) * 1182858406047 * 1182858406047 := rfl
  have hBridge8 : (q11EdgeS002G033082P00LogY * q11EdgeS002G033082P00LogY) = N3.frac (6946685448155237749441) (1399154008756049526166209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082P00LogY ^ 2) = (q11EdgeS002G033082P00LogY * q11EdgeS002G033082P00LogY) := pow_two q11EdgeS002G033082P00LogY
  have hBridge10 : (q11EdgeS002G033082P00LogY ^ 2) = N3.frac (6946685448155237749441) (1399154008756049526166209) := hBridge9.trans hBridge8
  have hInt11 : (1399154008756049526166209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1399154008756049526166209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1957631940218123514135515279047493147361493431681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6946685448155237749441 : Int) * (6946685448155237749441 : Int) * (1957631940218123514135515279047493147361493431681 : Int) = (48256438715611736334068228427987506695812481 : Int) * 1399154008756049526166209 * 1399154008756049526166209 := rfl
  have hBridge15 : (q11EdgeS002G033082P00LogP1 * (q11EdgeS002G033082P00LogY ^ 2)) = N3.frac (48256438715611736334068228427987506695812481) (1957631940218123514135515279047493147361493431681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1957631940218123514135515279047493147361493431681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1957631940218123514135515279047493147361493431681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (48256438715611736334068228427987506695812481 : Int) * 1957631940218123514135515279047493147361493431681 = (48256438715611736334068228427987506695812481 : Int) * 1957631940218123514135515279047493147361493431681 := rfl
  have hBridge19 : (q11EdgeS002G033082P00LogP1 * (q11EdgeS002G033082P00LogY ^ 2)) = q11EdgeS002G033082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082P00LogY ^ 2) 1 q11EdgeS002G033082P00LogP1 q11EdgeS002G033082P00LogP2 q11EdgeS002G033082P00LogP1_exact hBridge19
theorem q11EdgeS002G033082P00LogP3_exact : (q11EdgeS002G033082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G033082P00LogP3 := by
  have hBridge1 : q11EdgeS002G033082P00LogP3 = N3.frac (335222300605535080152133735639907768206505802175799335729398573121) (2739028576825070609851499524447863177133932944368255375652339894992267329) := rfl
  have hBridge2 : q11EdgeS002G033082P00LogP2 = N3.frac (48256438715611736334068228427987506695812481) (1957631940218123514135515279047493147361493431681) := rfl
  have hBridge3 : q11EdgeS002G033082P00LogY = N3.frac (83346778271) (1182858406047) := rfl
  have hInt4 : (1182858406047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1182858406047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1399154008756049526166209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (83346778271 : Int) * (83346778271 : Int) * (1399154008756049526166209 : Int) = (6946685448155237749441 : Int) * 1182858406047 * 1182858406047 := rfl
  have hBridge8 : (q11EdgeS002G033082P00LogY * q11EdgeS002G033082P00LogY) = N3.frac (6946685448155237749441) (1399154008756049526166209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082P00LogY ^ 2) = (q11EdgeS002G033082P00LogY * q11EdgeS002G033082P00LogY) := pow_two q11EdgeS002G033082P00LogY
  have hBridge10 : (q11EdgeS002G033082P00LogY ^ 2) = N3.frac (6946685448155237749441) (1399154008756049526166209) := hBridge9.trans hBridge8
  have hInt11 : (1957631940218123514135515279047493147361493431681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1399154008756049526166209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2739028576825070609851499524447863177133932944368255375652339894992267329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (48256438715611736334068228427987506695812481 : Int) * (6946685448155237749441 : Int) * (2739028576825070609851499524447863177133932944368255375652339894992267329 : Int) = (335222300605535080152133735639907768206505802175799335729398573121 : Int) * 1957631940218123514135515279047493147361493431681 * 1399154008756049526166209 := rfl
  have hBridge15 : (q11EdgeS002G033082P00LogP2 * (q11EdgeS002G033082P00LogY ^ 2)) = N3.frac (335222300605535080152133735639907768206505802175799335729398573121) (2739028576825070609851499524447863177133932944368255375652339894992267329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2739028576825070609851499524447863177133932944368255375652339894992267329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2739028576825070609851499524447863177133932944368255375652339894992267329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (335222300605535080152133735639907768206505802175799335729398573121 : Int) * 2739028576825070609851499524447863177133932944368255375652339894992267329 = (335222300605535080152133735639907768206505802175799335729398573121 : Int) * 2739028576825070609851499524447863177133932944368255375652339894992267329 := rfl
  have hBridge19 : (q11EdgeS002G033082P00LogP2 * (q11EdgeS002G033082P00LogY ^ 2)) = q11EdgeS002G033082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082P00LogY ^ 2) 2 q11EdgeS002G033082P00LogP2 q11EdgeS002G033082P00LogP3 q11EdgeS002G033082P00LogP2_exact hBridge19
theorem q11EdgeS002G033082P00LogP4_exact : (q11EdgeS002G033082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G033082P00LogP4 := by
  have hBridge1 : q11EdgeS002G033082P00LogP4 = N3.frac (2328683877513591285054778684870019050477082248823383036943758983605469257879780715375361) (3832322813362174716321030264661597058163396483160004468725174685616136838509397881362505814485761) := rfl
  have hBridge2 : q11EdgeS002G033082P00LogP3 = N3.frac (335222300605535080152133735639907768206505802175799335729398573121) (2739028576825070609851499524447863177133932944368255375652339894992267329) := rfl
  have hBridge3 : q11EdgeS002G033082P00LogY = N3.frac (83346778271) (1182858406047) := rfl
  have hInt4 : (1182858406047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1182858406047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1399154008756049526166209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (83346778271 : Int) * (83346778271 : Int) * (1399154008756049526166209 : Int) = (6946685448155237749441 : Int) * 1182858406047 * 1182858406047 := rfl
  have hBridge8 : (q11EdgeS002G033082P00LogY * q11EdgeS002G033082P00LogY) = N3.frac (6946685448155237749441) (1399154008756049526166209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082P00LogY ^ 2) = (q11EdgeS002G033082P00LogY * q11EdgeS002G033082P00LogY) := pow_two q11EdgeS002G033082P00LogY
  have hBridge10 : (q11EdgeS002G033082P00LogY ^ 2) = N3.frac (6946685448155237749441) (1399154008756049526166209) := hBridge9.trans hBridge8
  have hInt11 : (2739028576825070609851499524447863177133932944368255375652339894992267329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1399154008756049526166209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3832322813362174716321030264661597058163396483160004468725174685616136838509397881362505814485761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (335222300605535080152133735639907768206505802175799335729398573121 : Int) * (6946685448155237749441 : Int) * (3832322813362174716321030264661597058163396483160004468725174685616136838509397881362505814485761 : Int) = (2328683877513591285054778684870019050477082248823383036943758983605469257879780715375361 : Int) * 2739028576825070609851499524447863177133932944368255375652339894992267329 * 1399154008756049526166209 := rfl
  have hBridge15 : (q11EdgeS002G033082P00LogP3 * (q11EdgeS002G033082P00LogY ^ 2)) = N3.frac (2328683877513591285054778684870019050477082248823383036943758983605469257879780715375361) (3832322813362174716321030264661597058163396483160004468725174685616136838509397881362505814485761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3832322813362174716321030264661597058163396483160004468725174685616136838509397881362505814485761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3832322813362174716321030264661597058163396483160004468725174685616136838509397881362505814485761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2328683877513591285054778684870019050477082248823383036943758983605469257879780715375361 : Int) * 3832322813362174716321030264661597058163396483160004468725174685616136838509397881362505814485761 = (2328683877513591285054778684870019050477082248823383036943758983605469257879780715375361 : Int) * 3832322813362174716321030264661597058163396483160004468725174685616136838509397881362505814485761 := rfl
  have hBridge19 : (q11EdgeS002G033082P00LogP3 * (q11EdgeS002G033082P00LogY ^ 2)) = q11EdgeS002G033082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082P00LogY ^ 2) 3 q11EdgeS002G033082P00LogP3 q11EdgeS002G033082P00LogP4 q11EdgeS002G033082P00LogP3_exact hBridge19
theorem q11EdgeS002G033082P00LogP5_exact : (q11EdgeS002G033082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G033082P00LogP5 := by
  have hBridge1 : q11EdgeS002G033082P00LogP5 = N3.frac (16176634405277378646414402191028554050873484230411368090522850078782428770430470692381019730040192027182923201) (5362009827162948557095257712580387380464382433792994484798207138687049135146494625402799813802392229757672266719149850049) := rfl
  have hBridge2 : q11EdgeS002G033082P00LogP4 = N3.frac (2328683877513591285054778684870019050477082248823383036943758983605469257879780715375361) (3832322813362174716321030264661597058163396483160004468725174685616136838509397881362505814485761) := rfl
  have hBridge3 : q11EdgeS002G033082P00LogY = N3.frac (83346778271) (1182858406047) := rfl
  have hInt4 : (1182858406047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1182858406047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1399154008756049526166209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (83346778271 : Int) * (83346778271 : Int) * (1399154008756049526166209 : Int) = (6946685448155237749441 : Int) * 1182858406047 * 1182858406047 := rfl
  have hBridge8 : (q11EdgeS002G033082P00LogY * q11EdgeS002G033082P00LogY) = N3.frac (6946685448155237749441) (1399154008756049526166209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082P00LogY ^ 2) = (q11EdgeS002G033082P00LogY * q11EdgeS002G033082P00LogY) := pow_two q11EdgeS002G033082P00LogY
  have hBridge10 : (q11EdgeS002G033082P00LogY ^ 2) = N3.frac (6946685448155237749441) (1399154008756049526166209) := hBridge9.trans hBridge8
  have hInt11 : (3832322813362174716321030264661597058163396483160004468725174685616136838509397881362505814485761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1399154008756049526166209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5362009827162948557095257712580387380464382433792994484798207138687049135146494625402799813802392229757672266719149850049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2328683877513591285054778684870019050477082248823383036943758983605469257879780715375361 : Int) * (6946685448155237749441 : Int) * (5362009827162948557095257712580387380464382433792994484798207138687049135146494625402799813802392229757672266719149850049 : Int) = (16176634405277378646414402191028554050873484230411368090522850078782428770430470692381019730040192027182923201 : Int) * 3832322813362174716321030264661597058163396483160004468725174685616136838509397881362505814485761 * 1399154008756049526166209 := rfl
  have hBridge15 : (q11EdgeS002G033082P00LogP4 * (q11EdgeS002G033082P00LogY ^ 2)) = N3.frac (16176634405277378646414402191028554050873484230411368090522850078782428770430470692381019730040192027182923201) (5362009827162948557095257712580387380464382433792994484798207138687049135146494625402799813802392229757672266719149850049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5362009827162948557095257712580387380464382433792994484798207138687049135146494625402799813802392229757672266719149850049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5362009827162948557095257712580387380464382433792994484798207138687049135146494625402799813802392229757672266719149850049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16176634405277378646414402191028554050873484230411368090522850078782428770430470692381019730040192027182923201 : Int) * 5362009827162948557095257712580387380464382433792994484798207138687049135146494625402799813802392229757672266719149850049 = (16176634405277378646414402191028554050873484230411368090522850078782428770430470692381019730040192027182923201 : Int) * 5362009827162948557095257712580387380464382433792994484798207138687049135146494625402799813802392229757672266719149850049 := rfl
  have hBridge19 : (q11EdgeS002G033082P00LogP4 * (q11EdgeS002G033082P00LogY ^ 2)) = q11EdgeS002G033082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082P00LogY ^ 2) 4 q11EdgeS002G033082P00LogP4 q11EdgeS002G033082P00LogP5 q11EdgeS002G033082P00LogP4_exact hBridge19
theorem q11EdgeS002G033082P00LogP6_exact : (q11EdgeS002G033082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G033082P00LogP6 := by
  have hBridge1 : q11EdgeS002G033082P00LogP6 = N3.frac (112373990823267724965237974832454735278068976684282153280357894025758160304861117242371229349126628938913289825263627540950783680641) (7502277544664371731882750139066941072739853388533014480798830991598795188311136593563038925704168891745264877957196545280809115423640704200794241) := rfl
  have hBridge2 : q11EdgeS002G033082P00LogP5 = N3.frac (16176634405277378646414402191028554050873484230411368090522850078782428770430470692381019730040192027182923201) (5362009827162948557095257712580387380464382433792994484798207138687049135146494625402799813802392229757672266719149850049) := rfl
  have hBridge3 : q11EdgeS002G033082P00LogY = N3.frac (83346778271) (1182858406047) := rfl
  have hInt4 : (1182858406047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1182858406047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1399154008756049526166209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (83346778271 : Int) * (83346778271 : Int) * (1399154008756049526166209 : Int) = (6946685448155237749441 : Int) * 1182858406047 * 1182858406047 := rfl
  have hBridge8 : (q11EdgeS002G033082P00LogY * q11EdgeS002G033082P00LogY) = N3.frac (6946685448155237749441) (1399154008756049526166209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082P00LogY ^ 2) = (q11EdgeS002G033082P00LogY * q11EdgeS002G033082P00LogY) := pow_two q11EdgeS002G033082P00LogY
  have hBridge10 : (q11EdgeS002G033082P00LogY ^ 2) = N3.frac (6946685448155237749441) (1399154008756049526166209) := hBridge9.trans hBridge8
  have hInt11 : (5362009827162948557095257712580387380464382433792994484798207138687049135146494625402799813802392229757672266719149850049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1399154008756049526166209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7502277544664371731882750139066941072739853388533014480798830991598795188311136593563038925704168891745264877957196545280809115423640704200794241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16176634405277378646414402191028554050873484230411368090522850078782428770430470692381019730040192027182923201 : Int) * (6946685448155237749441 : Int) * (7502277544664371731882750139066941072739853388533014480798830991598795188311136593563038925704168891745264877957196545280809115423640704200794241 : Int) = (112373990823267724965237974832454735278068976684282153280357894025758160304861117242371229349126628938913289825263627540950783680641 : Int) * 5362009827162948557095257712580387380464382433792994484798207138687049135146494625402799813802392229757672266719149850049 * 1399154008756049526166209 := rfl
  have hBridge15 : (q11EdgeS002G033082P00LogP5 * (q11EdgeS002G033082P00LogY ^ 2)) = N3.frac (112373990823267724965237974832454735278068976684282153280357894025758160304861117242371229349126628938913289825263627540950783680641) (7502277544664371731882750139066941072739853388533014480798830991598795188311136593563038925704168891745264877957196545280809115423640704200794241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7502277544664371731882750139066941072739853388533014480798830991598795188311136593563038925704168891745264877957196545280809115423640704200794241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7502277544664371731882750139066941072739853388533014480798830991598795188311136593563038925704168891745264877957196545280809115423640704200794241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (112373990823267724965237974832454735278068976684282153280357894025758160304861117242371229349126628938913289825263627540950783680641 : Int) * 7502277544664371731882750139066941072739853388533014480798830991598795188311136593563038925704168891745264877957196545280809115423640704200794241 = (112373990823267724965237974832454735278068976684282153280357894025758160304861117242371229349126628938913289825263627540950783680641 : Int) * 7502277544664371731882750139066941072739853388533014480798830991598795188311136593563038925704168891745264877957196545280809115423640704200794241 := rfl
  have hBridge19 : (q11EdgeS002G033082P00LogP5 * (q11EdgeS002G033082P00LogY ^ 2)) = q11EdgeS002G033082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082P00LogY ^ 2) 5 q11EdgeS002G033082P00LogP5 q11EdgeS002G033082P00LogP6 q11EdgeS002G033082P00LogP5_exact hBridge19
def q11EdgeS002G033082P00LogPositive : QI := ⟨((1679451936535 : Rat) / 1099511627776), ((1679451936537 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G033082P00LogPositive_exact : logPos q11EdgeS002G033082P00LogArgument q11EdgeS002G033082P00LogK = q11EdgeS002G033082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G033082P00LogArgument q11EdgeS002G033082P00LogK q11EdgeS002G033082P00LogDown q11EdgeS002G033082P00LogUp q11EdgeS002G033082P00LogY q11EdgeS002G033082P00LogH0 q11EdgeS002G033082P00LogP6 q11EdgeS002G033082P00LogPositive
    q11EdgeS002G033082P00LogDown_exact q11EdgeS002G033082P00LogUp_exact q11EdgeS002G033082P00LogY_exact q11EdgeS002G033082P00LogH0_exact q11EdgeS002G033082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G033082P00LogDown = N3.frac (633102592159) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G033082P00LogUp = N3.frac (1266205184319) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G033082P00LogY = N3.frac (83346778271) (1182858406047) := rfl
  have hBridge7 : q11EdgeS002G033082P00LogH0 = N3.frac (2067800479668622698537691822764252950442181101309318269115659155454503514721656865890526465132695682059705736483996278928908) (2064373783457735194481674219343449141478787237010302876647309748394513917031400430780077928313921008456703822686872692268865) := rfl
  have hBridge8 : q11EdgeS002G033082P00LogP6 = N3.frac (112373990823267724965237974832454735278068976684282153280357894025758160304861117242371229349126628938913289825263627540950783680641) (7502277544664371731882750139066941072739853388533014480798830991598795188311136593563038925704168891745264877957196545280809115423640704200794241) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (633102592159 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 633102592158 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G033082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1182858406047 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1182858406046 rfl
  have hInt15 : (0 : Int) * 1182858406047 ≤ (83346778271 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 83346778271 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G033082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1182858406047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2064373783457735194481674219343449141478787237010302876647309748394513917031400430780077928313921008456703822686872692268865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2441861882986031388337206717444525306340808863632654066387735668376619349219120719600712135087850534303763491114965949568361193865826655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (83346778271 : Int) * (2067800479668622698537691822764252950442181101309318269115659155454503514721656865890526465132695682059705736483996278928908 : Int) * (2441861882986031388337206717444525306340808863632654066387735668376619349219120719600712135087850534303763491114965949568361193865826655 : Int) = (172344508087608139610978676288062020965462019656454337562152350883677624669896119083122492248872199605149406602238392999876764448158068 : Int) * 1182858406047 * 2064373783457735194481674219343449141478787237010302876647309748394513917031400430780077928313921008456703822686872692268865 := rfl
  have hBridge21 : (q11EdgeS002G033082P00LogY * q11EdgeS002G033082P00LogH0) = N3.frac (172344508087608139610978676288062020965462019656454337562152350883677624669896119083122492248872199605149406602238392999876764448158068) (2441861882986031388337206717444525306340808863632654066387735668376619349219120719600712135087850534303763491114965949568361193865826655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (2441861882986031388337206717444525306340808863632654066387735668376619349219120719600712135087850534303763491114965949568361193865826655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2441861882986031388337206717444525306340808863632654066387735668376619349219120719600712135087850534303763491114965949568361193865826655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (172344508087608139610978676288062020965462019656454337562152350883677624669896119083122492248872199605149406602238392999876764448158068 : Int) * (2441861882986031388337206717444525306340808863632654066387735668376619349219120719600712135087850534303763491114965949568361193865826655 : Int) = (344689016175216279221957352576124041930924039312908675124304701767355249339792238166244984497744399210298813204476785999753528896316136 : Int) * 1 * 2441861882986031388337206717444525306340808863632654066387735668376619349219120719600712135087850534303763491114965949568361193865826655 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G033082P00LogY * q11EdgeS002G033082P00LogH0)) = N3.frac (344689016175216279221957352576124041930924039312908675124304701767355249339792238166244984497744399210298813204476785999753528896316136) (2441861882986031388337206717444525306340808863632654066387735668376619349219120719600712135087850534303763491114965949568361193865826655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1182858406047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (7502277544664371731882750139066941072739853388533014480798830991598795188311136593563038925704168891745264877957196545280809115423640704200794241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (8874132058203899596365514679791489501133139262252633296393674513983495324571324236960869504071848472352686509500261491043552930288475686512580092940677175327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (83346778271 : Int) * (112373990823267724965237974832454735278068976684282153280357894025758160304861117242371229349126628938913289825263627540950783680641 : Int) * (8874132058203899596365514679791489501133139262252633296393674513983495324571324236960869504071848472352686509500261491043552930288475686512580092940677175327 : Int) = (9366010096574283820348300671109683195865216528748733400260424692889380949598133302249249818831344789673297970761407898776753939954070702151711 : Int) * 1182858406047 * 7502277544664371731882750139066941072739853388533014480798830991598795188311136593563038925704168891745264877957196545280809115423640704200794241 := rfl
  have hBridge31 : (q11EdgeS002G033082P00LogY * q11EdgeS002G033082P00LogP6) = N3.frac (9366010096574283820348300671109683195865216528748733400260424692889380949598133302249249818831344789673297970761407898776753939954070702151711) (8874132058203899596365514679791489501133139262252633296393674513983495324571324236960869504071848472352686509500261491043552930288475686512580092940677175327) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1182858406047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1182858406047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1399154008756049526166209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (83346778271 : Int) * (83346778271 : Int) * (1399154008756049526166209 : Int) = (6946685448155237749441 : Int) * 1182858406047 * 1182858406047 := rfl
  have hBridge36 : (q11EdgeS002G033082P00LogY * q11EdgeS002G033082P00LogY) = N3.frac (6946685448155237749441) (1399154008756049526166209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G033082P00LogY ^ 2) = (q11EdgeS002G033082P00LogY * q11EdgeS002G033082P00LogY) := pow_two q11EdgeS002G033082P00LogY
  have hBridge38 : (q11EdgeS002G033082P00LogY ^ 2) = N3.frac (6946685448155237749441) (1399154008756049526166209) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1399154008756049526166209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1399154008756049526166209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1399154008756049526166209 - (6946685448155237749441 : Int) * 1) * (1399154008756049526166209 : Int) = (1392207323307894288416768 : Int) * 1 * 1399154008756049526166209 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G033082P00LogY ^ 2)) = N3.frac (1392207323307894288416768) (1399154008756049526166209) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (8874132058203899596365514679791489501133139262252633296393674513983495324571324236960869504071848472352686509500261491043552930288475686512580092940677175327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1399154008756049526166209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8830072716881967097207608641291215775525747276889336432301415845977765079100419082758370112641906943842975043159665343331607306650969232523246723422648008704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1392207323307894288416768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (9366010096574283820348300671109683195865216528748733400260424692889380949598133302249249818831344789673297970761407898776753939954070702151711 : Int) * 1399154008756049526166209 * (8830072716881967097207608641291215775525747276889336432301415845977765079100419082758370112641906943842975043159665343331607306650969232523246723422648008704 : Int) = (9366010096574283820348300671109683195865216528748733400260424692889380949598133302249249818831344789673297970761407898776753939954070702151711 : Int) * 8874132058203899596365514679791489501133139262252633296393674513983495324571324236960869504071848472352686509500261491043552930288475686512580092940677175327 * (1392207323307894288416768 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G033082P00LogY * q11EdgeS002G033082P00LogP6) / ((1 : Rat) - (q11EdgeS002G033082P00LogY ^ 2))) = N3.frac (9366010096574283820348300671109683195865216528748733400260424692889380949598133302249249818831344789673297970761407898776753939954070702151711) (8830072716881967097207608641291215775525747276889336432301415845977765079100419082758370112641906943842975043159665343331607306650969232523246723422648008704) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (8830072716881967097207608641291215775525747276889336432301415845977765079100419082758370112641906943842975043159665343331607306650969232523246723422648008704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4415036358440983548603804320645607887762873638444668216150707922988882539550209541379185056320953471921487521579832671665803653325484616261623361711324004352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (9366010096574283820348300671109683195865216528748733400260424692889380949598133302249249818831344789673297970761407898776753939954070702151711 : Int) * (4415036358440983548603804320645607887762873638444668216150707922988882539550209541379185056320953471921487521579832671665803653325484616261623361711324004352 : Int) = (9366010096574283820348300671109683195865216528748733400260424692889380949598133302249249818831344789673297970761407898776753939954070702151711 : Int) * 1 * 8830072716881967097207608641291215775525747276889336432301415845977765079100419082758370112641906943842975043159665343331607306650969232523246723422648008704 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G033082P00LogY * q11EdgeS002G033082P00LogP6) / ((1 : Rat) - (q11EdgeS002G033082P00LogY ^ 2)))) = N3.frac (9366010096574283820348300671109683195865216528748733400260424692889380949598133302249249818831344789673297970761407898776753939954070702151711) (4415036358440983548603804320645607887762873638444668216150707922988882539550209541379185056320953471921487521579832671665803653325484616261623361711324004352) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS002G033082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G033082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G033082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G033082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1266205184319 : Int) * 549755813888 - (633102592159 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS002G033082P00LogUp - q11EdgeS002G033082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1266205184318 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (633102592159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1266205184318 : Int) = (1 : Int) * 1099511627776 * (633102592159 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G033082P00LogUp - q11EdgeS002G033082P00LogDown) / q11EdgeS002G033082P00LogDown) = N3.frac (1) (1266205184318) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (2441861882986031388337206717444525306340808863632654066387735668376619349219120719600712135087850534303763491114965949568361193865826655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (4415036358440983548603804320645607887762873638444668216150707922988882539550209541379185056320953471921487521579832671665803653325484616261623361711324004352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (566596332666592888737488221149519678929568783600399087739340850116906592575610224476995415561189028896590898602745192863778135510103859086908331419619913891840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((344689016175216279221957352576124041930924039312908675124304701767355249339792238166244984497744399210298813204476785999753528896316136 : Int) * 4415036358440983548603804320645607887762873638444668216150707922988882539550209541379185056320953471921487521579832671665803653325484616261623361711324004352 - (9366010096574283820348300671109683195865216528748733400260424692889380949598133302249249818831344789673297970761407898776753939954070702151711 : Int) * 2441861882986031388337206717444525306340808863632654066387735668376619349219120719600712135087850534303763491114965949568361193865826655) * (566596332666592888737488221149519678929568783600399087739340850116906592575610224476995415561189028896590898602745192863778135510103859086908331419619913891840 : Int) = (79979762097153687095698576313666238206273692140093432782559530051984708384375758755831680343684575715337760620998713756973074509997872710715687435541732425163 : Int) * 2441861882986031388337206717444525306340808863632654066387735668376619349219120719600712135087850534303763491114965949568361193865826655 * 4415036358440983548603804320645607887762873638444668216150707922988882539550209541379185056320953471921487521579832671665803653325484616261623361711324004352 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G033082P00LogY * q11EdgeS002G033082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G033082P00LogY * q11EdgeS002G033082P00LogP6) / ((1 : Rat) - (q11EdgeS002G033082P00LogY ^ 2))))) = N3.frac (79979762097153687095698576313666238206273692140093432782559530051984708384375758755831680343684575715337760620998713756973074509997872710715687435541732425163) (566596332666592888737488221149519678929568783600399087739340850116906592575610224476995415561189028896590898602745192863778135510103859086908331419619913891840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G033082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (566596332666592888737488221149519678929568783600399087739340850116906592575610224476995415561189028896590898602745192863778135510103859086908331419619913891840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (54034837023410118936299154391242950337368849144019993566450200092020663507042906234454671436423209085139360294603843008401692915926347645464738027536384000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((79979762097153687095698576313666238206273692140093432782559530051984708384375758755831680343684575715337760620998713756973074509997872710715687435541732425163 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 566596332666592888737488221149519678929568783600399087739340850116906592575610224476995415561189028896590898602745192863778135510103859086908331419619913891840) * (54034837023410118936299154391242950337368849144019993566450200092020663507042906234454671436423209085139360294603843008401692915926347645464738027536384000000000000000000000 : Int) = (82535654364019497565045514814972637059523312964981361163308378755992617134422326251211053744004937295757267145650000073461667254105162851030385792924968515248771011333703131 : Int) * 566596332666592888737488221149519678929568783600399087739340850116906592575610224476995415561189028896590898602745192863778135510103859086908331419619913891840 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G033082P00LogY * q11EdgeS002G033082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G033082P00LogY * q11EdgeS002G033082P00LogP6) / ((1 : Rat) - (q11EdgeS002G033082P00LogY ^ 2))))) + ((q11EdgeS002G033082P00LogK : Rat) * L2.lo)) = N3.frac (82535654364019497565045514814972637059523312964981361163308378755992617134422326251211053744004937295757267145650000073461667254105162851030385792924968515248771011333703131) (54034837023410118936299154391242950337368849144019993566450200092020663507042906234454671436423209085139360294603843008401692915926347645464738027536384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (2441861882986031388337206717444525306340808863632654066387735668376619349219120719600712135087850534303763491114965949568361193865826655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (4415036358440983548603804320645607887762873638444668216150707922988882539550209541379185056320953471921487521579832671665803653325484616261623361711324004352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1699788997999778666212464663448559036788706350801197263218022550350719777726830673430986246683567086689772695808235578591334406530311577260724994258859741675520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((344689016175216279221957352576124041930924039312908675124304701767355249339792238166244984497744399210298813204476785999753528896316136 : Int) * 4415036358440983548603804320645607887762873638444668216150707922988882539550209541379185056320953471921487521579832671665803653325484616261623361711324004352 + (9366010096574283820348300671109683195865216528748733400260424692889380949598133302249249818831344789673297970761407898776753939954070702151711 : Int) * 2441861882986031388337206717444525306340808863632654066387735668376619349219120719600712135087850534303763491114965949568361193865826655) * (1699788997999778666212464663448559036788706350801197263218022550350719777726830673430986246683567086689772695808235578591334406530311577260724994258859741675520 : Int) = (239939286291468273114870091139540382810337830876341114564405726680672325680140801090826231593696459068373781998484189710356709814075676232680826941065854092959 : Int) * 2441861882986031388337206717444525306340808863632654066387735668376619349219120719600712135087850534303763491114965949568361193865826655 * 4415036358440983548603804320645607887762873638444668216150707922988882539550209541379185056320953471921487521579832671665803653325484616261623361711324004352 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G033082P00LogY * q11EdgeS002G033082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G033082P00LogY * q11EdgeS002G033082P00LogP6) / ((1 : Rat) - (q11EdgeS002G033082P00LogY ^ 2))))) = N3.frac (239939286291468273114870091139540382810337830876341114564405726680672325680140801090826231593696459068373781998484189710356709814075676232680826941065854092959) (1699788997999778666212464663448559036788706350801197263218022550350719777726830673430986246683567086689772695808235578591334406530311577260724994258859741675520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1699788997999778666212464663448559036788706350801197263218022550350719777726830673430986246683567086689772695808235578591334406530311577260724994258859741675520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1266205184318 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1699788997999778666212464663448559036788706350801197263218022550350719777726830673430986246683567086689772695808235578591334406530311577260724994258859741675520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((239939286291468273114870091139540382810337830876341114564405726680672325680140801090826231593696459068373781998484189710356709814075676232680826941065854092959 : Int) * 1266205184318 + (1 : Int) * 1699788997999778666212464663448559036788706350801197263218022550350719777726830673430986246683567086689772695808235578591334406530311577260724994258859741675520) * (1699788997999778666212464663448559036788706350801197263218022550350719777726830673430986246683567086689772695808235578591334406530311577260724994258859741675520 : Int) = (239939286292810700881753161045170818480279046733618318468340340821192868086690597124866158202152272802583401471350850871836078176258037403108889826855303677599 : Int) * 1699788997999778666212464663448559036788706350801197263218022550350719777726830673430986246683567086689772695808235578591334406530311577260724994258859741675520 * 1266205184318 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G033082P00LogY * q11EdgeS002G033082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G033082P00LogY * q11EdgeS002G033082P00LogP6) / ((1 : Rat) - (q11EdgeS002G033082P00LogY ^ 2))))) + ((q11EdgeS002G033082P00LogUp - q11EdgeS002G033082P00LogDown) / q11EdgeS002G033082P00LogDown)) = N3.frac (239939286292810700881753161045170818480279046733618318468340340821192868086690597124866158202152272802583401471350850871836078176258037403108889826855303677599) (1699788997999778666212464663448559036788706350801197263218022550350719777726830673430986246683567086689772695808235578591334406530311577260724994258859741675520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G033082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1699788997999778666212464663448559036788706350801197263218022550350719777726830673430986246683567086689772695808235578591334406530311577260724994258859741675520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (162104511070230356808897463173728851012106547432059980699350600276061990521128718703364014309269627255418080883811529025205078747779042936394214082609152000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((239939286292810700881753161045170818480279046733618318468340340821192868086690597124866158202152272802583401471350850871836078176258037403108889826855303677599 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 1699788997999778666212464663448559036788706350801197263218022550350719777726830673430986246683567086689772695808235578591334406530311577260724994258859741675520) * (162104511070230356808897463173728851012106547432059980699350600276061990521128718703364014309269627255418080883811529025205078747779042936394214082609152000000000000000000000 : Int) = (247606963092187204357243726957217607261055414400795365437465339683547265299827587231995488495518097009516835855220287140388549434385123031483233521399830163192397055428046447 : Int) * 1699788997999778666212464663448559036788706350801197263218022550350719777726830673430986246683567086689772695808235578591334406530311577260724994258859741675520 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G033082P00LogY * q11EdgeS002G033082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G033082P00LogY * q11EdgeS002G033082P00LogP6) / ((1 : Rat) - (q11EdgeS002G033082P00LogY ^ 2))))) + ((q11EdgeS002G033082P00LogUp - q11EdgeS002G033082P00LogDown) / q11EdgeS002G033082P00LogDown)) + ((q11EdgeS002G033082P00LogK : Rat) * L2.hi)) = N3.frac (247606963092187204357243726957217607261055414400795365437465339683547265299827587231995488495518097009516835855220287140388549434385123031483233521399830163192397055428046447) (162104511070230356808897463173728851012106547432059980699350600276061990521128718703364014309269627255418080883811529025205078747779042936394214082609152000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (54034837023410118936299154391242950337368849144019993566450200092020663507042906234454671436423209085139360294603843008401692915926347645464738027536384000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1679451936535 : Int) * 54034837023410118936299154391242950337368849144019993566450200092020663507042906234454671436423209085139360294603843008401692915926347645464738027536384000000000000000000000 ≤ (82535654364019497565045514814972637059523312964981361163308378755992617134422326251211053744004937295757267145650000073461667254105162851030385792924968515248771011333703131 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21156436862573285282565640454794769238285988236314741278641851968227051116278909816979175582380000771404607233013898875148328016592591613760332463336652255001674295757766656 rfl
  have hInt114 : (82535654364019497565045514814972637059523312964981361163308378755992617134422326251211053744004937295757267145650000073461667254105162851030385792924968515248771011333703131 : Int) * 1099511627776 < ((1679451936535 : Int)+1) * 54034837023410118936299154391242950337368849144019993566450200092020663507042906234454671436423209085139360294603843008401692915926347645464738027536384000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32878400160836833653733513936448181099082860907705252287808348123793612390763996417475495854043208313734753061589944133253364899333756031704405564199731744998325704242233343 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G033082P00LogY * q11EdgeS002G033082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G033082P00LogY * q11EdgeS002G033082P00LogP6) / ((1 : Rat) - (q11EdgeS002G033082P00LogY ^ 2))))) + ((q11EdgeS002G033082P00LogK : Rat) * L2.lo))) = N3.frac (1679451936535) 1099511627776 := root129_rdn_cert (1679451936535 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (162104511070230356808897463173728851012106547432059980699350600276061990521128718703364014309269627255418080883811529025205078747779042936394214082609152000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1679451936537 : Int)-1) * 162104511070230356808897463173728851012106547432059980699350600276061990521128718703364014309269627255418080883811529025205078747779042936394214082609152000000000000000000000 < (247606963092187204357243726957217607261055414400795365437465339683547265299827587231995488495518097009516835855220287140388549434385123031483233521399830163192397055428046447 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42884768634712241318559438994350994018671443993136739791456210954248678712896934957694213520951315824304146562892364212339161460203070622552786864838735081000645384703311871 rfl
  have hInt118 : (247606963092187204357243726957217607261055414400795365437465339683547265299827587231995488495518097009516835855220287140388549434385123031483233521399830163192397055428046447 : Int) * 1099511627776 ≤ (1679451936537 : Int) * 162104511070230356808897463173728851012106547432059980699350600276061990521128718703364014309269627255418080883811529025205078747779042936394214082609152000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 119219742435518115490338024179377856993435103438923240907894389321813311808231783745669800788318311431113934320919164812865917287575972313841427217770416918999354615296688128 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G033082P00LogY * q11EdgeS002G033082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G033082P00LogY * q11EdgeS002G033082P00LogP6) / ((1 : Rat) - (q11EdgeS002G033082P00LogY ^ 2))))) + ((q11EdgeS002G033082P00LogUp - q11EdgeS002G033082P00LogDown) / q11EdgeS002G033082P00LogDown)) + ((q11EdgeS002G033082P00LogK : Rat) * L2.hi))) = N3.frac (1679451936537) 1099511627776 := root129_rup_cert (1679451936537 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G033082P00LogPositive.lo = N3.frac (1679451936535) (1099511627776) := rfl
  have hBridge121 : q11EdgeS002G033082P00LogPositive.hi = N3.frac (1679451936537) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1679451936535 : Int) * 1099511627776 = (1679451936535 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G033082P00LogY * q11EdgeS002G033082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G033082P00LogY * q11EdgeS002G033082P00LogP6) / ((1 : Rat) - (q11EdgeS002G033082P00LogY ^ 2))))) + ((q11EdgeS002G033082P00LogK : Rat) * L2.lo))) = q11EdgeS002G033082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1679451936537 : Int) * 1099511627776 = (1679451936537 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G033082P00LogY * q11EdgeS002G033082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G033082P00LogY * q11EdgeS002G033082P00LogP6) / ((1 : Rat) - (q11EdgeS002G033082P00LogY ^ 2))))) + ((q11EdgeS002G033082P00LogUp - q11EdgeS002G033082P00LogDown) / q11EdgeS002G033082P00LogDown)) + ((q11EdgeS002G033082P00LogK : Rat) * L2.hi))) = q11EdgeS002G033082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G033082P00LogValue : QI := ⟨((1679451936535 : Rat) / 1099511627776), ((1679451936537 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G033082P00LogValue_exact : logI q11EdgeS002G033082P00LogArgument = q11EdgeS002G033082P00LogValue := by
  refine q11LogI082_exact q11EdgeS002G033082P00LogArgument q11EdgeS002G033082P00LogK q11EdgeS002G033082P00LogPositive q11EdgeS002G033082P00LogValue q11EdgeS002G033082P00LogK_exact q11EdgeS002G033082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G033082P00LogArgument = N3.frac (1701434254439930511086656533536301) (369360900156925575545416900000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (369360900156925575545416900000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 369360900156925575545416899999999 rfl
  have hInt7 : (0 : Int) * 369360900156925575545416900000000 < (1701434254439930511086656533536301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1701434254439930511086656533536300 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G033082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G033082P00LogPositive.lo = N3.frac (1679451936535) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G033082P00LogPositive.hi = N3.frac (1679451936537) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G033082P00LogValue.lo = N3.frac (1679451936535) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G033082P00LogValue.hi = N3.frac (1679451936537) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1679451936535 : Int) * 1099511627776 = (1679451936535 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G033082P00LogPositive.lo = q11EdgeS002G033082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1679451936537 : Int) * 1099511627776 = (1679451936537 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G033082P00LogPositive.hi = q11EdgeS002G033082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G033082P00AtanMagnitude : Rat := ((13690641894893967 : Rat) / 1270659277343750)
def q11EdgeS002G033082P00AtanReduced : Rat := ((1270659277343750 : Rat) / 13690641894893967)
def q11EdgeS002G033082P00AtanRatio : Rat := ((1270659277343750 : Rat) / 13690641894893967)
def q11EdgeS002G033082P00AtanDown : Rat := ((102048148005 : Rat) / 1099511627776)
def q11EdgeS002G033082P00AtanUp : Rat := ((51024074003 : Rat) / 549755813888)
def q11EdgeS002G033082P00AtanIndex : Nat := 0
theorem q11EdgeS002G033082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G033082P00AtanArgument = q11EdgeS002G033082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS002G033082P00AtanArgument = N3.frac (13690641894893967) (1270659277343750) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1270659277343750 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1270659277343749 rfl
  have hInt5 : (0 : Int) * 1270659277343750 ≤ (13690641894893967 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13690641894893967 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G033082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G033082P00AtanMagnitude = N3.frac (13690641894893967) (1270659277343750) := rfl
  have hInt8 : (1270659277343750 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1270659277343750 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (13690641894893967 : Int) * 1270659277343750 = (13690641894893967 : Int) * 1270659277343750 := rfl
  have hBridge11 : q11EdgeS002G033082P00AtanArgument = q11EdgeS002G033082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G033082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS002G033082P00AtanMagnitude = q11EdgeS002G033082P00AtanReduced := by
  have hBridge1 : q11EdgeS002G033082P00AtanMagnitude = N3.frac (13690641894893967) (1270659277343750) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1270659277343750 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1270659277343749 rfl
  have hInt5 : (1 : Int) * 1270659277343750 < (13690641894893967 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12419982617550216 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G033082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1270659277343750 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (13690641894893967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (13690641894893967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1270659277343750 * (13690641894893967 : Int) = (1270659277343750 : Int) * 1 * (13690641894893967 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G033082P00AtanMagnitude) = N3.frac (1270659277343750) (13690641894893967) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G033082P00AtanReduced = N3.frac (1270659277343750) (13690641894893967) := rfl
  have hInt14 : (13690641894893967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (13690641894893967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1270659277343750 : Int) * 13690641894893967 = (1270659277343750 : Int) * 13690641894893967 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G033082P00AtanMagnitude) = q11EdgeS002G033082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G033082P00AtanIndex_exact : atIdx q11EdgeS002G033082P00AtanReduced = q11EdgeS002G033082P00AtanIndex := by
  have hBridge1 : q11EdgeS002G033082P00AtanReduced = N3.frac (1270659277343750) (13690641894893967) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (13690641894893967 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13690641894893966 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1270659277343750 : Int) * 8 < (1 : Int) * 13690641894893967 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3525367676143966 rfl
  have hBridge13 : q11EdgeS002G033082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G033082P00AtanIndex]
theorem q11EdgeS002G033082P00AtanRatio_exact : (q11EdgeS002G033082P00AtanReduced - (q11EdgeS002G033082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS002G033082P00AtanReduced * ((q11EdgeS002G033082P00AtanIndex : Rat) / 4)) = q11EdgeS002G033082P00AtanRatio := by
  have hBridge1 : q11EdgeS002G033082P00AtanReduced = N3.frac (1270659277343750) (13690641894893967) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G033082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G033082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G033082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G033082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (13690641894893967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13690641894893967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1270659277343750 : Int) * 1 - (0 : Int) * 13690641894893967) * (13690641894893967 : Int) = (1270659277343750 : Int) * 13690641894893967 * 1 := rfl
  have hBridge16 : (q11EdgeS002G033082P00AtanReduced - ((q11EdgeS002G033082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (1270659277343750) (13690641894893967) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (13690641894893967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1270659277343750 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 13690641894893967 * 1 := rfl
  have hBridge22 : (q11EdgeS002G033082P00AtanReduced * ((q11EdgeS002G033082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G033082P00AtanReduced * ((q11EdgeS002G033082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (13690641894893967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13690641894893967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1270659277343750 : Int) * 1 * (13690641894893967 : Int) = (1270659277343750 : Int) * 13690641894893967 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G033082P00AtanReduced - ((q11EdgeS002G033082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G033082P00AtanReduced * ((q11EdgeS002G033082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1270659277343750) (13690641894893967) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G033082P00AtanRatio = N3.frac (1270659277343750) (13690641894893967) := rfl
  have hInt35 : (13690641894893967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (13690641894893967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1270659277343750 : Int) * 13690641894893967 = (1270659277343750 : Int) * 13690641894893967 := rfl
  have hBridge38 : ((q11EdgeS002G033082P00AtanReduced - ((q11EdgeS002G033082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G033082P00AtanReduced * ((q11EdgeS002G033082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G033082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G033082P00AtanDown_exact : rdn q11EdgeS002G033082P00AtanRatio = q11EdgeS002G033082P00AtanDown := by
  have hBridge1 : q11EdgeS002G033082P00AtanRatio = N3.frac (1270659277343750) (13690641894893967) := rfl
  have hInt2 : 0 < (13690641894893967 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (102048148005 : Int) * 13690641894893967 ≤ (1270659277343750 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7309201802414165 rfl
  have hInt4 : (1270659277343750 : Int) * 1099511627776 < ((102048148005 : Int)+1) * 13690641894893967 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6381440092479801 rfl
  have hBridge5 : (rdn q11EdgeS002G033082P00AtanRatio) = N3.frac (102048148005) 1099511627776 := root129_rdn_cert (102048148005 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G033082P00AtanDown = N3.frac (102048148005) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (102048148005 : Int) * 1099511627776 = (102048148005 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G033082P00AtanRatio) = q11EdgeS002G033082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G033082P00AtanUp_exact : rup q11EdgeS002G033082P00AtanRatio = q11EdgeS002G033082P00AtanUp := by
  have hBridge1 : q11EdgeS002G033082P00AtanRatio = N3.frac (1270659277343750) (13690641894893967) := rfl
  have hInt2 : 0 < (13690641894893967 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((102048148006 : Int)-1) * 13690641894893967 < (1270659277343750 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7309201802414164 rfl
  have hInt4 : (1270659277343750 : Int) * 1099511627776 ≤ (102048148006 : Int) * 13690641894893967 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6381440092479802 rfl
  have hBridge5 : (rup q11EdgeS002G033082P00AtanRatio) = N3.frac (102048148006) 1099511627776 := root129_rup_cert (102048148006 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G033082P00AtanUp = N3.frac (51024074003) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (102048148006 : Int) * 549755813888 = (51024074003 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G033082P00AtanRatio) = q11EdgeS002G033082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G033082P00AtanH0 : Rat := ((198265249330331101501769497528564418955550208901222145776870094950067458050440195056915303597591563085201833064732817284977 : Rat) / (77 * 2 ^ 400))
def q11EdgeS002G033082P00AtanH1 : Rat := ((163626134206671393471003696039795229478102938607183362278045574375825451809441663174887186196782197 : Rat) / (231 * 2 ^ 320))
def q11EdgeS002G033082P00AtanH2 : Rat := ((135215702666192362316827084961695565203780404633455107544867223039783583877 : Rat) / (385 * 2 ^ 240))
def q11EdgeS002G033082P00AtanH3 : Rat := ((15969566624536685032706778083010811697341965493911 : Rat) / (77 * 2 ^ 160))
def q11EdgeS002G033082P00AtanH4 : Rat := ((13204459595159667452447711 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G033082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G033082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G033082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G033082P00AtanP1 : Rat := ((10413824511250385480025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G033082P00AtanP2 : Rat := ((108447740951119330019228384674157349674000625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G033082P00AtanP3 : Rat := ((1129355742906498671515811517134597447882649809264825798752775015625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G033082P00AtanP4 : Rat := ((11760912517401084526426929659751878649973553329874754985558549786952750602963092500390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G033082P00AtanP5 : Rat := ((122476079048382889785489089055802010644336063226584569132784704497170721659156107850645189802678159140634765625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G033082P00AtanP6 : Rat := ((1275444394035889524405247002791309180053706758996794377587774497062098487566180330907411871231971533957801824271376411649218994140625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G033082P00AtanH6_exact : hsum (-q11EdgeS002G033082P00AtanDown ^ 2) 6 0 = q11EdgeS002G033082P00AtanH6 := by
  have hBridge1 : q11EdgeS002G033082P00AtanDown = N3.frac (102048148005) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (102048148005 : Int) * (102048148005 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10413824511250385480025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G033082P00AtanDown * q11EdgeS002G033082P00AtanDown) = N3.frac (10413824511250385480025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P00AtanDown ^ 2) = (q11EdgeS002G033082P00AtanDown * q11EdgeS002G033082P00AtanDown) := pow_two q11EdgeS002G033082P00AtanDown
  have hBridge8 : (q11EdgeS002G033082P00AtanDown ^ 2) = N3.frac (10413824511250385480025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G033082P00AtanDown ^ 2)) = N3.frac (-10413824511250385480025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10413824511250385480025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G033082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G033082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G033082P00AtanH5_exact : hsum (-q11EdgeS002G033082P00AtanDown ^ 2) 5 1 = q11EdgeS002G033082P00AtanH5 := by
  have hBridge1 : q11EdgeS002G033082P00AtanDown = N3.frac (102048148005) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (102048148005 : Int) * (102048148005 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10413824511250385480025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G033082P00AtanDown * q11EdgeS002G033082P00AtanDown) = N3.frac (10413824511250385480025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P00AtanDown ^ 2) = (q11EdgeS002G033082P00AtanDown * q11EdgeS002G033082P00AtanDown) := pow_two q11EdgeS002G033082P00AtanDown
  have hBridge8 : (q11EdgeS002G033082P00AtanDown ^ 2) = N3.frac (10413824511250385480025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G033082P00AtanDown ^ 2)) = N3.frac (-10413824511250385480025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10413824511250385480025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G033082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G033082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-10413824511250385480025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G033082P00AtanDown ^ 2)) * q11EdgeS002G033082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G033082P00AtanDown ^ 2)) * q11EdgeS002G033082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G033082P00AtanDown ^ 2)) * q11EdgeS002G033082P00AtanH6)) = q11EdgeS002G033082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G033082P00AtanDown ^ 2) 5 0 q11EdgeS002G033082P00AtanH6 q11EdgeS002G033082P00AtanH5 q11EdgeS002G033082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_525a48042e374cfb : q11EdgeS002G033082P00AtanH4 = N3.frac (13204459595159667452447711) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G033082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082P00AtanH4_exact : hsum (-q11EdgeS002G033082P00AtanDown ^ 2) 4 2 = q11EdgeS002G033082P00AtanH4 := by
  have hBridge1 : q11EdgeS002G033082P00AtanDown = N3.frac (102048148005) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (102048148005 : Int) * (102048148005 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10413824511250385480025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G033082P00AtanDown * q11EdgeS002G033082P00AtanDown) = N3.frac (10413824511250385480025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P00AtanDown ^ 2) = (q11EdgeS002G033082P00AtanDown * q11EdgeS002G033082P00AtanDown) := pow_two q11EdgeS002G033082P00AtanDown
  have hBridge8 : (q11EdgeS002G033082P00AtanDown ^ 2) = N3.frac (10413824511250385480025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G033082P00AtanDown ^ 2)) = N3.frac (-10413824511250385480025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10413824511250385480025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G033082P00AtanH4 = N3.frac (13204459595159667452447711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_525a48042e374cfb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G033082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-10413824511250385480025 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-10413824511250385480025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G033082P00AtanDown ^ 2)) * q11EdgeS002G033082P00AtanH5) = N3.frac (-10413824511250385480025) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-10413824511250385480025 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13204459595159667452447711 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G033082P00AtanDown ^ 2)) * q11EdgeS002G033082P00AtanH5)) = N3.frac (13204459595159667452447711) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13204459595159667452447711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13204459595159667452447711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G033082P00AtanDown ^ 2)) * q11EdgeS002G033082P00AtanH5)) = q11EdgeS002G033082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G033082P00AtanDown ^ 2) 4 1 q11EdgeS002G033082P00AtanH5 q11EdgeS002G033082P00AtanH4 q11EdgeS002G033082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_71ed63e45557bae0 : q11EdgeS002G033082P00AtanH3 = N3.frac (15969566624536685032706778083010811697341965493911) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G033082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082P00AtanH3_exact : hsum (-q11EdgeS002G033082P00AtanDown ^ 2) 3 3 = q11EdgeS002G033082P00AtanH3 := by
  have hBridge1 : q11EdgeS002G033082P00AtanDown = N3.frac (102048148005) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (102048148005 : Int) * (102048148005 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10413824511250385480025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G033082P00AtanDown * q11EdgeS002G033082P00AtanDown) = N3.frac (10413824511250385480025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P00AtanDown ^ 2) = (q11EdgeS002G033082P00AtanDown * q11EdgeS002G033082P00AtanDown) := pow_two q11EdgeS002G033082P00AtanDown
  have hBridge8 : (q11EdgeS002G033082P00AtanDown ^ 2) = N3.frac (10413824511250385480025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G033082P00AtanDown ^ 2)) = N3.frac (-10413824511250385480025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10413824511250385480025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G033082P00AtanH3 = N3.frac (15969566624536685032706778083010811697341965493911) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_71ed63e45557bae0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G033082P00AtanH4 = N3.frac (13204459595159667452447711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_525a48042e374cfb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-10413824511250385480025 : Int) * (13204459595159667452447711 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-15278769443321009647679296695471645553327496975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G033082P00AtanDown ^ 2)) * q11EdgeS002G033082P00AtanH4) = N3.frac (-15278769443321009647679296695471645553327496975) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-15278769443321009647679296695471645553327496975 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15969566624536685032706778083010811697341965493911 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G033082P00AtanDown ^ 2)) * q11EdgeS002G033082P00AtanH4)) = N3.frac (15969566624536685032706778083010811697341965493911) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15969566624536685032706778083010811697341965493911 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15969566624536685032706778083010811697341965493911 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G033082P00AtanDown ^ 2)) * q11EdgeS002G033082P00AtanH4)) = q11EdgeS002G033082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G033082P00AtanDown ^ 2) 3 2 q11EdgeS002G033082P00AtanH4 q11EdgeS002G033082P00AtanH3 q11EdgeS002G033082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ad78b10f0bf8b5c9 : q11EdgeS002G033082P00AtanH2 = N3.frac (135215702666192362316827084961695565203780404633455107544867223039783583877) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G033082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082P00AtanH2_exact : hsum (-q11EdgeS002G033082P00AtanDown ^ 2) 2 4 = q11EdgeS002G033082P00AtanH2 := by
  have hBridge1 : q11EdgeS002G033082P00AtanDown = N3.frac (102048148005) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (102048148005 : Int) * (102048148005 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10413824511250385480025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G033082P00AtanDown * q11EdgeS002G033082P00AtanDown) = N3.frac (10413824511250385480025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P00AtanDown ^ 2) = (q11EdgeS002G033082P00AtanDown * q11EdgeS002G033082P00AtanDown) := pow_two q11EdgeS002G033082P00AtanDown
  have hBridge8 : (q11EdgeS002G033082P00AtanDown ^ 2) = N3.frac (10413824511250385480025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G033082P00AtanDown ^ 2)) = N3.frac (-10413824511250385480025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10413824511250385480025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G033082P00AtanH2 = N3.frac (135215702666192362316827084961695565203780404633455107544867223039783583877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ad78b10f0bf8b5c9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G033082P00AtanH3 = N3.frac (15969566624536685032706778083010811697341965493911) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_71ed63e45557bae0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-10413824511250385480025 : Int) * (15969566624536685032706778083010811697341965493911 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-166304264348646212217364519101832102987171085193510446099290891949627775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G033082P00AtanDown ^ 2)) * q11EdgeS002G033082P00AtanH3) = N3.frac (-166304264348646212217364519101832102987171085193510446099290891949627775) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-166304264348646212217364519101832102987171085193510446099290891949627775 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135215702666192362316827084961695565203780404633455107544867223039783583877 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G033082P00AtanDown ^ 2)) * q11EdgeS002G033082P00AtanH3)) = N3.frac (135215702666192362316827084961695565203780404633455107544867223039783583877) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135215702666192362316827084961695565203780404633455107544867223039783583877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135215702666192362316827084961695565203780404633455107544867223039783583877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G033082P00AtanDown ^ 2)) * q11EdgeS002G033082P00AtanH3)) = q11EdgeS002G033082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G033082P00AtanDown ^ 2) 2 3 q11EdgeS002G033082P00AtanH3 q11EdgeS002G033082P00AtanH2 q11EdgeS002G033082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_aa0505084834f509 : q11EdgeS002G033082P00AtanH1 = N3.frac (163626134206671393471003696039795229478102938607183362278045574375825451809441663174887186196782197) (((231 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G033082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082P00AtanH1_exact : hsum (-q11EdgeS002G033082P00AtanDown ^ 2) 1 5 = q11EdgeS002G033082P00AtanH1 := by
  have hBridge1 : q11EdgeS002G033082P00AtanDown = N3.frac (102048148005) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (102048148005 : Int) * (102048148005 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10413824511250385480025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G033082P00AtanDown * q11EdgeS002G033082P00AtanDown) = N3.frac (10413824511250385480025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P00AtanDown ^ 2) = (q11EdgeS002G033082P00AtanDown * q11EdgeS002G033082P00AtanDown) := pow_two q11EdgeS002G033082P00AtanDown
  have hBridge8 : (q11EdgeS002G033082P00AtanDown ^ 2) = N3.frac (10413824511250385480025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G033082P00AtanDown ^ 2)) = N3.frac (-10413824511250385480025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10413824511250385480025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G033082P00AtanH1 = N3.frac (163626134206671393471003696039795229478102938607183362278045574375825451809441663174887186196782197) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_aa0505084834f509
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G033082P00AtanH2 = N3.frac (135215702666192362316827084961695565203780404633455107544867223039783583877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ad78b10f0bf8b5c9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-10413824511250385480025 : Int) * (135215702666192362316827084961695565203780404633455107544867223039783583877 : Int) * (((77 * 2 ^ 320 : Nat) : Int) : Int) = (-281622519746227624470991778420094448768436538092967002625543142161822358555886392293631499111385 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G033082P00AtanDown ^ 2)) * q11EdgeS002G033082P00AtanH2) = N3.frac (-281622519746227624470991778420094448768436538092967002625543142161822358555886392293631499111385) (((77 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 320 : Nat) : Int) + (-281622519746227624470991778420094448768436538092967002625543142161822358555886392293631499111385 : Int) * 3) * (((231 * 2 ^ 320 : Nat) : Int) : Int) = (163626134206671393471003696039795229478102938607183362278045574375825451809441663174887186196782197 : Int) * 3 * ((77 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G033082P00AtanDown ^ 2)) * q11EdgeS002G033082P00AtanH2)) = N3.frac (163626134206671393471003696039795229478102938607183362278045574375825451809441663174887186196782197) (((231 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (163626134206671393471003696039795229478102938607183362278045574375825451809441663174887186196782197 : Int) * ((231 * 2 ^ 320 : Nat) : Int) = (163626134206671393471003696039795229478102938607183362278045574375825451809441663174887186196782197 : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G033082P00AtanDown ^ 2)) * q11EdgeS002G033082P00AtanH2)) = q11EdgeS002G033082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G033082P00AtanDown ^ 2) 1 4 q11EdgeS002G033082P00AtanH2 q11EdgeS002G033082P00AtanH1 q11EdgeS002G033082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_4df07f3292cdffb6 : q11EdgeS002G033082P00AtanH0 = N3.frac (198265249330331101501769497528564418955550208901222145776870094950067458050440195056915303597591563085201833064732817284977) (((77 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G033082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082P00AtanH0_exact : hsum (-q11EdgeS002G033082P00AtanDown ^ 2) 0 6 = q11EdgeS002G033082P00AtanH0 := by
  have hBridge1 : q11EdgeS002G033082P00AtanDown = N3.frac (102048148005) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (102048148005 : Int) * (102048148005 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10413824511250385480025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G033082P00AtanDown * q11EdgeS002G033082P00AtanDown) = N3.frac (10413824511250385480025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P00AtanDown ^ 2) = (q11EdgeS002G033082P00AtanDown * q11EdgeS002G033082P00AtanDown) := pow_two q11EdgeS002G033082P00AtanDown
  have hBridge8 : (q11EdgeS002G033082P00AtanDown ^ 2) = N3.frac (10413824511250385480025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G033082P00AtanDown ^ 2)) = N3.frac (-10413824511250385480025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10413824511250385480025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G033082P00AtanH0 = N3.frac (198265249330331101501769497528564418955550208901222145776870094950067458050440195056915303597591563085201833064732817284977) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4df07f3292cdffb6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G033082P00AtanH1 = N3.frac (163626134206671393471003696039795229478102938607183362278045574375825451809441663174887186196782197) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_aa0505084834f509
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-10413824511250385480025 : Int) * (163626134206671393471003696039795229478102938607183362278045574375825451809441663174887186196782197 : Int) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (-567991282360859901736278715667495367837137146628064711090675503562408844856576929567388604979049935362711177168739704975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G033082P00AtanDown ^ 2)) * q11EdgeS002G033082P00AtanH1) = N3.frac (-567991282360859901736278715667495367837137146628064711090675503562408844856576929567388604979049935362711177168739704975) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 400 : Nat) : Int) + (-567991282360859901736278715667495367837137146628064711090675503562408844856576929567388604979049935362711177168739704975 : Int) * 1) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (198265249330331101501769497528564418955550208901222145776870094950067458050440195056915303597591563085201833064732817284977 : Int) * 1 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G033082P00AtanDown ^ 2)) * q11EdgeS002G033082P00AtanH1)) = N3.frac (198265249330331101501769497528564418955550208901222145776870094950067458050440195056915303597591563085201833064732817284977) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (198265249330331101501769497528564418955550208901222145776870094950067458050440195056915303597591563085201833064732817284977 : Int) * ((77 * 2 ^ 400 : Nat) : Int) = (198265249330331101501769497528564418955550208901222145776870094950067458050440195056915303597591563085201833064732817284977 : Int) * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G033082P00AtanDown ^ 2)) * q11EdgeS002G033082P00AtanH1)) = q11EdgeS002G033082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G033082P00AtanDown ^ 2) 0 5 q11EdgeS002G033082P00AtanH1 q11EdgeS002G033082P00AtanH0 q11EdgeS002G033082P00AtanH1_exact hBridge33
theorem q11EdgeS002G033082P00AtanP0_exact : (q11EdgeS002G033082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G033082P00AtanP0 := by
  have hBridge1 : q11EdgeS002G033082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G033082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_eb72c1e8ca52f45d : q11EdgeS002G033082P00AtanP1 = N3.frac (10413824511250385480025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G033082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082P00AtanP1_exact : (q11EdgeS002G033082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G033082P00AtanP1 := by
  have hBridge1 : q11EdgeS002G033082P00AtanP1 = N3.frac (10413824511250385480025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_eb72c1e8ca52f45d
  have hBridge2 : q11EdgeS002G033082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G033082P00AtanDown = N3.frac (102048148005) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (102048148005 : Int) * (102048148005 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10413824511250385480025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G033082P00AtanDown * q11EdgeS002G033082P00AtanDown) = N3.frac (10413824511250385480025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082P00AtanDown ^ 2) = (q11EdgeS002G033082P00AtanDown * q11EdgeS002G033082P00AtanDown) := pow_two q11EdgeS002G033082P00AtanDown
  have hBridge10 : (q11EdgeS002G033082P00AtanDown ^ 2) = N3.frac (10413824511250385480025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (10413824511250385480025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10413824511250385480025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G033082P00AtanP0 * (q11EdgeS002G033082P00AtanDown ^ 2)) = N3.frac (10413824511250385480025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10413824511250385480025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (10413824511250385480025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G033082P00AtanP0 * (q11EdgeS002G033082P00AtanDown ^ 2)) = q11EdgeS002G033082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082P00AtanDown ^ 2) 0 q11EdgeS002G033082P00AtanP0 q11EdgeS002G033082P00AtanP1 q11EdgeS002G033082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f414b3b888c82d65 : q11EdgeS002G033082P00AtanP2 = N3.frac (108447740951119330019228384674157349674000625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G033082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082P00AtanP2_exact : (q11EdgeS002G033082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G033082P00AtanP2 := by
  have hBridge1 : q11EdgeS002G033082P00AtanP2 = N3.frac (108447740951119330019228384674157349674000625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f414b3b888c82d65
  have hBridge2 : q11EdgeS002G033082P00AtanP1 = N3.frac (10413824511250385480025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_eb72c1e8ca52f45d
  have hBridge3 : q11EdgeS002G033082P00AtanDown = N3.frac (102048148005) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (102048148005 : Int) * (102048148005 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10413824511250385480025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G033082P00AtanDown * q11EdgeS002G033082P00AtanDown) = N3.frac (10413824511250385480025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082P00AtanDown ^ 2) = (q11EdgeS002G033082P00AtanDown * q11EdgeS002G033082P00AtanDown) := pow_two q11EdgeS002G033082P00AtanDown
  have hBridge10 : (q11EdgeS002G033082P00AtanDown ^ 2) = N3.frac (10413824511250385480025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10413824511250385480025 : Int) * (10413824511250385480025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (108447740951119330019228384674157349674000625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G033082P00AtanP1 * (q11EdgeS002G033082P00AtanDown ^ 2)) = N3.frac (108447740951119330019228384674157349674000625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (108447740951119330019228384674157349674000625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (108447740951119330019228384674157349674000625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G033082P00AtanP1 * (q11EdgeS002G033082P00AtanDown ^ 2)) = q11EdgeS002G033082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082P00AtanDown ^ 2) 1 q11EdgeS002G033082P00AtanP1 q11EdgeS002G033082P00AtanP2 q11EdgeS002G033082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_419bd8c7efef6967 : q11EdgeS002G033082P00AtanP3 = N3.frac (1129355742906498671515811517134597447882649809264825798752775015625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G033082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082P00AtanP3_exact : (q11EdgeS002G033082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G033082P00AtanP3 := by
  have hBridge1 : q11EdgeS002G033082P00AtanP3 = N3.frac (1129355742906498671515811517134597447882649809264825798752775015625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_419bd8c7efef6967
  have hBridge2 : q11EdgeS002G033082P00AtanP2 = N3.frac (108447740951119330019228384674157349674000625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f414b3b888c82d65
  have hBridge3 : q11EdgeS002G033082P00AtanDown = N3.frac (102048148005) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (102048148005 : Int) * (102048148005 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10413824511250385480025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G033082P00AtanDown * q11EdgeS002G033082P00AtanDown) = N3.frac (10413824511250385480025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082P00AtanDown ^ 2) = (q11EdgeS002G033082P00AtanDown * q11EdgeS002G033082P00AtanDown) := pow_two q11EdgeS002G033082P00AtanDown
  have hBridge10 : (q11EdgeS002G033082P00AtanDown ^ 2) = N3.frac (10413824511250385480025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (108447740951119330019228384674157349674000625 : Int) * (10413824511250385480025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1129355742906498671515811517134597447882649809264825798752775015625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G033082P00AtanP2 * (q11EdgeS002G033082P00AtanDown ^ 2)) = N3.frac (1129355742906498671515811517134597447882649809264825798752775015625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1129355742906498671515811517134597447882649809264825798752775015625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1129355742906498671515811517134597447882649809264825798752775015625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G033082P00AtanP2 * (q11EdgeS002G033082P00AtanDown ^ 2)) = q11EdgeS002G033082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082P00AtanDown ^ 2) 2 q11EdgeS002G033082P00AtanP2 q11EdgeS002G033082P00AtanP3 q11EdgeS002G033082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_cd923e3634423383 : q11EdgeS002G033082P00AtanP4 = N3.frac (11760912517401084526426929659751878649973553329874754985558549786952750602963092500390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G033082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082P00AtanP4_exact : (q11EdgeS002G033082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G033082P00AtanP4 := by
  have hBridge1 : q11EdgeS002G033082P00AtanP4 = N3.frac (11760912517401084526426929659751878649973553329874754985558549786952750602963092500390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cd923e3634423383
  have hBridge2 : q11EdgeS002G033082P00AtanP3 = N3.frac (1129355742906498671515811517134597447882649809264825798752775015625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_419bd8c7efef6967
  have hBridge3 : q11EdgeS002G033082P00AtanDown = N3.frac (102048148005) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (102048148005 : Int) * (102048148005 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10413824511250385480025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G033082P00AtanDown * q11EdgeS002G033082P00AtanDown) = N3.frac (10413824511250385480025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082P00AtanDown ^ 2) = (q11EdgeS002G033082P00AtanDown * q11EdgeS002G033082P00AtanDown) := pow_two q11EdgeS002G033082P00AtanDown
  have hBridge10 : (q11EdgeS002G033082P00AtanDown ^ 2) = N3.frac (10413824511250385480025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1129355742906498671515811517134597447882649809264825798752775015625 : Int) * (10413824511250385480025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (11760912517401084526426929659751878649973553329874754985558549786952750602963092500390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G033082P00AtanP3 * (q11EdgeS002G033082P00AtanDown ^ 2)) = N3.frac (11760912517401084526426929659751878649973553329874754985558549786952750602963092500390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11760912517401084526426929659751878649973553329874754985558549786952750602963092500390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (11760912517401084526426929659751878649973553329874754985558549786952750602963092500390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G033082P00AtanP3 * (q11EdgeS002G033082P00AtanDown ^ 2)) = q11EdgeS002G033082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082P00AtanDown ^ 2) 3 q11EdgeS002G033082P00AtanP3 q11EdgeS002G033082P00AtanP4 q11EdgeS002G033082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b8fc8fb5f2e5de1d : q11EdgeS002G033082P00AtanP5 = N3.frac (122476079048382889785489089055802010644336063226584569132784704497170721659156107850645189802678159140634765625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G033082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082P00AtanP5_exact : (q11EdgeS002G033082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G033082P00AtanP5 := by
  have hBridge1 : q11EdgeS002G033082P00AtanP5 = N3.frac (122476079048382889785489089055802010644336063226584569132784704497170721659156107850645189802678159140634765625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b8fc8fb5f2e5de1d
  have hBridge2 : q11EdgeS002G033082P00AtanP4 = N3.frac (11760912517401084526426929659751878649973553329874754985558549786952750602963092500390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cd923e3634423383
  have hBridge3 : q11EdgeS002G033082P00AtanDown = N3.frac (102048148005) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (102048148005 : Int) * (102048148005 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10413824511250385480025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G033082P00AtanDown * q11EdgeS002G033082P00AtanDown) = N3.frac (10413824511250385480025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082P00AtanDown ^ 2) = (q11EdgeS002G033082P00AtanDown * q11EdgeS002G033082P00AtanDown) := pow_two q11EdgeS002G033082P00AtanDown
  have hBridge10 : (q11EdgeS002G033082P00AtanDown ^ 2) = N3.frac (10413824511250385480025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11760912517401084526426929659751878649973553329874754985558549786952750602963092500390625 : Int) * (10413824511250385480025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (122476079048382889785489089055802010644336063226584569132784704497170721659156107850645189802678159140634765625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G033082P00AtanP4 * (q11EdgeS002G033082P00AtanDown ^ 2)) = N3.frac (122476079048382889785489089055802010644336063226584569132784704497170721659156107850645189802678159140634765625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (122476079048382889785489089055802010644336063226584569132784704497170721659156107850645189802678159140634765625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (122476079048382889785489089055802010644336063226584569132784704497170721659156107850645189802678159140634765625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G033082P00AtanP4 * (q11EdgeS002G033082P00AtanDown ^ 2)) = q11EdgeS002G033082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082P00AtanDown ^ 2) 4 q11EdgeS002G033082P00AtanP4 q11EdgeS002G033082P00AtanP5 q11EdgeS002G033082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c1cd1cf54354bf70 : q11EdgeS002G033082P00AtanP6 = N3.frac (1275444394035889524405247002791309180053706758996794377587774497062098487566180330907411871231971533957801824271376411649218994140625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G033082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082P00AtanP6_exact : (q11EdgeS002G033082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G033082P00AtanP6 := by
  have hBridge1 : q11EdgeS002G033082P00AtanP6 = N3.frac (1275444394035889524405247002791309180053706758996794377587774497062098487566180330907411871231971533957801824271376411649218994140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c1cd1cf54354bf70
  have hBridge2 : q11EdgeS002G033082P00AtanP5 = N3.frac (122476079048382889785489089055802010644336063226584569132784704497170721659156107850645189802678159140634765625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b8fc8fb5f2e5de1d
  have hBridge3 : q11EdgeS002G033082P00AtanDown = N3.frac (102048148005) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (102048148005 : Int) * (102048148005 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10413824511250385480025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G033082P00AtanDown * q11EdgeS002G033082P00AtanDown) = N3.frac (10413824511250385480025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082P00AtanDown ^ 2) = (q11EdgeS002G033082P00AtanDown * q11EdgeS002G033082P00AtanDown) := pow_two q11EdgeS002G033082P00AtanDown
  have hBridge10 : (q11EdgeS002G033082P00AtanDown ^ 2) = N3.frac (10413824511250385480025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (122476079048382889785489089055802010644336063226584569132784704497170721659156107850645189802678159140634765625 : Int) * (10413824511250385480025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1275444394035889524405247002791309180053706758996794377587774497062098487566180330907411871231971533957801824271376411649218994140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G033082P00AtanP5 * (q11EdgeS002G033082P00AtanDown ^ 2)) = N3.frac (1275444394035889524405247002791309180053706758996794377587774497062098487566180330907411871231971533957801824271376411649218994140625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1275444394035889524405247002791309180053706758996794377587774497062098487566180330907411871231971533957801824271376411649218994140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1275444394035889524405247002791309180053706758996794377587774497062098487566180330907411871231971533957801824271376411649218994140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G033082P00AtanP5 * (q11EdgeS002G033082P00AtanDown ^ 2)) = q11EdgeS002G033082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082P00AtanDown ^ 2) 5 q11EdgeS002G033082P00AtanP5 q11EdgeS002G033082P00AtanP6 q11EdgeS002G033082P00AtanP5_exact hBridge19
def q11EdgeS002G033082P00AtanSeries : QI := ⟨((317976286691509330743229626231403595519226261074542898481277127458463757523653602198709864172090786831438969552026862630321037433085281261029257943745085674255 : Rat) / (1001 * 2 ^ 520)), ((317976286694654245179793321642010698044933092792366655944708173536120326516518831958745245752117920994763919047006781375547671943490145661816960355415295421681 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS002G033082P00AtanShifted : QI := ⟨((317976286691509330743229626231403595519226261074542898481277127458463757523653602198709864172090786831438969552026862630321037433085281261029257943745085674255 : Rat) / (1001 * 2 ^ 520)), ((317976286694654245179793321642010698044933092792366655944708173536120326516518831958745245752117920994763919047006781375547671943490145661816960355415295421681 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS002G033082P00AtanPositive : QI := ⟨((484372595514429938539595404827192940418901189692514925439888688406637504063543594705186801154472063594310675807232205923596191111335720193553986511376260424139962581911187423 : Rat) / (95462799072265625 * 2 ^ 520)), ((484372595514729860953778339736544666315493238191386246544858457685761305369302535837412524744987178229183270163362348971792727988935631430128693560425590243682558112020451361 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS002G033082P00AtanValue : QI := ⟨((406338047773 : Rat) / 274877906944), ((812676095547 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_aaf29e3526cc0018 : q11EdgeS002G033082P00AtanSeries.lo = N3.frac (317976286691509330743229626231403595519226261074542898481277127458463757523653602198709864172090786831438969552026862630321037433085281261029257943745085674255) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G033082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f3ff0995656c5638 : q11EdgeS002G033082P00AtanSeries.hi = N3.frac (317976286694654245179793321642010698044933092792366655944708173536120326516518831958745245752117920994763919047006781375547671943490145661816960355415295421681) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G033082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082P00AtanSeries_exact : atser q11EdgeS002G033082P00AtanRatio = q11EdgeS002G033082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G033082P00AtanRatio q11EdgeS002G033082P00AtanDown q11EdgeS002G033082P00AtanUp q11EdgeS002G033082P00AtanH0 q11EdgeS002G033082P00AtanP6 q11EdgeS002G033082P00AtanSeries
    q11EdgeS002G033082P00AtanDown_exact q11EdgeS002G033082P00AtanUp_exact q11EdgeS002G033082P00AtanH0_exact q11EdgeS002G033082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G033082P00AtanDown = N3.frac (102048148005) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G033082P00AtanUp = N3.frac (51024074003) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G033082P00AtanH0 = N3.frac (198265249330331101501769497528564418955550208901222145776870094950067458050440195056915303597591563085201833064732817284977) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4df07f3292cdffb6
  have hBridge7 : q11EdgeS002G033082P00AtanP6 = N3.frac (1275444394035889524405247002791309180053706758996794377587774497062098487566180330907411871231971533957801824271376411649218994140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c1cd1cf54354bf70
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (102048148005 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 102048148005 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G033082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (102048148005 : Int) * (198265249330331101501769497528564418955550208901222145776870094950067458050440195056915303597591563085201833064732817284977 : Int) * (((77 * 2 ^ 440 : Nat) : Int) : Int) = (20232601507909855381707251453189423540752815234160585957621725155122887043865449780569162300276532791257971085887157284077955159020885 : Int) * 1099511627776 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G033082P00AtanDown * q11EdgeS002G033082P00AtanH0) = N3.frac (20232601507909855381707251453189423540752815234160585957621725155122887043865449780569162300276532791257971085887157284077955159020885) (((77 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (102048148005 : Int) * (1275444394035889524405247002791309180053706758996794377587774497062098487566180330907411871231971533957801824271376411649218994140625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (130156738294721993468335705739430167333835861190973737964629066754757464135040222640959442586974232785272643987704421341045306056719727783203125 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G033082P00AtanDown * q11EdgeS002G033082P00AtanP6) = N3.frac (130156738294721993468335705739430167333835861190973737964629066754757464135040222640959442586974232785272643987704421341045306056719727783203125) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (130156738294721993468335705739430167333835861190973737964629066754757464135040222640959442586974232785272643987704421341045306056719727783203125 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (130156738294721993468335705739430167333835861190973737964629066754757464135040222640959442586974232785272643987704421341045306056719727783203125 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G033082P00AtanDown * q11EdgeS002G033082P00AtanP6) / (13 : Rat)) = N3.frac (130156738294721993468335705739430167333835861190973737964629066754757464135040222640959442586974232785272643987704421341045306056719727783203125) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : ((20232601507909855381707251453189423540752815234160585957621725155122887043865449780569162300276532791257971085887157284077955159020885 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (130156738294721993468335705739430167333835861190973737964629066754757464135040222640959442586974232785272643987704421341045306056719727783203125 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (317976286691509330743229626231403595519226261074542898481277127458463757523653602198709864172090786831438969552026862630321037433085281261029257943745085674255 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G033082P00AtanDown * q11EdgeS002G033082P00AtanH0) - ((q11EdgeS002G033082P00AtanDown * q11EdgeS002G033082P00AtanP6) / (13 : Rat))) = N3.frac (317976286691509330743229626231403595519226261074542898481277127458463757523653602198709864172090786831438969552026862630321037433085281261029257943745085674255) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt37 : ((20232601507909855381707251453189423540752815234160585957621725155122887043865449780569162300276532791257971085887157284077955159020885 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (130156738294721993468335705739430167333835861190973737964629066754757464135040222640959442586974232785272643987704421341045306056719727783203125 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (317976286691529374880927013418397719217910133320312309203900537414110310399933834848186660366377494585597363583875794617495143913971802238161992781823698955505 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G033082P00AtanDown * q11EdgeS002G033082P00AtanH0) + ((q11EdgeS002G033082P00AtanDown * q11EdgeS002G033082P00AtanP6) / (13 : Rat))) = N3.frac (317976286691529374880927013418397719217910133320312309203900537414110310399933834848186660366377494585597363583875794617495143913971802238161992781823698955505) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((51024074003 : Int) * 1099511627776 - (102048148005 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G033082P00AtanUp - q11EdgeS002G033082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt47 : ((317976286691529374880927013418397719217910133320312309203900537414110310399933834848186660366377494585597363583875794617495143913971802238161992781823698955505 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 520 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (317976286694654245179793321642010698044933092792366655944708173536120326516518831958745245752117920994763919047006781375547671943490145661816960355415295421681 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G033082P00AtanDown * q11EdgeS002G033082P00AtanH0) + ((q11EdgeS002G033082P00AtanDown * q11EdgeS002G033082P00AtanP6) / (13 : Rat))) + (q11EdgeS002G033082P00AtanUp - q11EdgeS002G033082P00AtanDown)) = N3.frac (317976286694654245179793321642010698044933092792366655944708173536120326516518831958745245752117920994763919047006781375547671943490145661816960355415295421681) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G033082P00AtanSeries.lo = N3.frac (317976286691509330743229626231403595519226261074542898481277127458463757523653602198709864172090786831438969552026862630321037433085281261029257943745085674255) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aaf29e3526cc0018
  have hBridge52 : q11EdgeS002G033082P00AtanSeries.hi = N3.frac (317976286694654245179793321642010698044933092792366655944708173536120326516518831958745245752117920994763919047006781375547671943490145661816960355415295421681) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f3ff0995656c5638
  have hInt53 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt54 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (317976286691509330743229626231403595519226261074542898481277127458463757523653602198709864172090786831438969552026862630321037433085281261029257943745085674255 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (317976286691509330743229626231403595519226261074542898481277127458463757523653602198709864172090786831438969552026862630321037433085281261029257943745085674255 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G033082P00AtanDown * q11EdgeS002G033082P00AtanH0) - ((q11EdgeS002G033082P00AtanDown * q11EdgeS002G033082P00AtanP6) / (13 : Rat))) = q11EdgeS002G033082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt58 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (317976286694654245179793321642010698044933092792366655944708173536120326516518831958745245752117920994763919047006781375547671943490145661816960355415295421681 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (317976286694654245179793321642010698044933092792366655944708173536120326516518831958745245752117920994763919047006781375547671943490145661816960355415295421681 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G033082P00AtanDown * q11EdgeS002G033082P00AtanH0) + ((q11EdgeS002G033082P00AtanDown * q11EdgeS002G033082P00AtanP6) / (13 : Rat))) + (q11EdgeS002G033082P00AtanUp - q11EdgeS002G033082P00AtanDown)) = q11EdgeS002G033082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_2621f16b4f83ee84 : q11EdgeS002G033082P00AtanShifted.lo = N3.frac (317976286691509330743229626231403595519226261074542898481277127458463757523653602198709864172090786831438969552026862630321037433085281261029257943745085674255) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G033082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5a810a25dbfc73d7 : q11EdgeS002G033082P00AtanShifted.hi = N3.frac (317976286694654245179793321642010698044933092792366655944708173536120326516518831958745245752117920994763919047006781375547671943490145661816960355415295421681) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G033082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082P00AtanShifted_exact : atanS q11EdgeS002G033082P00AtanReduced = q11EdgeS002G033082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G033082P00AtanReduced q11EdgeS002G033082P00AtanRatio q11EdgeS002G033082P00AtanIndex q11EdgeS002G033082P00AtanSeries q11EdgeS002G033082P00AtanShifted
    q11EdgeS002G033082P00AtanIndex_exact q11EdgeS002G033082P00AtanRatio_exact q11EdgeS002G033082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G033082P00AtanSeries.lo = N3.frac (317976286691509330743229626231403595519226261074542898481277127458463757523653602198709864172090786831438969552026862630321037433085281261029257943745085674255) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aaf29e3526cc0018
  have hBridge5 : q11EdgeS002G033082P00AtanSeries.hi = N3.frac (317976286694654245179793321642010698044933092792366655944708173536120326516518831958745245752117920994763919047006781375547671943490145661816960355415295421681) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f3ff0995656c5638
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt8 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt9 : ((0 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (317976286691509330743229626231403595519226261074542898481277127458463757523653602198709864172090786831438969552026862630321037433085281261029257943745085674255 : Int) * 1) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (317976286691509330743229626231403595519226261074542898481277127458463757523653602198709864172090786831438969552026862630321037433085281261029257943745085674255 : Int) * 1 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G033082P00AtanSeries.lo) = N3.frac (317976286691509330743229626231403595519226261074542898481277127458463757523653602198709864172090786831438969552026862630321037433085281261029257943745085674255) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt13 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt14 : ((0 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (317976286694654245179793321642010698044933092792366655944708173536120326516518831958745245752117920994763919047006781375547671943490145661816960355415295421681 : Int) * 1) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (317976286694654245179793321642010698044933092792366655944708173536120326516518831958745245752117920994763919047006781375547671943490145661816960355415295421681 : Int) * 1 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G033082P00AtanSeries.hi) = N3.frac (317976286694654245179793321642010698044933092792366655944708173536120326516518831958745245752117920994763919047006781375547671943490145661816960355415295421681) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G033082P00AtanShifted.lo = N3.frac (317976286691509330743229626231403595519226261074542898481277127458463757523653602198709864172090786831438969552026862630321037433085281261029257943745085674255) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2621f16b4f83ee84
  have hBridge17 : q11EdgeS002G033082P00AtanShifted.hi = N3.frac (317976286694654245179793321642010698044933092792366655944708173536120326516518831958745245752117920994763919047006781375547671943490145661816960355415295421681) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5a810a25dbfc73d7
  have hInt18 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt19 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt20 : (317976286691509330743229626231403595519226261074542898481277127458463757523653602198709864172090786831438969552026862630321037433085281261029257943745085674255 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (317976286691509330743229626231403595519226261074542898481277127458463757523653602198709864172090786831438969552026862630321037433085281261029257943745085674255 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G033082P00AtanSeries.lo) = q11EdgeS002G033082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt23 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt24 : (317976286694654245179793321642010698044933092792366655944708173536120326516518831958745245752117920994763919047006781375547671943490145661816960355415295421681 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (317976286694654245179793321642010698044933092792366655944708173536120326516518831958745245752117920994763919047006781375547671943490145661816960355415295421681 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G033082P00AtanSeries.hi) = q11EdgeS002G033082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G033082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_90b5117c3b9ef5d8 : q11EdgeS002G033082P00AtanPositive.lo = N3.frac (484372595514429938539595404827192940418901189692514925439888688406637504063543594705186801154472063594310675807232205923596191111335720193553986511376260424139962581911187423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G033082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_54f0f7e5fcfca88f : q11EdgeS002G033082P00AtanPositive.hi = N3.frac (484372595514729860953778339736544666315493238191386246544858457685761305369302535837412524744987178229183270163362348971792727988935631430128693560425590243682558112020451361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G033082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082P00AtanPositive_exact : atanP q11EdgeS002G033082P00AtanMagnitude = q11EdgeS002G033082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G033082P00AtanMagnitude q11EdgeS002G033082P00AtanReduced q11EdgeS002G033082P00AtanShifted q11EdgeS002G033082P00AtanPositive
    q11EdgeS002G033082P00AtanReduced_exact q11EdgeS002G033082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G033082P00AtanMagnitude = N3.frac (13690641894893967) (1270659277343750) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1270659277343750 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1270659277343749 rfl
  have hInt7 : (1 : Int) * 1270659277343750 < (13690641894893967 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12419982617550216 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G033082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G033082P00AtanShifted.lo = N3.frac (317976286691509330743229626231403595519226261074542898481277127458463757523653602198709864172090786831438969552026862630321037433085281261029257943745085674255) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2621f16b4f83ee84
  have hBridge24 : q11EdgeS002G033082P00AtanShifted.hi = N3.frac (317976286694654245179793321642010698044933092792366655944708173536120326516518831958745245752117920994763919047006781375547671943490145661816960355415295421681) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5a810a25dbfc73d7
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) - (317976286694654245179793321642010698044933092792366655944708173536120326516518831958745245752117920994763919047006781375547671943490145661816960355415295421681 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (484372595514429938539595404827192940418901189692514925439888688406637504063543594705186801154472063594310675807232205923596191111335720193553986511376260424139962581911187423 : Int) * 100000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G033082P00AtanShifted.hi) = N3.frac (484372595514429938539595404827192940418901189692514925439888688406637504063543594705186801154472063594310675807232205923596191111335720193553986511376260424139962581911187423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) - (317976286691509330743229626231403595519226261074542898481277127458463757523653602198709864172090786831438969552026862630321037433085281261029257943745085674255 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (484372595514729860953778339736544666315493238191386246544858457685761305369302535837412524744987178229183270163362348971792727988935631430128693560425590243682558112020451361 : Int) * 200000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G033082P00AtanShifted.lo) = N3.frac (484372595514729860953778339736544666315493238191386246544858457685761305369302535837412524744987178229183270163362348971792727988935631430128693560425590243682558112020451361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G033082P00AtanPositive.lo = N3.frac (484372595514429938539595404827192940418901189692514925439888688406637504063543594705186801154472063594310675807232205923596191111335720193553986511376260424139962581911187423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_90b5117c3b9ef5d8
  have hBridge46 : q11EdgeS002G033082P00AtanPositive.hi = N3.frac (484372595514729860953778339736544666315493238191386246544858457685761305369302535837412524744987178229183270163362348971792727988935631430128693560425590243682558112020451361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_54f0f7e5fcfca88f
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (484372595514429938539595404827192940418901189692514925439888688406637504063543594705186801154472063594310675807232205923596191111335720193553986511376260424139962581911187423 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (484372595514429938539595404827192940418901189692514925439888688406637504063543594705186801154472063594310675807232205923596191111335720193553986511376260424139962581911187423 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G033082P00AtanShifted.hi) = q11EdgeS002G033082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (484372595514729860953778339736544666315493238191386246544858457685761305369302535837412524744987178229183270163362348971792727988935631430128693560425590243682558112020451361 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (484372595514729860953778339736544666315493238191386246544858457685761305369302535837412524744987178229183270163362348971792727988935631430128693560425590243682558112020451361 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G033082P00AtanShifted.lo) = q11EdgeS002G033082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G033082P00AtanValue_exact : atanI q11EdgeS002G033082P00AtanArgument = q11EdgeS002G033082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G033082P00AtanArgument q11EdgeS002G033082P00AtanMagnitude q11EdgeS002G033082P00AtanPositive q11EdgeS002G033082P00AtanValue
    q11EdgeS002G033082P00AtanMagnitude_exact q11EdgeS002G033082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G033082P00AtanArgument = N3.frac (13690641894893967) (1270659277343750) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1270659277343750 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1270659277343749 rfl
  have hInt7 : (0 : Int) * 1270659277343750 ≤ (13690641894893967 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13690641894893967 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G033082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G033082P00AtanPositive.lo = N3.frac (484372595514429938539595404827192940418901189692514925439888688406637504063543594705186801154472063594310675807232205923596191111335720193553986511376260424139962581911187423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_90b5117c3b9ef5d8
  have hBridge10 : q11EdgeS002G033082P00AtanPositive.hi = N3.frac (484372595514729860953778339736544666315493238191386246544858457685761305369302535837412524744987178229183270163362348971792727988935631430128693560425590243682558112020451361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_54f0f7e5fcfca88f
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1625352191092 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (484372595514429938539595404827192940418901189692514925439888688406637504063543594705186801154472063594310675807232205923596191111335720193553986511376260424139962581911187423 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 75698537976245309670991817138432498024833245411191929975634710595597381998998996624274881342284722521145918412371773501658641669667143714903949399855364088901416527748661248 rfl
  have hInt13 : (484372595514429938539595404827192940418901189692514925439888688406637504063543594705186801154472063594310675807232205923596191111335720193553986511376260424139962581911187423 : Int) * 1099511627776 < ((1625352191092 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 251967861874158491517328471514010177112052623397718855451642755350825611021108926319540454899538283609657838668796989606364005710575984129734236211841173511098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS002G033082P00AtanPositive.lo) = N3.frac (1625352191092) 1099511627776 := root129_rdn_cert (1625352191092 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1625352191094 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (484372595514729860953778339736544666315493238191386246544858457685761305369302535837412524744987178229183270163362348971792727988935631430128693560425590243682558112020451361 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 77800319950627939705042673962886118900290943491175127908926113368982036338556868547176511620467831271146388353507693849526870088793190000835866995334373567319828135344603135 rfl
  have hInt17 : (484372595514729860953778339736544666315493238191386246544858457685761305369302535837412524744987178229183270163362348971792727988935631430128693560425590243682558112020451361 : Int) * 1099511627776 ≤ (1625352191094 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 249866079899775861483277614689556556236594925317735657518351352577440956681551054396638824621355174859657368727661069258495777291449937843802318616362164032680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS002G033082P00AtanPositive.hi) = N3.frac (1625352191094) 1099511627776 := root129_rup_cert (1625352191094 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G033082P00AtanValue.lo = N3.frac (406338047773) (274877906944) := rfl
  have hBridge20 : q11EdgeS002G033082P00AtanValue.hi = N3.frac (812676095547) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1625352191092 : Int) * 274877906944 = (406338047773 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G033082P00AtanPositive.lo) = q11EdgeS002G033082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1625352191094 : Int) * 549755813888 = (812676095547 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G033082P00AtanPositive.hi) = q11EdgeS002G033082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G033082P00 : EV := ⟨⟨((-14549877909 : Rat) / 68719476736), ((-232798046541 : Rat) / 1099511627776)⟩, ⟨((1679451936535 : Rat) / 2199023255552), ((1679451936537 : Rat) / 2199023255552)⟩, ⟨((406338047773 : Rat) / 274877906944), ((812676095547 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G033082P00AtU_exact : edge q11EdgeS002G033082P00U q11EdgeS002G033082Y = q11EdgeS002G033082P00 := by
  refine q11Edge082_exact q11EdgeS002G033082P00U q11EdgeS002G033082Y q11EdgeS002G033082P00LogArgument q11EdgeS002G033082P00AtanArgument q11EdgeS002G033082P00LogValue q11EdgeS002G033082P00AtanValue q11EdgeS002G033082P00
    q11EdgeS002G033082P00LogArgument_exact q11EdgeS002G033082P00AtanArgument_exact q11EdgeS002G033082P00LogValue_exact q11EdgeS002G033082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G033082P00U = N3.frac (41071925684681901) (19218764272370000) := rfl
  have hBridge5 : q11EdgeS002G033082Y = N3.frac (3049582265625) (15375011417896) := rfl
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
  have hInt17 : 0 < (19218764272370000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19218764272369999 rfl
  have hInt18 : (0 : Int) * 19218764272370000 ≤ (41071925684681901 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41071925684681901 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G033082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15375011417896 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15375011417895 rfl
  have hInt22 : (0 : Int) * 15375011417896 ≤ (3049582265625 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3049582265625 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G033082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G033082P00LogValue.lo = N3.frac (1679451936535) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G033082P00LogValue.hi = N3.frac (1679451936537) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1679451936535 : Int) * (2199023255552 : Int) = (1679451936535 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082P00LogValue.lo) = N3.frac (1679451936535) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1679451936537 : Int) * (2199023255552 : Int) = (1679451936537 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082P00LogValue.hi) = N3.frac (1679451936537) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G033082P00AtanValue.lo = N3.frac (406338047773) (274877906944) := rfl
  have hBridge37 : q11EdgeS002G033082P00AtanValue.hi = N3.frac (812676095547) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1679451936535 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-519571319017 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082P00LogValue.lo) - (1 : Rat)) = N3.frac (-519571319017) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (42262509577913541842698240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (41071925684681901 : Int) * (-519571319017 : Int) * (42262509577913541842698240000 : Int) = (-21339794602558376134637011317 : Int) * 19218764272370000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G033082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082P00LogValue.lo) - (1 : Rat))) = N3.frac (-21339794602558376134637011317) (42262509577913541842698240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15375011417896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4226250957791354184269824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (3049582265625 : Int) * (406338047773 : Int) * (4226250957791354184269824 : Int) = (1239161304337224825703125 : Int) * 15375011417896 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS002G033082Y * q11EdgeS002G033082P00AtanValue.lo) = N3.frac (1239161304337224825703125) (4226250957791354184269824) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (42262509577913541842698240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4226250957791354184269824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (42262509577913541842698240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-21339794602558376134637011317 : Int) * 4226250957791354184269824 + (1239161304337224825703125 : Int) * 42262509577913541842698240000) * (42262509577913541842698240000 : Int) = (-8948181559186127877605761317 : Int) * 42262509577913541842698240000 * 4226250957791354184269824 := rfl
  have hBridge57 : ((q11EdgeS002G033082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G033082Y * q11EdgeS002G033082P00AtanValue.lo)) = N3.frac (-8948181559186127877605761317) (42262509577913541842698240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1679451936537 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-519571319015 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082P00LogValue.hi) - (1 : Rat)) = N3.frac (-519571319015) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (8452501915582708368539648000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (41071925684681901 : Int) * (-519571319015 : Int) * (8452501915582708368539648000 : Int) = (-4267958920495246456653529503 : Int) * 19218764272370000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G033082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082P00LogValue.hi) - (1 : Rat))) = N3.frac (-4267958920495246456653529503) (8452501915582708368539648000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15375011417896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8452501915582708368539648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (3049582265625 : Int) * (812676095547 : Int) * (8452501915582708368539648 : Int) = (2478322608677499233671875 : Int) * 15375011417896 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G033082Y * q11EdgeS002G033082P00AtanValue.hi) = N3.frac (2478322608677499233671875) (8452501915582708368539648) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (8452501915582708368539648000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8452501915582708368539648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (650192455044823720656896000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-4267958920495246456653529503 : Int) * 8452501915582708368539648 + (2478322608677499233671875 : Int) * 8452501915582708368539648000) * (650192455044823720656896000 : Int) = (-137664331678288247921665731 : Int) * 8452501915582708368539648000 * 8452501915582708368539648 := rfl
  have hBridge77 : ((q11EdgeS002G033082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G033082Y * q11EdgeS002G033082P00AtanValue.hi)) = N3.frac (-137664331678288247921665731) (650192455044823720656896000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (42262509577913541842698240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-232798046544 : Int) * 42262509577913541842698240000 ≤ (-8948181559186127877605761317 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9437359839553678816479019008 rfl
  have hInt80 : (-8948181559186127877605761317 : Int) * 1099511627776 < ((-232798046544 : Int)+1) * 42262509577913541842698240000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32825149738359863026219220991 rfl
  have hBridge81 : (rdn ((q11EdgeS002G033082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G033082Y * q11EdgeS002G033082P00AtanValue.lo))) = N3.frac (-232798046544) 1099511627776 := root129_rdn_cert (-232798046544 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (650192455044823720656896000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-232798046541 : Int)-1) * 650192455044823720656896000 < (-137664331678288247921665731 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 492241787987944992086687743 rfl
  have hInt84 : (-137664331678288247921665731 : Int) * 1099511627776 ≤ (-232798046541 : Int) * 650192455044823720656896000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 157950667056878728570208256 rfl
  have hBridge85 : (rup ((q11EdgeS002G033082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G033082Y * q11EdgeS002G033082P00AtanValue.hi))) = N3.frac (-232798046541) 1099511627776 := root129_rup_cert (-232798046541 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G033082P00.g.lo = N3.frac (-14549877909) (68719476736) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-232798046544 : Int) * 68719476736 = (-14549877909 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G033082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G033082Y * q11EdgeS002G033082P00AtanValue.lo))) = q11EdgeS002G033082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G033082P00.g.hi = N3.frac (-232798046541) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-232798046541 : Int) * 1099511627776 = (-232798046541 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G033082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G033082Y * q11EdgeS002G033082P00AtanValue.hi))) = q11EdgeS002G033082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G033082P00.l.lo = N3.frac (1679451936535) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1679451936535 : Int) * 2199023255552 = (1679451936535 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082P00LogValue.lo) = q11EdgeS002G033082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G033082P00.l.hi = N3.frac (1679451936537) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1679451936537 : Int) * 2199023255552 = (1679451936537 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082P00LogValue.hi) = q11EdgeS002G033082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G033082P00.a.lo = N3.frac (406338047773) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (406338047773 : Int) * 274877906944 = (406338047773 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS002G033082P00AtanValue.lo = q11EdgeS002G033082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G033082P00.a.hi = N3.frac (812676095547) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (812676095547 : Int) * 549755813888 = (812676095547 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G033082P00AtanValue.hi = q11EdgeS002G033082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G033082P00_exact : edge (q11EdgeS002G033082X - pinnedEdge 0) q11EdgeS002G033082Y = q11EdgeS002G033082P00 := by
  rw [q11EdgeS002G033082P00U_exact]
  exact q11EdgeS002G033082P00AtU_exact

end Li2Lean.P0.Q11Data
end
