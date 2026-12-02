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
def q11EdgeS004G028082P03U : Rat := ((2003031482388481698399 : Rat) / 1538594578962226911250)
def q11EdgeS004G028082P03LogArgument : Rat := ((5903908658859166149906626274626971599163201 : Rat) / 2367273278411952301835755033733715376562500)
def q11EdgeS004G028082P03AtanArgument : Rat := ((2003031482388481698399 : Rat) / 1375417587287500000000)
theorem q11EdgeS004G028082P03U_exact : q11EdgeS004G028082X - pinnedEdge 3 = q11EdgeS004G028082P03U := by
  have hBridge1 : q11EdgeS004G028082X = N3.frac (11858612376959494071721) (6154378315848907645000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (6154378315848907645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1538594578962226911250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11858612376959494071721 : Int) * 32 - (20 : Int) * 6154378315848907645000) * (1538594578962226911250 : Int) = (2003031482388481698399 : Int) * 6154378315848907645000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G028082X - pinnedEdge 3) = N3.frac (2003031482388481698399) (1538594578962226911250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G028082P03U = N3.frac (2003031482388481698399) (1538594578962226911250) := rfl
  have hInt9 : (1538594578962226911250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1538594578962226911250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2003031482388481698399 : Int) * 1538594578962226911250 = (2003031482388481698399 : Int) * 1538594578962226911250 := rfl
  have hBridge12 : (q11EdgeS004G028082X - pinnedEdge 3) = q11EdgeS004G028082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G028082P03LogArgument_exact : q11EdgeS004G028082P03U ^ 2 + q11EdgeS004G028082Y ^ 2 = q11EdgeS004G028082P03LogArgument := by
  have hBridge1 : q11EdgeS004G028082P03U = N3.frac (2003031482388481698399) (1538594578962226911250) := rfl
  have hInt2 : (1538594578962226911250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1538594578962226911250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2367273278411952301835755033733715376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2003031482388481698399 : Int) * (2003031482388481698399 : Int) * (2367273278411952301835755033733715376562500 : Int) = (4012135119439398468298970024626971599163201 : Int) * 1538594578962226911250 * 1538594578962226911250 := rfl
  have hBridge6 : (q11EdgeS004G028082P03U * q11EdgeS004G028082P03U) = N3.frac (4012135119439398468298970024626971599163201) (2367273278411952301835755033733715376562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P03U ^ 2) = (q11EdgeS004G028082P03U * q11EdgeS004G028082P03U) := pow_two q11EdgeS004G028082P03U
  have hBridge8 : (q11EdgeS004G028082P03U ^ 2) = N3.frac (4012135119439398468298970024626971599163201) (2367273278411952301835755033733715376562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082Y = N3.frac (1100334069830000000) (1230875663169781529) := rfl
  have hInt10 : (1230875663169781529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1230875663169781529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1515054898183649473174883221589577841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1100334069830000000 : Int) * (1100334069830000000 : Int) * (1515054898183649473174883221589577841 : Int) = (1210735065228651316228900000000000000 : Int) * 1230875663169781529 * 1230875663169781529 := rfl
  have hBridge14 : (q11EdgeS004G028082Y * q11EdgeS004G028082Y) = N3.frac (1210735065228651316228900000000000000) (1515054898183649473174883221589577841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G028082Y ^ 2) = (q11EdgeS004G028082Y * q11EdgeS004G028082Y) := pow_two q11EdgeS004G028082Y
  have hBridge16 : (q11EdgeS004G028082Y ^ 2) = N3.frac (1210735065228651316228900000000000000) (1515054898183649473174883221589577841) := hBridge15.trans hBridge14
  have hInt17 : (2367273278411952301835755033733715376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1515054898183649473174883221589577841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2367273278411952301835755033733715376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((4012135119439398468298970024626971599163201 : Int) * 1515054898183649473174883221589577841 + (1210735065228651316228900000000000000 : Int) * 2367273278411952301835755033733715376562500) * (2367273278411952301835755033733715376562500 : Int) = (5903908658859166149906626274626971599163201 : Int) * 2367273278411952301835755033733715376562500 * 1515054898183649473174883221589577841 := rfl
  have hBridge21 : ((q11EdgeS004G028082P03U ^ 2) + (q11EdgeS004G028082Y ^ 2)) = N3.frac (5903908658859166149906626274626971599163201) (2367273278411952301835755033733715376562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G028082P03LogArgument = N3.frac (5903908658859166149906626274626971599163201) (2367273278411952301835755033733715376562500) := rfl
  have hInt23 : (2367273278411952301835755033733715376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2367273278411952301835755033733715376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5903908658859166149906626274626971599163201 : Int) * 2367273278411952301835755033733715376562500 = (5903908658859166149906626274626971599163201 : Int) * 2367273278411952301835755033733715376562500 := rfl
  have hBridge26 : ((q11EdgeS004G028082P03U ^ 2) + (q11EdgeS004G028082Y ^ 2)) = q11EdgeS004G028082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G028082P03AtanArgument_exact : q11EdgeS004G028082P03U / q11EdgeS004G028082Y = q11EdgeS004G028082P03AtanArgument := by
  have hBridge1 : q11EdgeS004G028082P03U = N3.frac (2003031482388481698399) (1538594578962226911250) := rfl
  have hBridge2 : q11EdgeS004G028082Y = N3.frac (1100334069830000000) (1230875663169781529) := rfl
  have hInt3 : (1538594578962226911250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1230875663169781529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1375417587287500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1100334069830000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2003031482388481698399 : Int) * 1230875663169781529 * (1375417587287500000000 : Int) = (2003031482388481698399 : Int) * 1538594578962226911250 * (1100334069830000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G028082P03U / q11EdgeS004G028082Y) = N3.frac (2003031482388481698399) (1375417587287500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G028082P03AtanArgument = N3.frac (2003031482388481698399) (1375417587287500000000) := rfl
  have hInt10 : (1375417587287500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1375417587287500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2003031482388481698399 : Int) * 1375417587287500000000 = (2003031482388481698399 : Int) * 1375417587287500000000 := rfl
  have hBridge13 : (q11EdgeS004G028082P03U / q11EdgeS004G028082Y) = q11EdgeS004G028082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G028082P03LogK : Int := 1
def q11EdgeS004G028082P03LogDown : Rat := ((171384316899 : Rat) / 137438953472)
def q11EdgeS004G028082P03LogUp : Rat := ((1371074535193 : Rat) / 1099511627776)
def q11EdgeS004G028082P03LogY : Rat := ((33945363427 : Rat) / 308823270371)
theorem q11EdgeS004G028082P03LogK_exact : logRed q11EdgeS004G028082P03LogArgument = q11EdgeS004G028082P03LogK := by
  have hBridge1 : q11EdgeS004G028082P03LogArgument = N3.frac (5903908658859166149906626274626971599163201) (2367273278411952301835755033733715376562500) := rfl
  have hInt2 : (2367273278411952301835755033733715376562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-167743280081158213406745301339199696985699 : Int) * 5903908658859166149906626274626971599163201 + (418346716776587284224135539753228002543417 : Int) * 2367273278411952301835755033733715376562500 = 1 := rfl
  have hBridge4 : q11EdgeS004G028082P03LogArgument.num = (5903908658859166149906626274626971599163201 : Int) ∧ q11EdgeS004G028082P03LogArgument.den = (2367273278411952301835755033733715376562500 : Nat) := N3.canonical hInt2 (-167743280081158213406745301339199696985699) (418346716776587284224135539753228002543417) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 5903908658859166149906626274626971599163201 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (5903908658859166149906626274626971599163201 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 5903908658859166149906626274626971599163201 = 142 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 2367273278411952301835755033733715376562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (2367273278411952301835755033733715376562500 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 2367273278411952301835755033733715376562500 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (2367273278411952301835755033733715376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (9469093113647809207343020134934861506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5903908658859166149906626274626971599163201 : Int) * 1 * (9469093113647809207343020134934861506250000 : Int) = (5903908658859166149906626274626971599163201 : Int) * 2367273278411952301835755033733715376562500 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G028082P03LogArgument / pow2z (2 : Int)) = N3.frac (5903908658859166149906626274626971599163201) (9469093113647809207343020134934861506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (9469093113647809207343020134934861506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9469093113647809207343020134934861506249999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (5903908658859166149906626274626971599163201 : Int) * 3 ≤ (4 : Int) * 9469093113647809207343020134934861506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20164646478013738379652201715858531227510397 rfl
  have hBridge42 : (q11EdgeS004G028082P03LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (9469093113647809207343020134934861506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9469093113647809207343020134934861506249999 rfl
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : (5903908658859166149906626274626971599163201 : Int) * 3 < (2 : Int) * 9469093113647809207343020134934861506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1226460250718119964966161445988808215010396 rfl
  have hBridge46 : (q11EdgeS004G028082P03LogArgument / pow2z (2 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (142 : Int) - 140 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G028082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G028082P03LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 5903908658859166149906626274626971599163201 : Int) - (Nat.log2 2367273278411952301835755033733715376562500 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS004G028082P03LogArgument 2 he hBridge42 hBridge46
theorem q11EdgeS004G028082P03LogDown_exact : rdn (q11EdgeS004G028082P03LogArgument / pow2z q11EdgeS004G028082P03LogK) = q11EdgeS004G028082P03LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G028082P03LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G028082P03LogK]
  have hBridge8 : pow2z q11EdgeS004G028082P03LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082P03LogArgument = N3.frac (5903908658859166149906626274626971599163201) (2367273278411952301835755033733715376562500) := rfl
  have hInt10 : (2367273278411952301835755033733715376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4734546556823904603671510067467430753125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5903908658859166149906626274626971599163201 : Int) * 1 * (4734546556823904603671510067467430753125000 : Int) = (5903908658859166149906626274626971599163201 : Int) * 2367273278411952301835755033733715376562500 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G028082P03LogArgument / pow2z q11EdgeS004G028082P03LogK) = N3.frac (5903908658859166149906626274626971599163201) (4734546556823904603671510067467430753125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (4734546556823904603671510067467430753125000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1371074535192 : Int) * 4734546556823904603671510067467430753125000 ≤ (5903908658859166149906626274626971599163201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 843836348408843217936169749947054513670976 rfl
  have hInt18 : (5903908658859166149906626274626971599163201 : Int) * 1099511627776 < ((1371074535192 : Int)+1) * 4734546556823904603671510067467430753125000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3890710208415061385735340317520376239454023 rfl
  have hBridge19 : (rdn (q11EdgeS004G028082P03LogArgument / pow2z q11EdgeS004G028082P03LogK)) = N3.frac (1371074535192) 1099511627776 := root129_rdn_cert (1371074535192 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G028082P03LogDown = N3.frac (171384316899) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1371074535192 : Int) * 137438953472 = (171384316899 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G028082P03LogArgument / pow2z q11EdgeS004G028082P03LogK)) = q11EdgeS004G028082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G028082P03LogUp_exact : rup (q11EdgeS004G028082P03LogArgument / pow2z q11EdgeS004G028082P03LogK) = q11EdgeS004G028082P03LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G028082P03LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G028082P03LogK]
  have hBridge8 : pow2z q11EdgeS004G028082P03LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082P03LogArgument = N3.frac (5903908658859166149906626274626971599163201) (2367273278411952301835755033733715376562500) := rfl
  have hInt10 : (2367273278411952301835755033733715376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4734546556823904603671510067467430753125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5903908658859166149906626274626971599163201 : Int) * 1 * (4734546556823904603671510067467430753125000 : Int) = (5903908658859166149906626274626971599163201 : Int) * 2367273278411952301835755033733715376562500 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G028082P03LogArgument / pow2z q11EdgeS004G028082P03LogK) = N3.frac (5903908658859166149906626274626971599163201) (4734546556823904603671510067467430753125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (4734546556823904603671510067467430753125000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1371074535193 : Int)-1) * 4734546556823904603671510067467430753125000 < (5903908658859166149906626274626971599163201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 843836348408843217936169749947054513670975 rfl
  have hInt18 : (5903908658859166149906626274626971599163201 : Int) * 1099511627776 ≤ (1371074535193 : Int) * 4734546556823904603671510067467430753125000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3890710208415061385735340317520376239454024 rfl
  have hBridge19 : (rup (q11EdgeS004G028082P03LogArgument / pow2z q11EdgeS004G028082P03LogK)) = N3.frac (1371074535193) 1099511627776 := root129_rup_cert (1371074535193 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G028082P03LogUp = N3.frac (1371074535193) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1371074535193 : Int) * 1099511627776 = (1371074535193 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G028082P03LogArgument / pow2z q11EdgeS004G028082P03LogK)) = q11EdgeS004G028082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G028082P03LogY_exact : logCoordinate q11EdgeS004G028082P03LogDown = q11EdgeS004G028082P03LogY := by
  have hBridge1 : q11EdgeS004G028082P03LogDown = N3.frac (171384316899) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((171384316899 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (33945363427 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS004G028082P03LogDown - (1 : Rat)) = N3.frac (33945363427) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((171384316899 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (308823270371 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS004G028082P03LogDown + (1 : Rat)) = N3.frac (308823270371) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (308823270371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (308823270371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33945363427 : Int) * 137438953472 * (308823270371 : Int) = (33945363427 : Int) * 137438953472 * (308823270371 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G028082P03LogDown - (1 : Rat)) / (q11EdgeS004G028082P03LogDown + (1 : Rat))) = N3.frac (33945363427) (308823270371) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G028082P03LogDown = ((q11EdgeS004G028082P03LogDown - (1 : Rat)) / (q11EdgeS004G028082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G028082P03LogDown = N3.frac (33945363427) (308823270371) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G028082P03LogY = N3.frac (33945363427) (308823270371) := rfl
  have hInt23 : (308823270371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (308823270371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (33945363427 : Int) * 308823270371 = (33945363427 : Int) * 308823270371 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G028082P03LogDown = q11EdgeS004G028082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G028082P03LogH0 : Rat := ((3921603296496940976314439317292871655636594451673442580685763724601722907694611473072010364864670158621124745483554644 : Rat) / 3905758408010540766584316830626302391877596966005365702583929437860680789923178484862397618389910652599855395198479495)
def q11EdgeS004G028082P03LogH1 : Rat := ((13750809377965175296036179803054955751130885727912255304710949193589329563362891270718485620581 : Rat) / 40952964118973496976984110053606003300852051491994376556090159908046831590668605046198287759695)
def q11EdgeS004G028082P03LogH2 : Rat := ((86628832768105630513399589320582970556283511111201635126220539299462304 : Rat) / 429403228497230812914537488961875099454464446135722530059627954347431895)
def q11EdgeS004G028082P03LogH3 : Rat := ((129861157041594942290340169452430790594213812265 : Rat) / 900482475984777418446982444149341000043139563219)
def q11EdgeS004G028082P03LogH4 : Rat := ((1059460524832757413913012 : Rat) / 9441809419941336881286459)
def q11EdgeS004G028082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G028082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G028082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G028082P03LogP1 : Rat := ((1152287698191109184329 : Rat) / 95371812322639766477641)
def q11EdgeS004G028082P03LogP2 : Rat := ((1327766939402564728190764889618895699180241 : Rat) / 9095782585704822408555378223730717172152924881)
def q11EdgeS004G028082P03LogP3 : Rat := ((1529969510338435262711169095293344092476179265711280011463643289 : Rat) / 867481269691375379625328260529040604958514032597419252645713039085721)
def q11EdgeS004G028082P03LogP4 : Rat := ((1762965045370453994960496171499212453960779588417634542375320017180297360399404818081 : Rat) / 82733260846411105004008303138597986466367780791907831426444767491003700183168899083228864161)
def q11EdgeS004G028082P03LogP5 : Rat := ((2031442934121304802889219675007960627299739483365466621938387427802967891033779433472266267978532541052649 : Rat) / 7890421026283920740574377435608691700762822153546193338553392803758951090753895929014944683615981116363344232724201)
def q11EdgeS004G028082P03LogP6 : Rat := ((2340806702565231366228395731552579977543922587351903208949390936940343306948242113816344784889014901864125698614957457434737521 : Rat) / 752523753265360744823472923522656278320266701639272758163981555625834341875428493316089553620738799880786364725565736246701855839586089841)
theorem q11EdgeS004G028082P03LogH6_exact : hsum (q11EdgeS004G028082P03LogY ^ 2) 6 0 = q11EdgeS004G028082P03LogH6 := by
  have hBridge1 : q11EdgeS004G028082P03LogY = N3.frac (33945363427) (308823270371) := rfl
  have hInt2 : (308823270371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (308823270371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (95371812322639766477641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (33945363427 : Int) * (33945363427 : Int) * (95371812322639766477641 : Int) = (1152287698191109184329 : Int) * 308823270371 * 308823270371 := rfl
  have hBridge6 : (q11EdgeS004G028082P03LogY * q11EdgeS004G028082P03LogY) = N3.frac (1152287698191109184329) (95371812322639766477641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P03LogY ^ 2) = (q11EdgeS004G028082P03LogY * q11EdgeS004G028082P03LogY) := pow_two q11EdgeS004G028082P03LogY
  have hBridge8 : (q11EdgeS004G028082P03LogY ^ 2) = N3.frac (1152287698191109184329) (95371812322639766477641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G028082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G028082P03LogH5_exact : hsum (q11EdgeS004G028082P03LogY ^ 2) 5 1 = q11EdgeS004G028082P03LogH5 := by
  have hBridge1 : q11EdgeS004G028082P03LogY = N3.frac (33945363427) (308823270371) := rfl
  have hInt2 : (308823270371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (308823270371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (95371812322639766477641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (33945363427 : Int) * (33945363427 : Int) * (95371812322639766477641 : Int) = (1152287698191109184329 : Int) * 308823270371 * 308823270371 := rfl
  have hBridge6 : (q11EdgeS004G028082P03LogY * q11EdgeS004G028082P03LogY) = N3.frac (1152287698191109184329) (95371812322639766477641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P03LogY ^ 2) = (q11EdgeS004G028082P03LogY * q11EdgeS004G028082P03LogY) := pow_two q11EdgeS004G028082P03LogY
  have hBridge8 : (q11EdgeS004G028082P03LogY ^ 2) = N3.frac (1152287698191109184329) (95371812322639766477641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G028082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (95371812322639766477641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1152287698191109184329 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 95371812322639766477641 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G028082P03LogY ^ 2) * q11EdgeS004G028082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G028082P03LogY ^ 2) * q11EdgeS004G028082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G028082P03LogY ^ 2) * q11EdgeS004G028082P03LogH6)) = q11EdgeS004G028082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G028082P03LogY ^ 2) 5 0 q11EdgeS004G028082P03LogH6 q11EdgeS004G028082P03LogH5 q11EdgeS004G028082P03LogH6_exact hBridge32
theorem q11EdgeS004G028082P03LogH4_exact : hsum (q11EdgeS004G028082P03LogY ^ 2) 4 2 = q11EdgeS004G028082P03LogH4 := by
  have hBridge1 : q11EdgeS004G028082P03LogY = N3.frac (33945363427) (308823270371) := rfl
  have hInt2 : (308823270371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (308823270371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (95371812322639766477641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (33945363427 : Int) * (33945363427 : Int) * (95371812322639766477641 : Int) = (1152287698191109184329 : Int) * 308823270371 * 308823270371 := rfl
  have hBridge6 : (q11EdgeS004G028082P03LogY * q11EdgeS004G028082P03LogY) = N3.frac (1152287698191109184329) (95371812322639766477641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P03LogY ^ 2) = (q11EdgeS004G028082P03LogY * q11EdgeS004G028082P03LogY) := pow_two q11EdgeS004G028082P03LogY
  have hBridge8 : (q11EdgeS004G028082P03LogY ^ 2) = N3.frac (1152287698191109184329) (95371812322639766477641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082P03LogH4 = N3.frac (1059460524832757413913012) (9441809419941336881286459) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G028082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (95371812322639766477641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1049089935549037431254051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1152287698191109184329 : Int) * (1 : Int) * (1049089935549037431254051 : Int) = (1152287698191109184329 : Int) * 95371812322639766477641 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G028082P03LogY ^ 2) * q11EdgeS004G028082P03LogH5) = N3.frac (1152287698191109184329) (1049089935549037431254051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1049089935549037431254051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9441809419941336881286459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1049089935549037431254051 + (1152287698191109184329 : Int) * 9) * (9441809419941336881286459 : Int) = (1059460524832757413913012 : Int) * 9 * 1049089935549037431254051 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G028082P03LogY ^ 2) * q11EdgeS004G028082P03LogH5)) = N3.frac (1059460524832757413913012) (9441809419941336881286459) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9441809419941336881286459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9441809419941336881286459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1059460524832757413913012 : Int) * 9441809419941336881286459 = (1059460524832757413913012 : Int) * 9441809419941336881286459 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G028082P03LogY ^ 2) * q11EdgeS004G028082P03LogH5)) = q11EdgeS004G028082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G028082P03LogY ^ 2) 4 1 q11EdgeS004G028082P03LogH5 q11EdgeS004G028082P03LogH4 q11EdgeS004G028082P03LogH5_exact hBridge32
theorem q11EdgeS004G028082P03LogH3_exact : hsum (q11EdgeS004G028082P03LogY ^ 2) 3 3 = q11EdgeS004G028082P03LogH3 := by
  have hBridge1 : q11EdgeS004G028082P03LogY = N3.frac (33945363427) (308823270371) := rfl
  have hInt2 : (308823270371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (308823270371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (95371812322639766477641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (33945363427 : Int) * (33945363427 : Int) * (95371812322639766477641 : Int) = (1152287698191109184329 : Int) * 308823270371 * 308823270371 := rfl
  have hBridge6 : (q11EdgeS004G028082P03LogY * q11EdgeS004G028082P03LogY) = N3.frac (1152287698191109184329) (95371812322639766477641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P03LogY ^ 2) = (q11EdgeS004G028082P03LogY * q11EdgeS004G028082P03LogY) := pow_two q11EdgeS004G028082P03LogY
  have hBridge8 : (q11EdgeS004G028082P03LogY ^ 2) = N3.frac (1152287698191109184329) (95371812322639766477641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082P03LogH3 = N3.frac (129861157041594942290340169452430790594213812265) (900482475984777418446982444149341000043139563219) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G028082P03LogH4 = N3.frac (1059460524832757413913012) (9441809419941336881286459) := rfl
  have hInt19 : (95371812322639766477641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9441809419941336881286459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (900482475984777418446982444149341000043139563219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1152287698191109184329 : Int) * (1059460524832757413913012 : Int) * (900482475984777418446982444149341000043139563219 : Int) = (1220803329483882512199820288239219159479588948 : Int) * 95371812322639766477641 * 9441809419941336881286459 := rfl
  have hBridge23 : ((q11EdgeS004G028082P03LogY ^ 2) * q11EdgeS004G028082P03LogH4) = N3.frac (1220803329483882512199820288239219159479588948) (900482475984777418446982444149341000043139563219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (900482475984777418446982444149341000043139563219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (900482475984777418446982444149341000043139563219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 900482475984777418446982444149341000043139563219 + (1220803329483882512199820288239219159479588948 : Int) * 7) * (900482475984777418446982444149341000043139563219 : Int) = (129861157041594942290340169452430790594213812265 : Int) * 7 * 900482475984777418446982444149341000043139563219 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G028082P03LogY ^ 2) * q11EdgeS004G028082P03LogH4)) = N3.frac (129861157041594942290340169452430790594213812265) (900482475984777418446982444149341000043139563219) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (900482475984777418446982444149341000043139563219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (900482475984777418446982444149341000043139563219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (129861157041594942290340169452430790594213812265 : Int) * 900482475984777418446982444149341000043139563219 = (129861157041594942290340169452430790594213812265 : Int) * 900482475984777418446982444149341000043139563219 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G028082P03LogY ^ 2) * q11EdgeS004G028082P03LogH4)) = q11EdgeS004G028082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G028082P03LogY ^ 2) 3 2 q11EdgeS004G028082P03LogH4 q11EdgeS004G028082P03LogH3 q11EdgeS004G028082P03LogH4_exact hBridge32
theorem q11EdgeS004G028082P03LogH2_exact : hsum (q11EdgeS004G028082P03LogY ^ 2) 2 4 = q11EdgeS004G028082P03LogH2 := by
  have hBridge1 : q11EdgeS004G028082P03LogY = N3.frac (33945363427) (308823270371) := rfl
  have hInt2 : (308823270371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (308823270371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (95371812322639766477641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (33945363427 : Int) * (33945363427 : Int) * (95371812322639766477641 : Int) = (1152287698191109184329 : Int) * 308823270371 * 308823270371 := rfl
  have hBridge6 : (q11EdgeS004G028082P03LogY * q11EdgeS004G028082P03LogY) = N3.frac (1152287698191109184329) (95371812322639766477641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P03LogY ^ 2) = (q11EdgeS004G028082P03LogY * q11EdgeS004G028082P03LogY) := pow_two q11EdgeS004G028082P03LogY
  have hBridge8 : (q11EdgeS004G028082P03LogY ^ 2) = N3.frac (1152287698191109184329) (95371812322639766477641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082P03LogH2 = N3.frac (86628832768105630513399589320582970556283511111201635126220539299462304) (429403228497230812914537488961875099454464446135722530059627954347431895) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G028082P03LogH3 = N3.frac (129861157041594942290340169452430790594213812265) (900482475984777418446982444149341000043139563219) := rfl
  have hInt19 : (95371812322639766477641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (900482475984777418446982444149341000043139563219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (85880645699446162582907497792375019890892889227144506011925590869486379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1152287698191109184329 : Int) * (129861157041594942290340169452430790594213812265 : Int) * (85880645699446162582907497792375019890892889227144506011925590869486379 : Int) = (149637413731893586098418305641590133078124376811425822858989685995185 : Int) * 95371812322639766477641 * 900482475984777418446982444149341000043139563219 := rfl
  have hBridge23 : ((q11EdgeS004G028082P03LogY ^ 2) * q11EdgeS004G028082P03LogH3) = N3.frac (149637413731893586098418305641590133078124376811425822858989685995185) (85880645699446162582907497792375019890892889227144506011925590869486379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (85880645699446162582907497792375019890892889227144506011925590869486379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (429403228497230812914537488961875099454464446135722530059627954347431895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 85880645699446162582907497792375019890892889227144506011925590869486379 + (149637413731893586098418305641590133078124376811425822858989685995185 : Int) * 5) * (429403228497230812914537488961875099454464446135722530059627954347431895 : Int) = (86628832768105630513399589320582970556283511111201635126220539299462304 : Int) * 5 * 85880645699446162582907497792375019890892889227144506011925590869486379 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G028082P03LogY ^ 2) * q11EdgeS004G028082P03LogH3)) = N3.frac (86628832768105630513399589320582970556283511111201635126220539299462304) (429403228497230812914537488961875099454464446135722530059627954347431895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (429403228497230812914537488961875099454464446135722530059627954347431895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (429403228497230812914537488961875099454464446135722530059627954347431895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (86628832768105630513399589320582970556283511111201635126220539299462304 : Int) * 429403228497230812914537488961875099454464446135722530059627954347431895 = (86628832768105630513399589320582970556283511111201635126220539299462304 : Int) * 429403228497230812914537488961875099454464446135722530059627954347431895 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G028082P03LogY ^ 2) * q11EdgeS004G028082P03LogH3)) = q11EdgeS004G028082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G028082P03LogY ^ 2) 2 3 q11EdgeS004G028082P03LogH3 q11EdgeS004G028082P03LogH2 q11EdgeS004G028082P03LogH3_exact hBridge32
theorem q11EdgeS004G028082P03LogH1_exact : hsum (q11EdgeS004G028082P03LogY ^ 2) 1 5 = q11EdgeS004G028082P03LogH1 := by
  have hBridge1 : q11EdgeS004G028082P03LogY = N3.frac (33945363427) (308823270371) := rfl
  have hInt2 : (308823270371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (308823270371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (95371812322639766477641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (33945363427 : Int) * (33945363427 : Int) * (95371812322639766477641 : Int) = (1152287698191109184329 : Int) * 308823270371 * 308823270371 := rfl
  have hBridge6 : (q11EdgeS004G028082P03LogY * q11EdgeS004G028082P03LogY) = N3.frac (1152287698191109184329) (95371812322639766477641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P03LogY ^ 2) = (q11EdgeS004G028082P03LogY * q11EdgeS004G028082P03LogY) := pow_two q11EdgeS004G028082P03LogY
  have hBridge8 : (q11EdgeS004G028082P03LogY ^ 2) = N3.frac (1152287698191109184329) (95371812322639766477641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082P03LogH1 = N3.frac (13750809377965175296036179803054955751130885727912255304710949193589329563362891270718485620581) (40952964118973496976984110053606003300852051491994376556090159908046831590668605046198287759695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G028082P03LogH2 = N3.frac (86628832768105630513399589320582970556283511111201635126220539299462304) (429403228497230812914537488961875099454464446135722530059627954347431895) := rfl
  have hInt19 : (95371812322639766477641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (429403228497230812914537488961875099454464446135722530059627954347431895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40952964118973496976984110053606003300852051491994376556090159908046831590668605046198287759695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1152287698191109184329 : Int) * (86628832768105630513399589320582970556283511111201635126220539299462304 : Int) * (40952964118973496976984110053606003300852051491994376556090159908046831590668605046198287759695 : Int) = (99821338307342970374809785186287984180201897247463119347562557573719033140022921985723034016 : Int) * 95371812322639766477641 * 429403228497230812914537488961875099454464446135722530059627954347431895 := rfl
  have hBridge23 : ((q11EdgeS004G028082P03LogY ^ 2) * q11EdgeS004G028082P03LogH2) = N3.frac (99821338307342970374809785186287984180201897247463119347562557573719033140022921985723034016) (40952964118973496976984110053606003300852051491994376556090159908046831590668605046198287759695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40952964118973496976984110053606003300852051491994376556090159908046831590668605046198287759695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (40952964118973496976984110053606003300852051491994376556090159908046831590668605046198287759695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40952964118973496976984110053606003300852051491994376556090159908046831590668605046198287759695 + (99821338307342970374809785186287984180201897247463119347562557573719033140022921985723034016 : Int) * 3) * (40952964118973496976984110053606003300852051491994376556090159908046831590668605046198287759695 : Int) = (13750809377965175296036179803054955751130885727912255304710949193589329563362891270718485620581 : Int) * 3 * 40952964118973496976984110053606003300852051491994376556090159908046831590668605046198287759695 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G028082P03LogY ^ 2) * q11EdgeS004G028082P03LogH2)) = N3.frac (13750809377965175296036179803054955751130885727912255304710949193589329563362891270718485620581) (40952964118973496976984110053606003300852051491994376556090159908046831590668605046198287759695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (40952964118973496976984110053606003300852051491994376556090159908046831590668605046198287759695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (40952964118973496976984110053606003300852051491994376556090159908046831590668605046198287759695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13750809377965175296036179803054955751130885727912255304710949193589329563362891270718485620581 : Int) * 40952964118973496976984110053606003300852051491994376556090159908046831590668605046198287759695 = (13750809377965175296036179803054955751130885727912255304710949193589329563362891270718485620581 : Int) * 40952964118973496976984110053606003300852051491994376556090159908046831590668605046198287759695 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G028082P03LogY ^ 2) * q11EdgeS004G028082P03LogH2)) = q11EdgeS004G028082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G028082P03LogY ^ 2) 1 4 q11EdgeS004G028082P03LogH2 q11EdgeS004G028082P03LogH1 q11EdgeS004G028082P03LogH2_exact hBridge32
theorem q11EdgeS004G028082P03LogH0_exact : hsum (q11EdgeS004G028082P03LogY ^ 2) 0 6 = q11EdgeS004G028082P03LogH0 := by
  have hBridge1 : q11EdgeS004G028082P03LogY = N3.frac (33945363427) (308823270371) := rfl
  have hInt2 : (308823270371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (308823270371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (95371812322639766477641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (33945363427 : Int) * (33945363427 : Int) * (95371812322639766477641 : Int) = (1152287698191109184329 : Int) * 308823270371 * 308823270371 := rfl
  have hBridge6 : (q11EdgeS004G028082P03LogY * q11EdgeS004G028082P03LogY) = N3.frac (1152287698191109184329) (95371812322639766477641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P03LogY ^ 2) = (q11EdgeS004G028082P03LogY * q11EdgeS004G028082P03LogY) := pow_two q11EdgeS004G028082P03LogY
  have hBridge8 : (q11EdgeS004G028082P03LogY ^ 2) = N3.frac (1152287698191109184329) (95371812322639766477641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082P03LogH0 = N3.frac (3921603296496940976314439317292871655636594451673442580685763724601722907694611473072010364864670158621124745483554644) (3905758408010540766584316830626302391877596966005365702583929437860680789923178484862397618389910652599855395198479495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G028082P03LogH1 = N3.frac (13750809377965175296036179803054955751130885727912255304710949193589329563362891270718485620581) (40952964118973496976984110053606003300852051491994376556090159908046831590668605046198287759695) := rfl
  have hInt19 : (95371812322639766477641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (40952964118973496976984110053606003300852051491994376556090159908046831590668605046198287759695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3905758408010540766584316830626302391877596966005365702583929437860680789923178484862397618389910652599855395198479495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1152287698191109184329 : Int) * (13750809377965175296036179803054955751130885727912255304710949193589329563362891270718485620581 : Int) * (3905758408010540766584316830626302391877596966005365702583929437860680789923178484862397618389910652599855395198479495 : Int) = (15844888486400209730122486666569263758997485668076878101834286741042117771432988209612746474759506021269350285075149 : Int) * 95371812322639766477641 * 40952964118973496976984110053606003300852051491994376556090159908046831590668605046198287759695 := rfl
  have hBridge23 : ((q11EdgeS004G028082P03LogY ^ 2) * q11EdgeS004G028082P03LogH1) = N3.frac (15844888486400209730122486666569263758997485668076878101834286741042117771432988209612746474759506021269350285075149) (3905758408010540766584316830626302391877596966005365702583929437860680789923178484862397618389910652599855395198479495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3905758408010540766584316830626302391877596966005365702583929437860680789923178484862397618389910652599855395198479495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3905758408010540766584316830626302391877596966005365702583929437860680789923178484862397618389910652599855395198479495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3905758408010540766584316830626302391877596966005365702583929437860680789923178484862397618389910652599855395198479495 + (15844888486400209730122486666569263758997485668076878101834286741042117771432988209612746474759506021269350285075149 : Int) * 1) * (3905758408010540766584316830626302391877596966005365702583929437860680789923178484862397618389910652599855395198479495 : Int) = (3921603296496940976314439317292871655636594451673442580685763724601722907694611473072010364864670158621124745483554644 : Int) * 1 * 3905758408010540766584316830626302391877596966005365702583929437860680789923178484862397618389910652599855395198479495 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G028082P03LogY ^ 2) * q11EdgeS004G028082P03LogH1)) = N3.frac (3921603296496940976314439317292871655636594451673442580685763724601722907694611473072010364864670158621124745483554644) (3905758408010540766584316830626302391877596966005365702583929437860680789923178484862397618389910652599855395198479495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3905758408010540766584316830626302391877596966005365702583929437860680789923178484862397618389910652599855395198479495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3905758408010540766584316830626302391877596966005365702583929437860680789923178484862397618389910652599855395198479495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3921603296496940976314439317292871655636594451673442580685763724601722907694611473072010364864670158621124745483554644 : Int) * 3905758408010540766584316830626302391877596966005365702583929437860680789923178484862397618389910652599855395198479495 = (3921603296496940976314439317292871655636594451673442580685763724601722907694611473072010364864670158621124745483554644 : Int) * 3905758408010540766584316830626302391877596966005365702583929437860680789923178484862397618389910652599855395198479495 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G028082P03LogY ^ 2) * q11EdgeS004G028082P03LogH1)) = q11EdgeS004G028082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G028082P03LogY ^ 2) 0 5 q11EdgeS004G028082P03LogH1 q11EdgeS004G028082P03LogH0 q11EdgeS004G028082P03LogH1_exact hBridge32
theorem q11EdgeS004G028082P03LogP0_exact : (q11EdgeS004G028082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G028082P03LogP0 := by
  have hBridge1 : q11EdgeS004G028082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G028082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G028082P03LogP1_exact : (q11EdgeS004G028082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G028082P03LogP1 := by
  have hBridge1 : q11EdgeS004G028082P03LogP1 = N3.frac (1152287698191109184329) (95371812322639766477641) := rfl
  have hBridge2 : q11EdgeS004G028082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G028082P03LogY = N3.frac (33945363427) (308823270371) := rfl
  have hInt4 : (308823270371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (308823270371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (95371812322639766477641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (33945363427 : Int) * (33945363427 : Int) * (95371812322639766477641 : Int) = (1152287698191109184329 : Int) * 308823270371 * 308823270371 := rfl
  have hBridge8 : (q11EdgeS004G028082P03LogY * q11EdgeS004G028082P03LogY) = N3.frac (1152287698191109184329) (95371812322639766477641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082P03LogY ^ 2) = (q11EdgeS004G028082P03LogY * q11EdgeS004G028082P03LogY) := pow_two q11EdgeS004G028082P03LogY
  have hBridge10 : (q11EdgeS004G028082P03LogY ^ 2) = N3.frac (1152287698191109184329) (95371812322639766477641) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (95371812322639766477641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (95371812322639766477641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1152287698191109184329 : Int) * (95371812322639766477641 : Int) = (1152287698191109184329 : Int) * 1 * 95371812322639766477641 := rfl
  have hBridge15 : (q11EdgeS004G028082P03LogP0 * (q11EdgeS004G028082P03LogY ^ 2)) = N3.frac (1152287698191109184329) (95371812322639766477641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (95371812322639766477641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (95371812322639766477641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1152287698191109184329 : Int) * 95371812322639766477641 = (1152287698191109184329 : Int) * 95371812322639766477641 := rfl
  have hBridge19 : (q11EdgeS004G028082P03LogP0 * (q11EdgeS004G028082P03LogY ^ 2)) = q11EdgeS004G028082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082P03LogY ^ 2) 0 q11EdgeS004G028082P03LogP0 q11EdgeS004G028082P03LogP1 q11EdgeS004G028082P03LogP0_exact hBridge19
theorem q11EdgeS004G028082P03LogP2_exact : (q11EdgeS004G028082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G028082P03LogP2 := by
  have hBridge1 : q11EdgeS004G028082P03LogP2 = N3.frac (1327766939402564728190764889618895699180241) (9095782585704822408555378223730717172152924881) := rfl
  have hBridge2 : q11EdgeS004G028082P03LogP1 = N3.frac (1152287698191109184329) (95371812322639766477641) := rfl
  have hBridge3 : q11EdgeS004G028082P03LogY = N3.frac (33945363427) (308823270371) := rfl
  have hInt4 : (308823270371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (308823270371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (95371812322639766477641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (33945363427 : Int) * (33945363427 : Int) * (95371812322639766477641 : Int) = (1152287698191109184329 : Int) * 308823270371 * 308823270371 := rfl
  have hBridge8 : (q11EdgeS004G028082P03LogY * q11EdgeS004G028082P03LogY) = N3.frac (1152287698191109184329) (95371812322639766477641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082P03LogY ^ 2) = (q11EdgeS004G028082P03LogY * q11EdgeS004G028082P03LogY) := pow_two q11EdgeS004G028082P03LogY
  have hBridge10 : (q11EdgeS004G028082P03LogY ^ 2) = N3.frac (1152287698191109184329) (95371812322639766477641) := hBridge9.trans hBridge8
  have hInt11 : (95371812322639766477641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (95371812322639766477641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9095782585704822408555378223730717172152924881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1152287698191109184329 : Int) * (1152287698191109184329 : Int) * (9095782585704822408555378223730717172152924881 : Int) = (1327766939402564728190764889618895699180241 : Int) * 95371812322639766477641 * 95371812322639766477641 := rfl
  have hBridge15 : (q11EdgeS004G028082P03LogP1 * (q11EdgeS004G028082P03LogY ^ 2)) = N3.frac (1327766939402564728190764889618895699180241) (9095782585704822408555378223730717172152924881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9095782585704822408555378223730717172152924881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9095782585704822408555378223730717172152924881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1327766939402564728190764889618895699180241 : Int) * 9095782585704822408555378223730717172152924881 = (1327766939402564728190764889618895699180241 : Int) * 9095782585704822408555378223730717172152924881 := rfl
  have hBridge19 : (q11EdgeS004G028082P03LogP1 * (q11EdgeS004G028082P03LogY ^ 2)) = q11EdgeS004G028082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082P03LogY ^ 2) 1 q11EdgeS004G028082P03LogP1 q11EdgeS004G028082P03LogP2 q11EdgeS004G028082P03LogP1_exact hBridge19
theorem q11EdgeS004G028082P03LogP3_exact : (q11EdgeS004G028082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G028082P03LogP3 := by
  have hBridge1 : q11EdgeS004G028082P03LogP3 = N3.frac (1529969510338435262711169095293344092476179265711280011463643289) (867481269691375379625328260529040604958514032597419252645713039085721) := rfl
  have hBridge2 : q11EdgeS004G028082P03LogP2 = N3.frac (1327766939402564728190764889618895699180241) (9095782585704822408555378223730717172152924881) := rfl
  have hBridge3 : q11EdgeS004G028082P03LogY = N3.frac (33945363427) (308823270371) := rfl
  have hInt4 : (308823270371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (308823270371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (95371812322639766477641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (33945363427 : Int) * (33945363427 : Int) * (95371812322639766477641 : Int) = (1152287698191109184329 : Int) * 308823270371 * 308823270371 := rfl
  have hBridge8 : (q11EdgeS004G028082P03LogY * q11EdgeS004G028082P03LogY) = N3.frac (1152287698191109184329) (95371812322639766477641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082P03LogY ^ 2) = (q11EdgeS004G028082P03LogY * q11EdgeS004G028082P03LogY) := pow_two q11EdgeS004G028082P03LogY
  have hBridge10 : (q11EdgeS004G028082P03LogY ^ 2) = N3.frac (1152287698191109184329) (95371812322639766477641) := hBridge9.trans hBridge8
  have hInt11 : (9095782585704822408555378223730717172152924881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (95371812322639766477641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (867481269691375379625328260529040604958514032597419252645713039085721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1327766939402564728190764889618895699180241 : Int) * (1152287698191109184329 : Int) * (867481269691375379625328260529040604958514032597419252645713039085721 : Int) = (1529969510338435262711169095293344092476179265711280011463643289 : Int) * 9095782585704822408555378223730717172152924881 * 95371812322639766477641 := rfl
  have hBridge15 : (q11EdgeS004G028082P03LogP2 * (q11EdgeS004G028082P03LogY ^ 2)) = N3.frac (1529969510338435262711169095293344092476179265711280011463643289) (867481269691375379625328260529040604958514032597419252645713039085721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (867481269691375379625328260529040604958514032597419252645713039085721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (867481269691375379625328260529040604958514032597419252645713039085721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1529969510338435262711169095293344092476179265711280011463643289 : Int) * 867481269691375379625328260529040604958514032597419252645713039085721 = (1529969510338435262711169095293344092476179265711280011463643289 : Int) * 867481269691375379625328260529040604958514032597419252645713039085721 := rfl
  have hBridge19 : (q11EdgeS004G028082P03LogP2 * (q11EdgeS004G028082P03LogY ^ 2)) = q11EdgeS004G028082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082P03LogY ^ 2) 2 q11EdgeS004G028082P03LogP2 q11EdgeS004G028082P03LogP3 q11EdgeS004G028082P03LogP2_exact hBridge19
theorem q11EdgeS004G028082P03LogP4_exact : (q11EdgeS004G028082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G028082P03LogP4 := by
  have hBridge1 : q11EdgeS004G028082P03LogP4 = N3.frac (1762965045370453994960496171499212453960779588417634542375320017180297360399404818081) (82733260846411105004008303138597986466367780791907831426444767491003700183168899083228864161) := rfl
  have hBridge2 : q11EdgeS004G028082P03LogP3 = N3.frac (1529969510338435262711169095293344092476179265711280011463643289) (867481269691375379625328260529040604958514032597419252645713039085721) := rfl
  have hBridge3 : q11EdgeS004G028082P03LogY = N3.frac (33945363427) (308823270371) := rfl
  have hInt4 : (308823270371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (308823270371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (95371812322639766477641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (33945363427 : Int) * (33945363427 : Int) * (95371812322639766477641 : Int) = (1152287698191109184329 : Int) * 308823270371 * 308823270371 := rfl
  have hBridge8 : (q11EdgeS004G028082P03LogY * q11EdgeS004G028082P03LogY) = N3.frac (1152287698191109184329) (95371812322639766477641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082P03LogY ^ 2) = (q11EdgeS004G028082P03LogY * q11EdgeS004G028082P03LogY) := pow_two q11EdgeS004G028082P03LogY
  have hBridge10 : (q11EdgeS004G028082P03LogY ^ 2) = N3.frac (1152287698191109184329) (95371812322639766477641) := hBridge9.trans hBridge8
  have hInt11 : (867481269691375379625328260529040604958514032597419252645713039085721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (95371812322639766477641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (82733260846411105004008303138597986466367780791907831426444767491003700183168899083228864161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1529969510338435262711169095293344092476179265711280011463643289 : Int) * (1152287698191109184329 : Int) * (82733260846411105004008303138597986466367780791907831426444767491003700183168899083228864161 : Int) = (1762965045370453994960496171499212453960779588417634542375320017180297360399404818081 : Int) * 867481269691375379625328260529040604958514032597419252645713039085721 * 95371812322639766477641 := rfl
  have hBridge15 : (q11EdgeS004G028082P03LogP3 * (q11EdgeS004G028082P03LogY ^ 2)) = N3.frac (1762965045370453994960496171499212453960779588417634542375320017180297360399404818081) (82733260846411105004008303138597986466367780791907831426444767491003700183168899083228864161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (82733260846411105004008303138597986466367780791907831426444767491003700183168899083228864161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (82733260846411105004008303138597986466367780791907831426444767491003700183168899083228864161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1762965045370453994960496171499212453960779588417634542375320017180297360399404818081 : Int) * 82733260846411105004008303138597986466367780791907831426444767491003700183168899083228864161 = (1762965045370453994960496171499212453960779588417634542375320017180297360399404818081 : Int) * 82733260846411105004008303138597986466367780791907831426444767491003700183168899083228864161 := rfl
  have hBridge19 : (q11EdgeS004G028082P03LogP3 * (q11EdgeS004G028082P03LogY ^ 2)) = q11EdgeS004G028082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082P03LogY ^ 2) 3 q11EdgeS004G028082P03LogP3 q11EdgeS004G028082P03LogP4 q11EdgeS004G028082P03LogP3_exact hBridge19
theorem q11EdgeS004G028082P03LogP5_exact : (q11EdgeS004G028082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G028082P03LogP5 := by
  have hBridge1 : q11EdgeS004G028082P03LogP5 = N3.frac (2031442934121304802889219675007960627299739483365466621938387427802967891033779433472266267978532541052649) (7890421026283920740574377435608691700762822153546193338553392803758951090753895929014944683615981116363344232724201) := rfl
  have hBridge2 : q11EdgeS004G028082P03LogP4 = N3.frac (1762965045370453994960496171499212453960779588417634542375320017180297360399404818081) (82733260846411105004008303138597986466367780791907831426444767491003700183168899083228864161) := rfl
  have hBridge3 : q11EdgeS004G028082P03LogY = N3.frac (33945363427) (308823270371) := rfl
  have hInt4 : (308823270371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (308823270371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (95371812322639766477641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (33945363427 : Int) * (33945363427 : Int) * (95371812322639766477641 : Int) = (1152287698191109184329 : Int) * 308823270371 * 308823270371 := rfl
  have hBridge8 : (q11EdgeS004G028082P03LogY * q11EdgeS004G028082P03LogY) = N3.frac (1152287698191109184329) (95371812322639766477641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082P03LogY ^ 2) = (q11EdgeS004G028082P03LogY * q11EdgeS004G028082P03LogY) := pow_two q11EdgeS004G028082P03LogY
  have hBridge10 : (q11EdgeS004G028082P03LogY ^ 2) = N3.frac (1152287698191109184329) (95371812322639766477641) := hBridge9.trans hBridge8
  have hInt11 : (82733260846411105004008303138597986466367780791907831426444767491003700183168899083228864161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (95371812322639766477641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7890421026283920740574377435608691700762822153546193338553392803758951090753895929014944683615981116363344232724201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1762965045370453994960496171499212453960779588417634542375320017180297360399404818081 : Int) * (1152287698191109184329 : Int) * (7890421026283920740574377435608691700762822153546193338553392803758951090753895929014944683615981116363344232724201 : Int) = (2031442934121304802889219675007960627299739483365466621938387427802967891033779433472266267978532541052649 : Int) * 82733260846411105004008303138597986466367780791907831426444767491003700183168899083228864161 * 95371812322639766477641 := rfl
  have hBridge15 : (q11EdgeS004G028082P03LogP4 * (q11EdgeS004G028082P03LogY ^ 2)) = N3.frac (2031442934121304802889219675007960627299739483365466621938387427802967891033779433472266267978532541052649) (7890421026283920740574377435608691700762822153546193338553392803758951090753895929014944683615981116363344232724201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7890421026283920740574377435608691700762822153546193338553392803758951090753895929014944683615981116363344232724201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7890421026283920740574377435608691700762822153546193338553392803758951090753895929014944683615981116363344232724201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2031442934121304802889219675007960627299739483365466621938387427802967891033779433472266267978532541052649 : Int) * 7890421026283920740574377435608691700762822153546193338553392803758951090753895929014944683615981116363344232724201 = (2031442934121304802889219675007960627299739483365466621938387427802967891033779433472266267978532541052649 : Int) * 7890421026283920740574377435608691700762822153546193338553392803758951090753895929014944683615981116363344232724201 := rfl
  have hBridge19 : (q11EdgeS004G028082P03LogP4 * (q11EdgeS004G028082P03LogY ^ 2)) = q11EdgeS004G028082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082P03LogY ^ 2) 4 q11EdgeS004G028082P03LogP4 q11EdgeS004G028082P03LogP5 q11EdgeS004G028082P03LogP4_exact hBridge19
theorem q11EdgeS004G028082P03LogP6_exact : (q11EdgeS004G028082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G028082P03LogP6 := by
  have hBridge1 : q11EdgeS004G028082P03LogP6 = N3.frac (2340806702565231366228395731552579977543922587351903208949390936940343306948242113816344784889014901864125698614957457434737521) (752523753265360744823472923522656278320266701639272758163981555625834341875428493316089553620738799880786364725565736246701855839586089841) := rfl
  have hBridge2 : q11EdgeS004G028082P03LogP5 = N3.frac (2031442934121304802889219675007960627299739483365466621938387427802967891033779433472266267978532541052649) (7890421026283920740574377435608691700762822153546193338553392803758951090753895929014944683615981116363344232724201) := rfl
  have hBridge3 : q11EdgeS004G028082P03LogY = N3.frac (33945363427) (308823270371) := rfl
  have hInt4 : (308823270371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (308823270371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (95371812322639766477641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (33945363427 : Int) * (33945363427 : Int) * (95371812322639766477641 : Int) = (1152287698191109184329 : Int) * 308823270371 * 308823270371 := rfl
  have hBridge8 : (q11EdgeS004G028082P03LogY * q11EdgeS004G028082P03LogY) = N3.frac (1152287698191109184329) (95371812322639766477641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082P03LogY ^ 2) = (q11EdgeS004G028082P03LogY * q11EdgeS004G028082P03LogY) := pow_two q11EdgeS004G028082P03LogY
  have hBridge10 : (q11EdgeS004G028082P03LogY ^ 2) = N3.frac (1152287698191109184329) (95371812322639766477641) := hBridge9.trans hBridge8
  have hInt11 : (7890421026283920740574377435608691700762822153546193338553392803758951090753895929014944683615981116363344232724201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (95371812322639766477641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (752523753265360744823472923522656278320266701639272758163981555625834341875428493316089553620738799880786364725565736246701855839586089841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2031442934121304802889219675007960627299739483365466621938387427802967891033779433472266267978532541052649 : Int) * (1152287698191109184329 : Int) * (752523753265360744823472923522656278320266701639272758163981555625834341875428493316089553620738799880786364725565736246701855839586089841 : Int) = (2340806702565231366228395731552579977543922587351903208949390936940343306948242113816344784889014901864125698614957457434737521 : Int) * 7890421026283920740574377435608691700762822153546193338553392803758951090753895929014944683615981116363344232724201 * 95371812322639766477641 := rfl
  have hBridge15 : (q11EdgeS004G028082P03LogP5 * (q11EdgeS004G028082P03LogY ^ 2)) = N3.frac (2340806702565231366228395731552579977543922587351903208949390936940343306948242113816344784889014901864125698614957457434737521) (752523753265360744823472923522656278320266701639272758163981555625834341875428493316089553620738799880786364725565736246701855839586089841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (752523753265360744823472923522656278320266701639272758163981555625834341875428493316089553620738799880786364725565736246701855839586089841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (752523753265360744823472923522656278320266701639272758163981555625834341875428493316089553620738799880786364725565736246701855839586089841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2340806702565231366228395731552579977543922587351903208949390936940343306948242113816344784889014901864125698614957457434737521 : Int) * 752523753265360744823472923522656278320266701639272758163981555625834341875428493316089553620738799880786364725565736246701855839586089841 = (2340806702565231366228395731552579977543922587351903208949390936940343306948242113816344784889014901864125698614957457434737521 : Int) * 752523753265360744823472923522656278320266701639272758163981555625834341875428493316089553620738799880786364725565736246701855839586089841 := rfl
  have hBridge19 : (q11EdgeS004G028082P03LogP5 * (q11EdgeS004G028082P03LogY ^ 2)) = q11EdgeS004G028082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082P03LogY ^ 2) 5 q11EdgeS004G028082P03LogP5 q11EdgeS004G028082P03LogP6 q11EdgeS004G028082P03LogP5_exact hBridge19
def q11EdgeS004G028082P03LogPositive : QI := ⟨((1004817111059 : Rat) / 1099511627776), ((502408555531 : Rat) / 549755813888)⟩
theorem q11EdgeS004G028082P03LogPositive_exact : logPos q11EdgeS004G028082P03LogArgument q11EdgeS004G028082P03LogK = q11EdgeS004G028082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G028082P03LogArgument q11EdgeS004G028082P03LogK q11EdgeS004G028082P03LogDown q11EdgeS004G028082P03LogUp q11EdgeS004G028082P03LogY q11EdgeS004G028082P03LogH0 q11EdgeS004G028082P03LogP6 q11EdgeS004G028082P03LogPositive
    q11EdgeS004G028082P03LogDown_exact q11EdgeS004G028082P03LogUp_exact q11EdgeS004G028082P03LogY_exact q11EdgeS004G028082P03LogH0_exact q11EdgeS004G028082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G028082P03LogDown = N3.frac (171384316899) (137438953472) := rfl
  have hBridge5 : q11EdgeS004G028082P03LogUp = N3.frac (1371074535193) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G028082P03LogY = N3.frac (33945363427) (308823270371) := rfl
  have hBridge7 : q11EdgeS004G028082P03LogH0 = N3.frac (3921603296496940976314439317292871655636594451673442580685763724601722907694611473072010364864670158621124745483554644) (3905758408010540766584316830626302391877596966005365702583929437860680789923178484862397618389910652599855395198479495) := rfl
  have hBridge8 : q11EdgeS004G028082P03LogP6 = N3.frac (2340806702565231366228395731552579977543922587351903208949390936940343306948242113816344784889014901864125698614957457434737521) (752523753265360744823472923522656278320266701639272758163981555625834341875428493316089553620738799880786364725565736246701855839586089841) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (171384316899 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 171384316898 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G028082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (308823270371 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 308823270370 rfl
  have hInt15 : (0 : Int) * 308823270371 ≤ (33945363427 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33945363427 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G028082P03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (308823270371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3905758408010540766584316830626302391877596966005365702583929437860680789923178484862397618389910652599855395198479495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1206189084840845763376786078752832396830819122170444348205807214108035067416571601550350350435333859166378196786883088292484542645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (33945363427 : Int) * (3921603296496940976314439317292871655636594451673442580685763724601722907694611473072010364864670158621124745483554644 : Int) * (1206189084840845763376786078752832396830819122170444348205807214108035067416571601550350350435333859166378196786883088292484542645 : Int) = (133120249116109897434761841653244294147051391702666796725595020516658624932044761182993215976842100206875816684942139242393604988 : Int) * 308823270371 * 3905758408010540766584316830626302391877596966005365702583929437860680789923178484862397618389910652599855395198479495 := rfl
  have hBridge21 : (q11EdgeS004G028082P03LogY * q11EdgeS004G028082P03LogH0) = N3.frac (133120249116109897434761841653244294147051391702666796725595020516658624932044761182993215976842100206875816684942139242393604988) (1206189084840845763376786078752832396830819122170444348205807214108035067416571601550350350435333859166378196786883088292484542645) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1206189084840845763376786078752832396830819122170444348205807214108035067416571601550350350435333859166378196786883088292484542645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1206189084840845763376786078752832396830819122170444348205807214108035067416571601550350350435333859166378196786883088292484542645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (133120249116109897434761841653244294147051391702666796725595020516658624932044761182993215976842100206875816684942139242393604988 : Int) * (1206189084840845763376786078752832396830819122170444348205807214108035067416571601550350350435333859166378196786883088292484542645 : Int) = (266240498232219794869523683306488588294102783405333593451190041033317249864089522365986431953684200413751633369884278484787209976 : Int) * 1 * 1206189084840845763376786078752832396830819122170444348205807214108035067416571601550350350435333859166378196786883088292484542645 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G028082P03LogY * q11EdgeS004G028082P03LogH0)) = N3.frac (266240498232219794869523683306488588294102783405333593451190041033317249864089522365986431953684200413751633369884278484787209976) (1206189084840845763376786078752832396830819122170444348205807214108035067416571601550350350435333859166378196786883088292484542645) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (308823270371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (752523753265360744823472923522656278320266701639272758163981555625834341875428493316089553620738799880786364725565736246701855839586089841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (232396846515268195407469317328235085583800349329173519906290173506894215073452300792831890582266120388354150081733604580848881982975960227697839401011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (33945363427 : Int) * (2340806702565231366228395731552579977543922587351903208949390936940343306948242113816344784889014901864125698614957457434737521 : Int) * (232396846515268195407469317328235085583800349329173519906290173506894215073452300792831890582266120388354150081733604580848881982975960227697839401011 : Int) = (79459534230934271900962627394727858297211951082814507967914594204739992972505092832282521655793748703796486613095001430766048284698044467 : Int) * 308823270371 * 752523753265360744823472923522656278320266701639272758163981555625834341875428493316089553620738799880786364725565736246701855839586089841 := rfl
  have hBridge31 : (q11EdgeS004G028082P03LogY * q11EdgeS004G028082P03LogP6) = N3.frac (79459534230934271900962627394727858297211951082814507967914594204739992972505092832282521655793748703796486613095001430766048284698044467) (232396846515268195407469317328235085583800349329173519906290173506894215073452300792831890582266120388354150081733604580848881982975960227697839401011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (308823270371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (308823270371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (95371812322639766477641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (33945363427 : Int) * (33945363427 : Int) * (95371812322639766477641 : Int) = (1152287698191109184329 : Int) * 308823270371 * 308823270371 := rfl
  have hBridge36 : (q11EdgeS004G028082P03LogY * q11EdgeS004G028082P03LogY) = N3.frac (1152287698191109184329) (95371812322639766477641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G028082P03LogY ^ 2) = (q11EdgeS004G028082P03LogY * q11EdgeS004G028082P03LogY) := pow_two q11EdgeS004G028082P03LogY
  have hBridge38 : (q11EdgeS004G028082P03LogY ^ 2) = N3.frac (1152287698191109184329) (95371812322639766477641) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (95371812322639766477641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (95371812322639766477641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 95371812322639766477641 - (1152287698191109184329 : Int) * 1) * (95371812322639766477641 : Int) = (94219524624448657293312 : Int) * 1 * 95371812322639766477641 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G028082P03LogY ^ 2)) = N3.frac (94219524624448657293312) (95371812322639766477641) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (232396846515268195407469317328235085583800349329173519906290173506894215073452300792831890582266120388354150081733604580848881982975960227697839401011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (95371812322639766477641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (229589014506875268794934031368748255519703413533826154313001063518058981290733257276020706823828672312119487263028491838439288366824745901363038257152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (94219524624448657293312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (79459534230934271900962627394727858297211951082814507967914594204739992972505092832282521655793748703796486613095001430766048284698044467 : Int) * 95371812322639766477641 * (229589014506875268794934031368748255519703413533826154313001063518058981290733257276020706823828672312119487263028491838439288366824745901363038257152 : Int) = (79459534230934271900962627394727858297211951082814507967914594204739992972505092832282521655793748703796486613095001430766048284698044467 : Int) * 232396846515268195407469317328235085583800349329173519906290173506894215073452300792831890582266120388354150081733604580848881982975960227697839401011 * (94219524624448657293312 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G028082P03LogY * q11EdgeS004G028082P03LogP6) / ((1 : Rat) - (q11EdgeS004G028082P03LogY ^ 2))) = N3.frac (79459534230934271900962627394727858297211951082814507967914594204739992972505092832282521655793748703796486613095001430766048284698044467) (229589014506875268794934031368748255519703413533826154313001063518058981290733257276020706823828672312119487263028491838439288366824745901363038257152) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (229589014506875268794934031368748255519703413533826154313001063518058981290733257276020706823828672312119487263028491838439288366824745901363038257152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (114794507253437634397467015684374127759851706766913077156500531759029490645366628638010353411914336156059743631514245919219644183412372950681519128576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (79459534230934271900962627394727858297211951082814507967914594204739992972505092832282521655793748703796486613095001430766048284698044467 : Int) * (114794507253437634397467015684374127759851706766913077156500531759029490645366628638010353411914336156059743631514245919219644183412372950681519128576 : Int) = (79459534230934271900962627394727858297211951082814507967914594204739992972505092832282521655793748703796486613095001430766048284698044467 : Int) * 1 * 229589014506875268794934031368748255519703413533826154313001063518058981290733257276020706823828672312119487263028491838439288366824745901363038257152 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G028082P03LogY * q11EdgeS004G028082P03LogP6) / ((1 : Rat) - (q11EdgeS004G028082P03LogY ^ 2)))) = N3.frac (79459534230934271900962627394727858297211951082814507967914594204739992972505092832282521655793748703796486613095001430766048284698044467) (114794507253437634397467015684374127759851706766913077156500531759029490645366628638010353411914336156059743631514245919219644183412372950681519128576) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS004G028082P03LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G028082P03LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS004G028082P03LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G028082P03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1371074535193 : Int) * 137438953472 - (171384316899 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge70 : (q11EdgeS004G028082P03LogUp - q11EdgeS004G028082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1371074535192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (171384316899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 137438953472 * (1371074535192 : Int) = (1 : Int) * 1099511627776 * (171384316899 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G028082P03LogUp - q11EdgeS004G028082P03LogDown) / q11EdgeS004G028082P03LogDown) = N3.frac (1) (1371074535192) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1206189084840845763376786078752832396830819122170444348205807214108035067416571601550350350435333859166378196786883088292484542645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (114794507253437634397467015684374127759851706766913077156500531759029490645366628638010353411914336156059743631514245919219644183412372950681519128576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (18941093696817209675582057587921731080375531616540657730822587740239865956485493725271708312965865465749857699199850576671241290263041536862450656215040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((266240498232219794869523683306488588294102783405333593451190041033317249864089522365986431953684200413751633369884278484787209976 : Int) * 114794507253437634397467015684374127759851706766913077156500531759029490645366628638010353411914336156059743631514245919219644183412372950681519128576 - (79459534230934271900962627394727858297211951082814507967914594204739992972505092832282521655793748703796486613095001430766048284698044467 : Int) * 1206189084840845763376786078752832396830819122170444348205807214108035067416571601550350350435333859166378196786883088292484542645) * (18941093696817209675582057587921731080375531616540657730822587740239865956485493725271708312965865465749857699199850576671241290263041536862450656215040 : Int) = (4180842196522907872551266111876759107096900770647095888625163535096034518717698190966049888096345268462873936466887685552011524339529787903042883409697 : Int) * 1206189084840845763376786078752832396830819122170444348205807214108035067416571601550350350435333859166378196786883088292484542645 * 114794507253437634397467015684374127759851706766913077156500531759029490645366628638010353411914336156059743631514245919219644183412372950681519128576 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G028082P03LogY * q11EdgeS004G028082P03LogH0)) - ((2 : Rat) * ((q11EdgeS004G028082P03LogY * q11EdgeS004G028082P03LogP6) / ((1 : Rat) - (q11EdgeS004G028082P03LogY ^ 2))))) = N3.frac (4180842196522907872551266111876759107096900770647095888625163535096034518717698190966049888096345268462873936466887685552011524339529787903042883409697) (18941093696817209675582057587921731080375531616540657730822587740239865956485493725271708312965865465749857699199850576671241290263041536862450656215040) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G028082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (18941093696817209675582057587921731080375531616540657730822587740239865956485493725271708312965865465749857699199850576671241290263041536862450656215040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1806363458329888312872129210273907764470627938894334576685198568366991611145543453719302016541086718153939981384263093630909089113525537191624704000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((4180842196522907872551266111876759107096900770647095888625163535096034518717698190966049888096345268462873936466887685552011524339529787903042883409697 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 18941093696817209675582057587921731080375531616540657730822587740239865956485493725271708312965865465749857699199850576671241290263041536862450656215040) * (1806363458329888312872129210273907764470627938894334576685198568366991611145543453719302016541086718153939981384263093630909089113525537191624704000000000000000000000 : Int) = (1650791920585013227978743080847422646696081184714530648962952050761415206925855964884634368980452638245259952282624364327930093408514268261329813607432326664965178193 : Int) * 18941093696817209675582057587921731080375531616540657730822587740239865956485493725271708312965865465749857699199850576671241290263041536862450656215040 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G028082P03LogY * q11EdgeS004G028082P03LogH0)) - ((2 : Rat) * ((q11EdgeS004G028082P03LogY * q11EdgeS004G028082P03LogP6) / ((1 : Rat) - (q11EdgeS004G028082P03LogY ^ 2))))) + ((q11EdgeS004G028082P03LogK : Rat) * L2.lo)) = N3.frac (1650791920585013227978743080847422646696081184714530648962952050761415206925855964884634368980452638245259952282624364327930093408514268261329813607432326664965178193) (1806363458329888312872129210273907764470627938894334576685198568366991611145543453719302016541086718153939981384263093630909089113525537191624704000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1206189084840845763376786078752832396830819122170444348205807214108035067416571601550350350435333859166378196786883088292484542645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (114794507253437634397467015684374127759851706766913077156500531759029490645366628638010353411914336156059743631514245919219644183412372950681519128576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (18941093696817209675582057587921731080375531616540657730822587740239865956485493725271708312965865465749857699199850576671241290263041536862450656215040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((266240498232219794869523683306488588294102783405333593451190041033317249864089522365986431953684200413751633369884278484787209976 : Int) * 114794507253437634397467015684374127759851706766913077156500531759029490645366628638010353411914336156059743631514245919219644183412372950681519128576 + (79459534230934271900962627394727858297211951082814507967914594204739992972505092832282521655793748703796486613095001430766048284698044467 : Int) * 1206189084840845763376786078752832396830819122170444348205807214108035067416571601550350350435333859166378196786883088292484542645) * (18941093696817209675582057587921731080375531616540657730822587740239865956485493725271708312965865465749857699199850576671241290263041536862450656215040 : Int) = (4180842196549129518847474421604076774137160963885175832482492322725446334805262388646976568730998500609285873539140526134332874811682583836993238083807 : Int) * 1206189084840845763376786078752832396830819122170444348205807214108035067416571601550350350435333859166378196786883088292484542645 * 114794507253437634397467015684374127759851706766913077156500531759029490645366628638010353411914336156059743631514245919219644183412372950681519128576 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G028082P03LogY * q11EdgeS004G028082P03LogH0)) + ((2 : Rat) * ((q11EdgeS004G028082P03LogY * q11EdgeS004G028082P03LogP6) / ((1 : Rat) - (q11EdgeS004G028082P03LogY ^ 2))))) = N3.frac (4180842196549129518847474421604076774137160963885175832482492322725446334805262388646976568730998500609285873539140526134332874811682583836993238083807) (18941093696817209675582057587921731080375531616540657730822587740239865956485493725271708312965865465749857699199850576671241290263041536862450656215040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (18941093696817209675582057587921731080375531616540657730822587740239865956485493725271708312965865465749857699199850576671241290263041536862450656215040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1371074535192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (18941093696817209675582057587921731080375531616540657730822587740239865956485493725271708312965865465749857699199850576671241290263041536862450656215040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((4180842196549129518847474421604076774137160963885175832482492322725446334805262388646976568730998500609285873539140526134332874811682583836993238083807 : Int) * 1371074535192 + (1 : Int) * 18941093696817209675582057587921731080375531616540657730822587740239865956485493725271708312965865465749857699199850576671241290263041536862450656215040) * (18941093696817209675582057587921731080375531616540657730822587740239865956485493725271708312965865465749857699199850576671241290263041536862450656215040 : Int) = (4180842196562944299306630693387232642760711618849862931614794954760998276836928736447977449363268094349184268973703363942245181867660454752315350984927 : Int) * 18941093696817209675582057587921731080375531616540657730822587740239865956485493725271708312965865465749857699199850576671241290263041536862450656215040 * 1371074535192 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G028082P03LogY * q11EdgeS004G028082P03LogH0)) + ((2 : Rat) * ((q11EdgeS004G028082P03LogY * q11EdgeS004G028082P03LogP6) / ((1 : Rat) - (q11EdgeS004G028082P03LogY ^ 2))))) + ((q11EdgeS004G028082P03LogUp - q11EdgeS004G028082P03LogDown) / q11EdgeS004G028082P03LogDown)) = N3.frac (4180842196562944299306630693387232642760711618849862931614794954760998276836928736447977449363268094349184268973703363942245181867660454752315350984927) (18941093696817209675582057587921731080375531616540657730822587740239865956485493725271708312965865465749857699199850576671241290263041536862450656215040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G028082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (18941093696817209675582057587921731080375531616540657730822587740239865956485493725271708312965865465749857699199850576671241290263041536862450656215040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1806363458329888312872129210273907764470627938894334576685198568366991611145543453719302016541086718153939981384263093630909089113525537191624704000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((4180842196562944299306630693387232642760711618849862931614794954760998276836928736447977449363268094349184268973703363942245181867660454752315350984927 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 18941093696817209675582057587921731080375531616540657730822587740239865956485493725271708312965865465749857699199850576671241290263041536862450656215040) * (1806363458329888312872129210273907764470627938894334576685198568366991611145543453719302016541086718153939981384263093630909089113525537191624704000000000000000000000 : Int) = (1650791920588831399172276565802951930728844942972462241338708023745872644045344979817473517237079560815639404112513809046861626766833600138651410598541511076668521647 : Int) * 18941093696817209675582057587921731080375531616540657730822587740239865956485493725271708312965865465749857699199850576671241290263041536862450656215040 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G028082P03LogY * q11EdgeS004G028082P03LogH0)) + ((2 : Rat) * ((q11EdgeS004G028082P03LogY * q11EdgeS004G028082P03LogP6) / ((1 : Rat) - (q11EdgeS004G028082P03LogY ^ 2))))) + ((q11EdgeS004G028082P03LogUp - q11EdgeS004G028082P03LogDown) / q11EdgeS004G028082P03LogDown)) + ((q11EdgeS004G028082P03LogK : Rat) * L2.hi)) = N3.frac (1650791920588831399172276565802951930728844942972462241338708023745872644045344979817473517237079560815639404112513809046861626766833600138651410598541511076668521647) (1806363458329888312872129210273907764470627938894334576685198568366991611145543453719302016541086718153939981384263093630909089113525537191624704000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1806363458329888312872129210273907764470627938894334576685198568366991611145543453719302016541086718153939981384263093630909089113525537191624704000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1004817111059 : Int) * 1806363458329888312872129210273907764470627938894334576685198568366991611145543453719302016541086718153939981384263093630909089113525537191624704000000000000000000000 ≤ (1650791920585013227978743080847422646696081184714530648962952050761415206925855964884634368980452638245259952282624364327930093408514268261329813607432326664965178193 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 314512951099595203451701781049003746263271714102133698637800374294882143645110121564293890482100717520920115555591513413333670426881550090590607158832465343328288768 rfl
  have hInt114 : (1650791920585013227978743080847422646696081184714530648962952050761415206925855964884634368980452638245259952282624364327930093408514268261329813607432326664965178193 : Int) * 1099511627776 < ((1004817111059 : Int)+1) * 1806363458329888312872129210273907764470627938894334576685198568366991611145543453719302016541086718153939981384263093630909089113525537191624704000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1491850507230293109420427429224904018207356224792200878047398194072109467500433332155008126058986000633019865828671580217575418686643987101034096841167534656671711231 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G028082P03LogY * q11EdgeS004G028082P03LogH0)) - ((2 : Rat) * ((q11EdgeS004G028082P03LogY * q11EdgeS004G028082P03LogP6) / ((1 : Rat) - (q11EdgeS004G028082P03LogY ^ 2))))) + ((q11EdgeS004G028082P03LogK : Rat) * L2.lo))) = N3.frac (1004817111059) 1099511627776 := root129_rdn_cert (1004817111059 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1806363458329888312872129210273907764470627938894334576685198568366991611145543453719302016541086718153939981384263093630909089113525537191624704000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1004817111062 : Int)-1) * 1806363458329888312872129210273907764470627938894334576685198568366991611145543453719302016541086718153939981384263093630909089113525537191624704000000000000000000000 < (1650791920588831399172276565802951930728844942972462241338708023745872644045344979817473517237079560815639404112513809046861626766833600138651410598541511076668521647 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 899909658569253346323453419001113775559743032236625439962880672999430343510766430946950071903352284677365365820242372452847956242465522441664351414540571272462467071 rfl
  have hInt118 : (1650791920588831399172276565802951930728844942972462241338708023745872644045344979817473517237079560815639404112513809046861626766833600138651410598541511076668521647 : Int) * 1099511627776 ≤ (1004817111062 : Int) * 1806363458329888312872129210273907764470627938894334576685198568366991611145543453719302016541086718153939981384263093630909089113525537191624704000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 906453799760634966548675791272793988910884906657709136722317895367561267634777022772351944637734433476574615564020721178061132871060014749960352585459428727537532928 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G028082P03LogY * q11EdgeS004G028082P03LogH0)) + ((2 : Rat) * ((q11EdgeS004G028082P03LogY * q11EdgeS004G028082P03LogP6) / ((1 : Rat) - (q11EdgeS004G028082P03LogY ^ 2))))) + ((q11EdgeS004G028082P03LogUp - q11EdgeS004G028082P03LogDown) / q11EdgeS004G028082P03LogDown)) + ((q11EdgeS004G028082P03LogK : Rat) * L2.hi))) = N3.frac (1004817111062) 1099511627776 := root129_rup_cert (1004817111062 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G028082P03LogPositive.lo = N3.frac (1004817111059) (1099511627776) := rfl
  have hBridge121 : q11EdgeS004G028082P03LogPositive.hi = N3.frac (502408555531) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1004817111059 : Int) * 1099511627776 = (1004817111059 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G028082P03LogY * q11EdgeS004G028082P03LogH0)) - ((2 : Rat) * ((q11EdgeS004G028082P03LogY * q11EdgeS004G028082P03LogP6) / ((1 : Rat) - (q11EdgeS004G028082P03LogY ^ 2))))) + ((q11EdgeS004G028082P03LogK : Rat) * L2.lo))) = q11EdgeS004G028082P03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1004817111062 : Int) * 549755813888 = (502408555531 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G028082P03LogY * q11EdgeS004G028082P03LogH0)) + ((2 : Rat) * ((q11EdgeS004G028082P03LogY * q11EdgeS004G028082P03LogP6) / ((1 : Rat) - (q11EdgeS004G028082P03LogY ^ 2))))) + ((q11EdgeS004G028082P03LogUp - q11EdgeS004G028082P03LogDown) / q11EdgeS004G028082P03LogDown)) + ((q11EdgeS004G028082P03LogK : Rat) * L2.hi))) = q11EdgeS004G028082P03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G028082P03LogValue : QI := ⟨((1004817111059 : Rat) / 1099511627776), ((502408555531 : Rat) / 549755813888)⟩
theorem q11EdgeS004G028082P03LogValue_exact : logI q11EdgeS004G028082P03LogArgument = q11EdgeS004G028082P03LogValue := by
  refine q11LogI082_exact q11EdgeS004G028082P03LogArgument q11EdgeS004G028082P03LogK q11EdgeS004G028082P03LogPositive q11EdgeS004G028082P03LogValue q11EdgeS004G028082P03LogK_exact q11EdgeS004G028082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G028082P03LogArgument = N3.frac (5903908658859166149906626274626971599163201) (2367273278411952301835755033733715376562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2367273278411952301835755033733715376562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2367273278411952301835755033733715376562499 rfl
  have hInt7 : (0 : Int) * 2367273278411952301835755033733715376562500 < (5903908658859166149906626274626971599163201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5903908658859166149906626274626971599163200 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G028082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G028082P03LogPositive.lo = N3.frac (1004817111059) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G028082P03LogPositive.hi = N3.frac (502408555531) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G028082P03LogValue.lo = N3.frac (1004817111059) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G028082P03LogValue.hi = N3.frac (502408555531) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1004817111059 : Int) * 1099511627776 = (1004817111059 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G028082P03LogPositive.lo = q11EdgeS004G028082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (502408555531 : Int) * 549755813888 = (502408555531 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G028082P03LogPositive.hi = q11EdgeS004G028082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G028082P03AtanMagnitude : Rat := ((2003031482388481698399 : Rat) / 1375417587287500000000)
def q11EdgeS004G028082P03AtanReduced : Rat := ((1375417587287500000000 : Rat) / 2003031482388481698399)
def q11EdgeS004G028082P03AtanRatio : Rat := ((-507424098015445095197 : Rat) / 12138378691416426793596)
def q11EdgeS004G028082P03AtanDown : Rat := ((-22981598703 : Rat) / 549755813888)
def q11EdgeS004G028082P03AtanUp : Rat := ((-45963197405 : Rat) / 1099511627776)
def q11EdgeS004G028082P03AtanIndex : Nat := 3
theorem q11EdgeS004G028082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G028082P03AtanArgument = q11EdgeS004G028082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS004G028082P03AtanArgument = N3.frac (2003031482388481698399) (1375417587287500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1375417587287500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1375417587287499999999 rfl
  have hInt5 : (0 : Int) * 1375417587287500000000 ≤ (2003031482388481698399 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2003031482388481698399 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G028082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G028082P03AtanMagnitude = N3.frac (2003031482388481698399) (1375417587287500000000) := rfl
  have hInt8 : (1375417587287500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1375417587287500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2003031482388481698399 : Int) * 1375417587287500000000 = (2003031482388481698399 : Int) * 1375417587287500000000 := rfl
  have hBridge11 : q11EdgeS004G028082P03AtanArgument = q11EdgeS004G028082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G028082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS004G028082P03AtanMagnitude = q11EdgeS004G028082P03AtanReduced := by
  have hBridge1 : q11EdgeS004G028082P03AtanMagnitude = N3.frac (2003031482388481698399) (1375417587287500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1375417587287500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1375417587287499999999 rfl
  have hInt5 : (1 : Int) * 1375417587287500000000 < (2003031482388481698399 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 627613895100981698398 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G028082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1375417587287500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2003031482388481698399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2003031482388481698399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1375417587287500000000 * (2003031482388481698399 : Int) = (1375417587287500000000 : Int) * 1 * (2003031482388481698399 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G028082P03AtanMagnitude) = N3.frac (1375417587287500000000) (2003031482388481698399) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G028082P03AtanReduced = N3.frac (1375417587287500000000) (2003031482388481698399) := rfl
  have hInt14 : (2003031482388481698399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2003031482388481698399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1375417587287500000000 : Int) * 2003031482388481698399 = (1375417587287500000000 : Int) * 2003031482388481698399 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G028082P03AtanMagnitude) = q11EdgeS004G028082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G028082P03AtanIndex_exact : atIdx q11EdgeS004G028082P03AtanReduced = q11EdgeS004G028082P03AtanIndex := by
  have hBridge1 : q11EdgeS004G028082P03AtanReduced = N3.frac (1375417587287500000000) (2003031482388481698399) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (2003031482388481698399 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2003031482388481698398 rfl
  have hInt12 : (1 : Int) * 2003031482388481698399 ≤ (1375417587287500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9000309215911518301601 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G028082P03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (2003031482388481698399 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2003031482388481698398 rfl
  have hInt24 : (3 : Int) * 2003031482388481698399 ≤ (1375417587287500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4994246251134554904803 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G028082P03AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (2003031482388481698399 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2003031482388481698398 rfl
  have hInt36 : (5 : Int) * 2003031482388481698399 ≤ (1375417587287500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 988183286357591508005 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G028082P03AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G028082P03AtanIndex]
theorem q11EdgeS004G028082P03AtanRatio_exact : (q11EdgeS004G028082P03AtanReduced - (q11EdgeS004G028082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS004G028082P03AtanReduced * ((q11EdgeS004G028082P03AtanIndex : Rat) / 4)) = q11EdgeS004G028082P03AtanRatio := by
  have hBridge1 : q11EdgeS004G028082P03AtanReduced = N3.frac (1375417587287500000000) (2003031482388481698399) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G028082P03AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G028082P03AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G028082P03AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G028082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2003031482388481698399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8012125929553926793596 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1375417587287500000000 : Int) * 4 - (3 : Int) * 2003031482388481698399) * (8012125929553926793596 : Int) = (-507424098015445095197 : Int) * 2003031482388481698399 * 4 := rfl
  have hBridge16 : (q11EdgeS004G028082P03AtanReduced - ((q11EdgeS004G028082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (-507424098015445095197) (8012125929553926793596) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2003031482388481698399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (667677160796160566133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1375417587287500000000 : Int) * (3 : Int) * (667677160796160566133 : Int) = (343854396821875000000 : Int) * 2003031482388481698399 * 4 := rfl
  have hBridge22 : (q11EdgeS004G028082P03AtanReduced * ((q11EdgeS004G028082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (343854396821875000000) (667677160796160566133) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (667677160796160566133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (667677160796160566133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 667677160796160566133 + (343854396821875000000 : Int) * 1) * (667677160796160566133 : Int) = (1011531557618035566133 : Int) * 1 * 667677160796160566133 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G028082P03AtanReduced * ((q11EdgeS004G028082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1011531557618035566133) (667677160796160566133) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8012125929553926793596 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (667677160796160566133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12138378691416426793596 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1011531557618035566133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-507424098015445095197 : Int) * 667677160796160566133 * (12138378691416426793596 : Int) = (-507424098015445095197 : Int) * 8012125929553926793596 * (1011531557618035566133 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G028082P03AtanReduced - ((q11EdgeS004G028082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G028082P03AtanReduced * ((q11EdgeS004G028082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-507424098015445095197) (12138378691416426793596) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G028082P03AtanRatio = N3.frac (-507424098015445095197) (12138378691416426793596) := rfl
  have hInt35 : (12138378691416426793596 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (12138378691416426793596 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-507424098015445095197 : Int) * 12138378691416426793596 = (-507424098015445095197 : Int) * 12138378691416426793596 := rfl
  have hBridge38 : ((q11EdgeS004G028082P03AtanReduced - ((q11EdgeS004G028082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G028082P03AtanReduced * ((q11EdgeS004G028082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G028082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G028082P03AtanDown_exact : rdn q11EdgeS004G028082P03AtanRatio = q11EdgeS004G028082P03AtanDown := by
  have hBridge1 : q11EdgeS004G028082P03AtanRatio = N3.frac (-507424098015445095197) (12138378691416426793596) := rfl
  have hInt2 : 0 < (12138378691416426793596 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-45963197406 : Int) * 12138378691416426793596 ≤ (-507424098015445095197 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 626574655991815220104 rfl
  have hInt4 : (-507424098015445095197 : Int) * 1099511627776 < ((-45963197406 : Int)+1) * 12138378691416426793596 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11511804035424611573491 rfl
  have hBridge5 : (rdn q11EdgeS004G028082P03AtanRatio) = N3.frac (-45963197406) 1099511627776 := root129_rdn_cert (-45963197406 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G028082P03AtanDown = N3.frac (-22981598703) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-45963197406 : Int) * 549755813888 = (-22981598703 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G028082P03AtanRatio) = q11EdgeS004G028082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G028082P03AtanUp_exact : rup q11EdgeS004G028082P03AtanRatio = q11EdgeS004G028082P03AtanUp := by
  have hBridge1 : q11EdgeS004G028082P03AtanRatio = N3.frac (-507424098015445095197) (12138378691416426793596) := rfl
  have hInt2 : 0 < (12138378691416426793596 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-45963197405 : Int)-1) * 12138378691416426793596 < (-507424098015445095197 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 626574655991815220103 rfl
  have hInt4 : (-507424098015445095197 : Int) * 1099511627776 ≤ (-45963197405 : Int) * 12138378691416426793596 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11511804035424611573492 rfl
  have hBridge5 : (rup q11EdgeS004G028082P03AtanRatio) = N3.frac (-45963197405) 1099511627776 := root129_rup_cert (-45963197405 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G028082P03AtanUp = N3.frac (-45963197405) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-45963197405 : Int) * 1099511627776 = (-45963197405 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G028082P03AtanRatio) = q11EdgeS004G028082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G028082P03AtanH0 : Rat := ((138614355866990056842957947766383739585907945497320738080220063481449361184138245815635208317081128662315902883927668699 : Rat) / (55 * 2 ^ 390))
def q11EdgeS004G028082P03AtanH1 : Rat := ((458422900232846677236064118504446412392834451729420528908534323312311715576890814575446953630607 : Rat) / (165 * 2 ^ 312))
def q11EdgeS004G028082P03AtanH2 : Rat := ((303298296792860190604131522195473628226675852831038663816738893501871899 : Rat) / (55 * 2 ^ 234))
def q11EdgeS004G028082P03AtanH3 : Rat := ((1003418650171301125195754809882249356822104056775 : Rat) / (77 * 2 ^ 156))
def q11EdgeS004G028082P03AtanH4 : Rat := ((3319792619029718648902103 : Rat) / (99 * 2 ^ 78))
def q11EdgeS004G028082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G028082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G028082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G028082P03AtanP1 : Rat := ((528153878945731282209 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G028082P03AtanP2 : Rat := ((278946519845422173383599171152679199919681 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G028082P03AtanP3 : Rat := ((147326686474772131300885660354864005673049752918602161944255329 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G028082P03AtanP4 : Rat := ((77811160933872506416277532217298579503542441125896743033202734457015918676851141761 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G028082P03AtanP5 : Rat := ((41096266472495314821498956317634913501351347422308570564199727347404991674790169515982400182256156230049 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G028082P03AtanP6 : Rat := ((21705152547635805644841283069992809271565420205595390708028445415605162285827668031549764993384995944916709401950064344898241 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G028082P03AtanH6_exact : hsum (-q11EdgeS004G028082P03AtanDown ^ 2) 6 0 = q11EdgeS004G028082P03AtanH6 := by
  have hBridge1 : q11EdgeS004G028082P03AtanDown = N3.frac (-22981598703) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-22981598703 : Int) * (-22981598703 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (528153878945731282209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G028082P03AtanDown * q11EdgeS004G028082P03AtanDown) = N3.frac (528153878945731282209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P03AtanDown ^ 2) = (q11EdgeS004G028082P03AtanDown * q11EdgeS004G028082P03AtanDown) := pow_two q11EdgeS004G028082P03AtanDown
  have hBridge8 : (q11EdgeS004G028082P03AtanDown ^ 2) = N3.frac (528153878945731282209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G028082P03AtanDown ^ 2)) = N3.frac (-528153878945731282209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (528153878945731282209) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G028082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G028082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G028082P03AtanH5_exact : hsum (-q11EdgeS004G028082P03AtanDown ^ 2) 5 1 = q11EdgeS004G028082P03AtanH5 := by
  have hBridge1 : q11EdgeS004G028082P03AtanDown = N3.frac (-22981598703) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-22981598703 : Int) * (-22981598703 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (528153878945731282209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G028082P03AtanDown * q11EdgeS004G028082P03AtanDown) = N3.frac (528153878945731282209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P03AtanDown ^ 2) = (q11EdgeS004G028082P03AtanDown * q11EdgeS004G028082P03AtanDown) := pow_two q11EdgeS004G028082P03AtanDown
  have hBridge8 : (q11EdgeS004G028082P03AtanDown ^ 2) = N3.frac (528153878945731282209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G028082P03AtanDown ^ 2)) = N3.frac (-528153878945731282209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (528153878945731282209) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G028082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G028082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-528153878945731282209 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G028082P03AtanDown ^ 2)) * q11EdgeS004G028082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G028082P03AtanDown ^ 2)) * q11EdgeS004G028082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G028082P03AtanDown ^ 2)) * q11EdgeS004G028082P03AtanH6)) = q11EdgeS004G028082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G028082P03AtanDown ^ 2) 5 0 q11EdgeS004G028082P03AtanH6 q11EdgeS004G028082P03AtanH5 q11EdgeS004G028082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_2f8097c3ee8e0661 : q11EdgeS004G028082P03AtanH4 = N3.frac (3319792619029718648902103) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G028082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082P03AtanH4_exact : hsum (-q11EdgeS004G028082P03AtanDown ^ 2) 4 2 = q11EdgeS004G028082P03AtanH4 := by
  have hBridge1 : q11EdgeS004G028082P03AtanDown = N3.frac (-22981598703) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-22981598703 : Int) * (-22981598703 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (528153878945731282209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G028082P03AtanDown * q11EdgeS004G028082P03AtanDown) = N3.frac (528153878945731282209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P03AtanDown ^ 2) = (q11EdgeS004G028082P03AtanDown * q11EdgeS004G028082P03AtanDown) := pow_two q11EdgeS004G028082P03AtanDown
  have hBridge8 : (q11EdgeS004G028082P03AtanDown ^ 2) = N3.frac (528153878945731282209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G028082P03AtanDown ^ 2)) = N3.frac (-528153878945731282209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (528153878945731282209) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G028082P03AtanH4 = N3.frac (3319792619029718648902103) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_2f8097c3ee8e0661
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G028082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-528153878945731282209 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-528153878945731282209 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G028082P03AtanDown ^ 2)) * q11EdgeS004G028082P03AtanH5) = N3.frac (-528153878945731282209) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-528153878945731282209 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3319792619029718648902103 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G028082P03AtanDown ^ 2)) * q11EdgeS004G028082P03AtanH5)) = N3.frac (3319792619029718648902103) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3319792619029718648902103 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3319792619029718648902103 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G028082P03AtanDown ^ 2)) * q11EdgeS004G028082P03AtanH5)) = q11EdgeS004G028082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G028082P03AtanDown ^ 2) 4 1 q11EdgeS004G028082P03AtanH5 q11EdgeS004G028082P03AtanH4 q11EdgeS004G028082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_29a63fae9ddf0be9 : q11EdgeS004G028082P03AtanH3 = N3.frac (1003418650171301125195754809882249356822104056775) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G028082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082P03AtanH3_exact : hsum (-q11EdgeS004G028082P03AtanDown ^ 2) 3 3 = q11EdgeS004G028082P03AtanH3 := by
  have hBridge1 : q11EdgeS004G028082P03AtanDown = N3.frac (-22981598703) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-22981598703 : Int) * (-22981598703 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (528153878945731282209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G028082P03AtanDown * q11EdgeS004G028082P03AtanDown) = N3.frac (528153878945731282209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P03AtanDown ^ 2) = (q11EdgeS004G028082P03AtanDown * q11EdgeS004G028082P03AtanDown) := pow_two q11EdgeS004G028082P03AtanDown
  have hBridge8 : (q11EdgeS004G028082P03AtanDown ^ 2) = N3.frac (528153878945731282209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G028082P03AtanDown ^ 2)) = N3.frac (-528153878945731282209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (528153878945731282209) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G028082P03AtanH3 = N3.frac (1003418650171301125195754809882249356822104056775) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_29a63fae9ddf0be9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G028082P03AtanH4 = N3.frac (3319792619029718648902103) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_2f8097c3ee8e0661
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-528153878945731282209 : Int) * (3319792619029718648902103 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-194817927670661581325501801456459884478509503 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G028082P03AtanDown ^ 2)) * q11EdgeS004G028082P03AtanH4) = N3.frac (-194817927670661581325501801456459884478509503) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-194817927670661581325501801456459884478509503 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1003418650171301125195754809882249356822104056775 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G028082P03AtanDown ^ 2)) * q11EdgeS004G028082P03AtanH4)) = N3.frac (1003418650171301125195754809882249356822104056775) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1003418650171301125195754809882249356822104056775 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1003418650171301125195754809882249356822104056775 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G028082P03AtanDown ^ 2)) * q11EdgeS004G028082P03AtanH4)) = q11EdgeS004G028082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G028082P03AtanDown ^ 2) 3 2 q11EdgeS004G028082P03AtanH4 q11EdgeS004G028082P03AtanH3 q11EdgeS004G028082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_dbb2d6a877f70350 : q11EdgeS004G028082P03AtanH2 = N3.frac (303298296792860190604131522195473628226675852831038663816738893501871899) (((55 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G028082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082P03AtanH2_exact : hsum (-q11EdgeS004G028082P03AtanDown ^ 2) 2 4 = q11EdgeS004G028082P03AtanH2 := by
  have hBridge1 : q11EdgeS004G028082P03AtanDown = N3.frac (-22981598703) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-22981598703 : Int) * (-22981598703 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (528153878945731282209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G028082P03AtanDown * q11EdgeS004G028082P03AtanDown) = N3.frac (528153878945731282209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P03AtanDown ^ 2) = (q11EdgeS004G028082P03AtanDown * q11EdgeS004G028082P03AtanDown) := pow_two q11EdgeS004G028082P03AtanDown
  have hBridge8 : (q11EdgeS004G028082P03AtanDown ^ 2) = N3.frac (528153878945731282209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G028082P03AtanDown ^ 2)) = N3.frac (-528153878945731282209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (528153878945731282209) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G028082P03AtanH2 = N3.frac (303298296792860190604131522195473628226675852831038663816738893501871899) (((55 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_dbb2d6a877f70350
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G028082P03AtanH3 = N3.frac (1003418650171301125195754809882249356822104056775) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_29a63fae9ddf0be9
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-528153878945731282209 : Int) * (1003418650171301125195754809882249356822104056775 : Int) * (((11 * 2 ^ 234 : Nat) : Int) : Int) = (-75708493184923208599547148943098336234588388891668922082434469059425 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G028082P03AtanDown ^ 2)) * q11EdgeS004G028082P03AtanH3) = N3.frac (-75708493184923208599547148943098336234588388891668922082434469059425) (((11 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 234 : Nat) : Int) + (-75708493184923208599547148943098336234588388891668922082434469059425 : Int) * 5) * (((55 * 2 ^ 234 : Nat) : Int) : Int) = (303298296792860190604131522195473628226675852831038663816738893501871899 : Int) * 5 * ((11 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G028082P03AtanDown ^ 2)) * q11EdgeS004G028082P03AtanH3)) = N3.frac (303298296792860190604131522195473628226675852831038663816738893501871899) (((55 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (303298296792860190604131522195473628226675852831038663816738893501871899 : Int) * ((55 * 2 ^ 234 : Nat) : Int) = (303298296792860190604131522195473628226675852831038663816738893501871899 : Int) * ((55 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G028082P03AtanDown ^ 2)) * q11EdgeS004G028082P03AtanH3)) = q11EdgeS004G028082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G028082P03AtanDown ^ 2) 2 3 q11EdgeS004G028082P03AtanH3 q11EdgeS004G028082P03AtanH2 q11EdgeS004G028082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_89dd2bfdece5f053 : q11EdgeS004G028082P03AtanH1 = N3.frac (458422900232846677236064118504446412392834451729420528908534323312311715576890814575446953630607) (((165 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G028082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082P03AtanH1_exact : hsum (-q11EdgeS004G028082P03AtanDown ^ 2) 1 5 = q11EdgeS004G028082P03AtanH1 := by
  have hBridge1 : q11EdgeS004G028082P03AtanDown = N3.frac (-22981598703) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-22981598703 : Int) * (-22981598703 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (528153878945731282209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G028082P03AtanDown * q11EdgeS004G028082P03AtanDown) = N3.frac (528153878945731282209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P03AtanDown ^ 2) = (q11EdgeS004G028082P03AtanDown * q11EdgeS004G028082P03AtanDown) := pow_two q11EdgeS004G028082P03AtanDown
  have hBridge8 : (q11EdgeS004G028082P03AtanDown ^ 2) = N3.frac (528153878945731282209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G028082P03AtanDown ^ 2)) = N3.frac (-528153878945731282209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (528153878945731282209) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G028082P03AtanH1 = N3.frac (458422900232846677236064118504446412392834451729420528908534323312311715576890814575446953630607) (((165 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_89dd2bfdece5f053
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G028082P03AtanH2 = N3.frac (303298296792860190604131522195473628226675852831038663816738893501871899) (((55 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_dbb2d6a877f70350
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((55 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-528153878945731282209 : Int) * (303298296792860190604131522195473628226675852831038663816738893501871899 : Int) * (((55 * 2 ^ 312 : Nat) : Int) : Int) = (-160188171928782759497108726806099909613449331880529878258465706081101211264559531182935744891 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((55 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G028082P03AtanDown ^ 2)) * q11EdgeS004G028082P03AtanH2) = N3.frac (-160188171928782759497108726806099909613449331880529878258465706081101211264559531182935744891) (((55 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((165 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 312 : Nat) : Int) + (-160188171928782759497108726806099909613449331880529878258465706081101211264559531182935744891 : Int) * 3) * (((165 * 2 ^ 312 : Nat) : Int) : Int) = (458422900232846677236064118504446412392834451729420528908534323312311715576890814575446953630607 : Int) * 3 * ((55 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G028082P03AtanDown ^ 2)) * q11EdgeS004G028082P03AtanH2)) = N3.frac (458422900232846677236064118504446412392834451729420528908534323312311715576890814575446953630607) (((165 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((165 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt31 : (((165 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt32 : (458422900232846677236064118504446412392834451729420528908534323312311715576890814575446953630607 : Int) * ((165 * 2 ^ 312 : Nat) : Int) = (458422900232846677236064118504446412392834451729420528908534323312311715576890814575446953630607 : Int) * ((165 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G028082P03AtanDown ^ 2)) * q11EdgeS004G028082P03AtanH2)) = q11EdgeS004G028082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G028082P03AtanDown ^ 2) 1 4 q11EdgeS004G028082P03AtanH2 q11EdgeS004G028082P03AtanH1 q11EdgeS004G028082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_1ff73665e5b4d8ec : q11EdgeS004G028082P03AtanH0 = N3.frac (138614355866990056842957947766383739585907945497320738080220063481449361184138245815635208317081128662315902883927668699) (((55 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G028082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082P03AtanH0_exact : hsum (-q11EdgeS004G028082P03AtanDown ^ 2) 0 6 = q11EdgeS004G028082P03AtanH0 := by
  have hBridge1 : q11EdgeS004G028082P03AtanDown = N3.frac (-22981598703) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-22981598703 : Int) * (-22981598703 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (528153878945731282209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G028082P03AtanDown * q11EdgeS004G028082P03AtanDown) = N3.frac (528153878945731282209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P03AtanDown ^ 2) = (q11EdgeS004G028082P03AtanDown * q11EdgeS004G028082P03AtanDown) := pow_two q11EdgeS004G028082P03AtanDown
  have hBridge8 : (q11EdgeS004G028082P03AtanDown ^ 2) = N3.frac (528153878945731282209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G028082P03AtanDown ^ 2)) = N3.frac (-528153878945731282209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (528153878945731282209) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G028082P03AtanH0 = N3.frac (138614355866990056842957947766383739585907945497320738080220063481449361184138245815635208317081128662315902883927668699) (((55 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1ff73665e5b4d8ec
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G028082P03AtanH1 = N3.frac (458422900232846677236064118504446412392834451729420528908534323312311715576890814575446953630607) (((165 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_89dd2bfdece5f053
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((165 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt22 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-528153878945731282209 : Int) * (458422900232846677236064118504446412392834451729420528908534323312311715576890814575446953630607 : Int) * (((55 * 2 ^ 390 : Nat) : Int) : Int) = (-80705944318509984264273386121781007972736734717634190957929301495579451531935536543008900113774393323427641952323621 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((165 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G028082P03AtanDown ^ 2)) * q11EdgeS004G028082P03AtanH1) = N3.frac (-80705944318509984264273386121781007972736734717634190957929301495579451531935536543008900113774393323427641952323621) (((55 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 390 : Nat) : Int) + (-80705944318509984264273386121781007972736734717634190957929301495579451531935536543008900113774393323427641952323621 : Int) * 1) * (((55 * 2 ^ 390 : Nat) : Int) : Int) = (138614355866990056842957947766383739585907945497320738080220063481449361184138245815635208317081128662315902883927668699 : Int) * 1 * ((55 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G028082P03AtanDown ^ 2)) * q11EdgeS004G028082P03AtanH1)) = N3.frac (138614355866990056842957947766383739585907945497320738080220063481449361184138245815635208317081128662315902883927668699) (((55 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (138614355866990056842957947766383739585907945497320738080220063481449361184138245815635208317081128662315902883927668699 : Int) * ((55 * 2 ^ 390 : Nat) : Int) = (138614355866990056842957947766383739585907945497320738080220063481449361184138245815635208317081128662315902883927668699 : Int) * ((55 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G028082P03AtanDown ^ 2)) * q11EdgeS004G028082P03AtanH1)) = q11EdgeS004G028082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G028082P03AtanDown ^ 2) 0 5 q11EdgeS004G028082P03AtanH1 q11EdgeS004G028082P03AtanH0 q11EdgeS004G028082P03AtanH1_exact hBridge33
theorem q11EdgeS004G028082P03AtanP0_exact : (q11EdgeS004G028082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G028082P03AtanP0 := by
  have hBridge1 : q11EdgeS004G028082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G028082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_4496bedea61522f1 : q11EdgeS004G028082P03AtanP1 = N3.frac (528153878945731282209) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G028082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082P03AtanP1_exact : (q11EdgeS004G028082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G028082P03AtanP1 := by
  have hBridge1 : q11EdgeS004G028082P03AtanP1 = N3.frac (528153878945731282209) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_4496bedea61522f1
  have hBridge2 : q11EdgeS004G028082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G028082P03AtanDown = N3.frac (-22981598703) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-22981598703 : Int) * (-22981598703 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (528153878945731282209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G028082P03AtanDown * q11EdgeS004G028082P03AtanDown) = N3.frac (528153878945731282209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082P03AtanDown ^ 2) = (q11EdgeS004G028082P03AtanDown * q11EdgeS004G028082P03AtanDown) := pow_two q11EdgeS004G028082P03AtanDown
  have hBridge10 : (q11EdgeS004G028082P03AtanDown ^ 2) = N3.frac (528153878945731282209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (528153878945731282209 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (528153878945731282209 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G028082P03AtanP0 * (q11EdgeS004G028082P03AtanDown ^ 2)) = N3.frac (528153878945731282209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (528153878945731282209 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (528153878945731282209 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G028082P03AtanP0 * (q11EdgeS004G028082P03AtanDown ^ 2)) = q11EdgeS004G028082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082P03AtanDown ^ 2) 0 q11EdgeS004G028082P03AtanP0 q11EdgeS004G028082P03AtanP1 q11EdgeS004G028082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_57329065a3b9c045 : q11EdgeS004G028082P03AtanP2 = N3.frac (278946519845422173383599171152679199919681) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G028082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082P03AtanP2_exact : (q11EdgeS004G028082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G028082P03AtanP2 := by
  have hBridge1 : q11EdgeS004G028082P03AtanP2 = N3.frac (278946519845422173383599171152679199919681) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_57329065a3b9c045
  have hBridge2 : q11EdgeS004G028082P03AtanP1 = N3.frac (528153878945731282209) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_4496bedea61522f1
  have hBridge3 : q11EdgeS004G028082P03AtanDown = N3.frac (-22981598703) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-22981598703 : Int) * (-22981598703 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (528153878945731282209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G028082P03AtanDown * q11EdgeS004G028082P03AtanDown) = N3.frac (528153878945731282209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082P03AtanDown ^ 2) = (q11EdgeS004G028082P03AtanDown * q11EdgeS004G028082P03AtanDown) := pow_two q11EdgeS004G028082P03AtanDown
  have hBridge10 : (q11EdgeS004G028082P03AtanDown ^ 2) = N3.frac (528153878945731282209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (528153878945731282209 : Int) * (528153878945731282209 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (278946519845422173383599171152679199919681 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G028082P03AtanP1 * (q11EdgeS004G028082P03AtanDown ^ 2)) = N3.frac (278946519845422173383599171152679199919681) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (278946519845422173383599171152679199919681 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (278946519845422173383599171152679199919681 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G028082P03AtanP1 * (q11EdgeS004G028082P03AtanDown ^ 2)) = q11EdgeS004G028082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082P03AtanDown ^ 2) 1 q11EdgeS004G028082P03AtanP1 q11EdgeS004G028082P03AtanP2 q11EdgeS004G028082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_9bb01007f4747a3e : q11EdgeS004G028082P03AtanP3 = N3.frac (147326686474772131300885660354864005673049752918602161944255329) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G028082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082P03AtanP3_exact : (q11EdgeS004G028082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G028082P03AtanP3 := by
  have hBridge1 : q11EdgeS004G028082P03AtanP3 = N3.frac (147326686474772131300885660354864005673049752918602161944255329) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_9bb01007f4747a3e
  have hBridge2 : q11EdgeS004G028082P03AtanP2 = N3.frac (278946519845422173383599171152679199919681) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_57329065a3b9c045
  have hBridge3 : q11EdgeS004G028082P03AtanDown = N3.frac (-22981598703) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-22981598703 : Int) * (-22981598703 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (528153878945731282209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G028082P03AtanDown * q11EdgeS004G028082P03AtanDown) = N3.frac (528153878945731282209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082P03AtanDown ^ 2) = (q11EdgeS004G028082P03AtanDown * q11EdgeS004G028082P03AtanDown) := pow_two q11EdgeS004G028082P03AtanDown
  have hBridge10 : (q11EdgeS004G028082P03AtanDown ^ 2) = N3.frac (528153878945731282209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (278946519845422173383599171152679199919681 : Int) * (528153878945731282209 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (147326686474772131300885660354864005673049752918602161944255329 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G028082P03AtanP2 * (q11EdgeS004G028082P03AtanDown ^ 2)) = N3.frac (147326686474772131300885660354864005673049752918602161944255329) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (147326686474772131300885660354864005673049752918602161944255329 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (147326686474772131300885660354864005673049752918602161944255329 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G028082P03AtanP2 * (q11EdgeS004G028082P03AtanDown ^ 2)) = q11EdgeS004G028082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082P03AtanDown ^ 2) 2 q11EdgeS004G028082P03AtanP2 q11EdgeS004G028082P03AtanP3 q11EdgeS004G028082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_24b5dd199f3eb4bf : q11EdgeS004G028082P03AtanP4 = N3.frac (77811160933872506416277532217298579503542441125896743033202734457015918676851141761) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G028082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082P03AtanP4_exact : (q11EdgeS004G028082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G028082P03AtanP4 := by
  have hBridge1 : q11EdgeS004G028082P03AtanP4 = N3.frac (77811160933872506416277532217298579503542441125896743033202734457015918676851141761) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_24b5dd199f3eb4bf
  have hBridge2 : q11EdgeS004G028082P03AtanP3 = N3.frac (147326686474772131300885660354864005673049752918602161944255329) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_9bb01007f4747a3e
  have hBridge3 : q11EdgeS004G028082P03AtanDown = N3.frac (-22981598703) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-22981598703 : Int) * (-22981598703 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (528153878945731282209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G028082P03AtanDown * q11EdgeS004G028082P03AtanDown) = N3.frac (528153878945731282209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082P03AtanDown ^ 2) = (q11EdgeS004G028082P03AtanDown * q11EdgeS004G028082P03AtanDown) := pow_two q11EdgeS004G028082P03AtanDown
  have hBridge10 : (q11EdgeS004G028082P03AtanDown ^ 2) = N3.frac (528153878945731282209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (147326686474772131300885660354864005673049752918602161944255329 : Int) * (528153878945731282209 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (77811160933872506416277532217298579503542441125896743033202734457015918676851141761 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G028082P03AtanP3 * (q11EdgeS004G028082P03AtanDown ^ 2)) = N3.frac (77811160933872506416277532217298579503542441125896743033202734457015918676851141761) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (77811160933872506416277532217298579503542441125896743033202734457015918676851141761 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (77811160933872506416277532217298579503542441125896743033202734457015918676851141761 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G028082P03AtanP3 * (q11EdgeS004G028082P03AtanDown ^ 2)) = q11EdgeS004G028082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082P03AtanDown ^ 2) 3 q11EdgeS004G028082P03AtanP3 q11EdgeS004G028082P03AtanP4 q11EdgeS004G028082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_21130a031d8b83a3 : q11EdgeS004G028082P03AtanP5 = N3.frac (41096266472495314821498956317634913501351347422308570564199727347404991674790169515982400182256156230049) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G028082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082P03AtanP5_exact : (q11EdgeS004G028082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G028082P03AtanP5 := by
  have hBridge1 : q11EdgeS004G028082P03AtanP5 = N3.frac (41096266472495314821498956317634913501351347422308570564199727347404991674790169515982400182256156230049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_21130a031d8b83a3
  have hBridge2 : q11EdgeS004G028082P03AtanP4 = N3.frac (77811160933872506416277532217298579503542441125896743033202734457015918676851141761) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_24b5dd199f3eb4bf
  have hBridge3 : q11EdgeS004G028082P03AtanDown = N3.frac (-22981598703) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-22981598703 : Int) * (-22981598703 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (528153878945731282209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G028082P03AtanDown * q11EdgeS004G028082P03AtanDown) = N3.frac (528153878945731282209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082P03AtanDown ^ 2) = (q11EdgeS004G028082P03AtanDown * q11EdgeS004G028082P03AtanDown) := pow_two q11EdgeS004G028082P03AtanDown
  have hBridge10 : (q11EdgeS004G028082P03AtanDown ^ 2) = N3.frac (528153878945731282209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (77811160933872506416277532217298579503542441125896743033202734457015918676851141761 : Int) * (528153878945731282209 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (41096266472495314821498956317634913501351347422308570564199727347404991674790169515982400182256156230049 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G028082P03AtanP4 * (q11EdgeS004G028082P03AtanDown ^ 2)) = N3.frac (41096266472495314821498956317634913501351347422308570564199727347404991674790169515982400182256156230049) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (41096266472495314821498956317634913501351347422308570564199727347404991674790169515982400182256156230049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (41096266472495314821498956317634913501351347422308570564199727347404991674790169515982400182256156230049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G028082P03AtanP4 * (q11EdgeS004G028082P03AtanDown ^ 2)) = q11EdgeS004G028082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082P03AtanDown ^ 2) 4 q11EdgeS004G028082P03AtanP4 q11EdgeS004G028082P03AtanP5 q11EdgeS004G028082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_16e3b4ec9425c28d : q11EdgeS004G028082P03AtanP6 = N3.frac (21705152547635805644841283069992809271565420205595390708028445415605162285827668031549764993384995944916709401950064344898241) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G028082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082P03AtanP6_exact : (q11EdgeS004G028082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G028082P03AtanP6 := by
  have hBridge1 : q11EdgeS004G028082P03AtanP6 = N3.frac (21705152547635805644841283069992809271565420205595390708028445415605162285827668031549764993384995944916709401950064344898241) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_16e3b4ec9425c28d
  have hBridge2 : q11EdgeS004G028082P03AtanP5 = N3.frac (41096266472495314821498956317634913501351347422308570564199727347404991674790169515982400182256156230049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_21130a031d8b83a3
  have hBridge3 : q11EdgeS004G028082P03AtanDown = N3.frac (-22981598703) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-22981598703 : Int) * (-22981598703 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (528153878945731282209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G028082P03AtanDown * q11EdgeS004G028082P03AtanDown) = N3.frac (528153878945731282209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082P03AtanDown ^ 2) = (q11EdgeS004G028082P03AtanDown * q11EdgeS004G028082P03AtanDown) := pow_two q11EdgeS004G028082P03AtanDown
  have hBridge10 : (q11EdgeS004G028082P03AtanDown ^ 2) = N3.frac (528153878945731282209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (41096266472495314821498956317634913501351347422308570564199727347404991674790169515982400182256156230049 : Int) * (528153878945731282209 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (21705152547635805644841283069992809271565420205595390708028445415605162285827668031549764993384995944916709401950064344898241 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G028082P03AtanP5 * (q11EdgeS004G028082P03AtanDown ^ 2)) = N3.frac (21705152547635805644841283069992809271565420205595390708028445415605162285827668031549764993384995944916709401950064344898241) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21705152547635805644841283069992809271565420205595390708028445415605162285827668031549764993384995944916709401950064344898241 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (21705152547635805644841283069992809271565420205595390708028445415605162285827668031549764993384995944916709401950064344898241 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G028082P03AtanP5 * (q11EdgeS004G028082P03AtanDown ^ 2)) = q11EdgeS004G028082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082P03AtanDown ^ 2) 5 q11EdgeS004G028082P03AtanP5 q11EdgeS004G028082P03AtanP6 q11EdgeS004G028082P03AtanP5_exact hBridge19
def q11EdgeS004G028082P03AtanSeries : QI := ⟨((-12516170254919742562344837574554965689239887518442891457320497319517952670919823247098918205448102892773438775178151288086819559337294535628889610722605849 : Rat) / (715 * 2 ^ 507)), ((-12516170254647275440400036925482794674995151381065955668075628067096203700208464640630575938305359223760206491799278826913974804944170902194749875791725799 : Rat) / (715 * 2 ^ 507))⟩
def q11EdgeS004G028082P03AtanShifted : QI := ⟨((17191347865663369399194133672862354713875262252389161552568256430309596997847879344018483933815500623867368212632078950124674418324421883094226744769882163308145395239479 : Rat) / (68187713623046875 * 2 ^ 507)), ((17191347865689353888849092527299880073809911076931264143477807701030613906516861795693565228084080057716335684921025026483020776025196832276060326527423770323015144961481 : Rat) / (68187713623046875 * 2 ^ 507))⟩
def q11EdgeS004G028082P03AtanPositive : QI := ⟨((27686684474147608478565048694227507189275702479329444247766810212444044207835316195627053315171220024994394152159388490401878962511300438400526533240167809816115791399479 : Rat) / (68187713623046875 * 2 ^ 507)), ((27686684474173592968362858762327492353718373193106882128827417334173410196367613669774591620208191933620066831724519959360499000580190954646055814364793648766601379575241 : Rat) / (68187713623046875 * 2 ^ 507))⟩
def q11EdgeS004G028082P03AtanValue : QI := ⟨((532754163115 : Rat) / 549755813888), ((133188540779 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_6c4a8f11cdb16211 : q11EdgeS004G028082P03AtanSeries.lo = N3.frac (-12516170254919742562344837574554965689239887518442891457320497319517952670919823247098918205448102892773438775178151288086819559337294535628889610722605849) (((715 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G028082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b2a36a27014d93ac : q11EdgeS004G028082P03AtanSeries.hi = N3.frac (-12516170254647275440400036925482794674995151381065955668075628067096203700208464640630575938305359223760206491799278826913974804944170902194749875791725799) (((715 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G028082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082P03AtanSeries_exact : atser q11EdgeS004G028082P03AtanRatio = q11EdgeS004G028082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G028082P03AtanRatio q11EdgeS004G028082P03AtanDown q11EdgeS004G028082P03AtanUp q11EdgeS004G028082P03AtanH0 q11EdgeS004G028082P03AtanP6 q11EdgeS004G028082P03AtanSeries
    q11EdgeS004G028082P03AtanDown_exact q11EdgeS004G028082P03AtanUp_exact q11EdgeS004G028082P03AtanH0_exact q11EdgeS004G028082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G028082P03AtanDown = N3.frac (-22981598703) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G028082P03AtanUp = N3.frac (-45963197405) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G028082P03AtanH0 = N3.frac (138614355866990056842957947766383739585907945497320738080220063481449361184138245815635208317081128662315902883927668699) (((55 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1ff73665e5b4d8ec
  have hBridge7 : q11EdgeS004G028082P03AtanP6 = N3.frac (21705152547635805644841283069992809271565420205595390708028445415605162285827668031549764993384995944916709401950064344898241) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_16e3b4ec9425c28d
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-22981598703 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22981598702 rfl
  have hBridge11 : q11EdgeS004G028082P03AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : (((55 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt15 : (-22981598703 : Int) * (138614355866990056842957947766383739585907945497320738080220063481449361184138245815635208317081128662315902883927668699 : Int) * (((55 * 2 ^ 429 : Nat) : Int) : Int) = (-3185579501009999130856018647071466296667791797318620964239388120859854303549570054209297280580966479211655278693546070518752097397 : Int) * 549755813888 * ((55 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G028082P03AtanDown * q11EdgeS004G028082P03AtanH0) = N3.frac (-3185579501009999130856018647071466296667791797318620964239388120859854303549570054209297280580966479211655278693546070518752097397) (((55 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G028082P03AtanDown) = N3.frac (22981598703) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-22981598703) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (22981598703 : Int) * (21705152547635805644841283069992809271565420205595390708028445415605162285827668031549764993384995944916709401950064344898241 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (498819105637164176723844509642202603774734235776561024438404772850377893548081650915378642251931426387358108234883504419479960032581423 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G028082P03AtanDown) * q11EdgeS004G028082P03AtanP6) = N3.frac (498819105637164176723844509642202603774734235776561024438404772850377893548081650915378642251931426387358108234883504419479960032581423) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (498819105637164176723844509642202603774734235776561024438404772850377893548081650915378642251931426387358108234883504419479960032581423 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (498819105637164176723844509642202603774734235776561024438404772850377893548081650915378642251931426387358108234883504419479960032581423 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G028082P03AtanDown) * q11EdgeS004G028082P03AtanP6) / (13 : Rat)) = N3.frac (498819105637164176723844509642202603774734235776561024438404772850377893548081650915378642251931426387358108234883504419479960032581423) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((55 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt33 : ((-3185579501009999130856018647071466296667791797318620964239388120859854303549570054209297280580966479211655278693546070518752097397 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (498819105637164176723844509642202603774734235776561024438404772850377893548081650915378642251931426387358108234883504419479960032581423 : Int) * ((55 * 2 ^ 429 : Nat) : Int)) * (((715 * 2 ^ 507 : Nat) : Int) : Int) = (-12516170254919742562344837574554965689239887518442891457320497319517952670919823247098918205448102892773438775178151288086819559337294535628889610722605849 : Int) * ((55 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G028082P03AtanDown * q11EdgeS004G028082P03AtanH0) - (((-q11EdgeS004G028082P03AtanDown) * q11EdgeS004G028082P03AtanP6) / (13 : Rat))) = N3.frac (-12516170254919742562344837574554965689239887518442891457320497319517952670919823247098918205448102892773438775178151288086819559337294535628889610722605849) (((715 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((55 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt38 : ((-3185579501009999130856018647071466296667791797318620964239388120859854303549570054209297280580966479211655278693546070518752097397 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (498819105637164176723844509642202603774734235776561024438404772850377893548081650915378642251931426387358108234883504419479960032581423 : Int) * ((55 * 2 ^ 429 : Nat) : Int)) * (((715 * 2 ^ 507 : Nat) : Int) : Int) = (-12516170254919742507474735954466906249616991457800605042099731384096239982695298233557349915159121292081788127465694385477427653500109049486094007138649319 : Int) * ((55 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G028082P03AtanDown * q11EdgeS004G028082P03AtanH0) + (((-q11EdgeS004G028082P03AtanDown) * q11EdgeS004G028082P03AtanP6) / (13 : Rat))) = N3.frac (-12516170254919742507474735954466906249616991457800605042099731384096239982695298233557349915159121292081788127465694385477427653500109049486094007138649319) (((715 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-45963197405 : Int) * 549755813888 - (-22981598703 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS004G028082P03AtanUp - q11EdgeS004G028082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt48 : ((-12516170254919742507474735954466906249616991457800605042099731384096239982695298233557349915159121292081788127465694385477427653500109049486094007138649319 : Int) * 1099511627776 + (1 : Int) * ((715 * 2 ^ 507 : Nat) : Int)) * (((715 * 2 ^ 507 : Nat) : Int) : Int) = (-12516170254647275440400036925482794674995151381065955668075628067096203700208464640630575938305359223760206491799278826913974804944170902194749875791725799 : Int) * ((715 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G028082P03AtanDown * q11EdgeS004G028082P03AtanH0) + (((-q11EdgeS004G028082P03AtanDown) * q11EdgeS004G028082P03AtanP6) / (13 : Rat))) + (q11EdgeS004G028082P03AtanUp - q11EdgeS004G028082P03AtanDown)) = N3.frac (-12516170254647275440400036925482794674995151381065955668075628067096203700208464640630575938305359223760206491799278826913974804944170902194749875791725799) (((715 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G028082P03AtanSeries.lo = N3.frac (-12516170254919742562344837574554965689239887518442891457320497319517952670919823247098918205448102892773438775178151288086819559337294535628889610722605849) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6c4a8f11cdb16211
  have hBridge53 : q11EdgeS004G028082P03AtanSeries.hi = N3.frac (-12516170254647275440400036925482794674995151381065955668075628067096203700208464640630575938305359223760206491799278826913974804944170902194749875791725799) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b2a36a27014d93ac
  have hInt54 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt55 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt56 : (-12516170254919742562344837574554965689239887518442891457320497319517952670919823247098918205448102892773438775178151288086819559337294535628889610722605849 : Int) * ((715 * 2 ^ 507 : Nat) : Int) = (-12516170254919742562344837574554965689239887518442891457320497319517952670919823247098918205448102892773438775178151288086819559337294535628889610722605849 : Int) * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G028082P03AtanDown * q11EdgeS004G028082P03AtanH0) - (((-q11EdgeS004G028082P03AtanDown) * q11EdgeS004G028082P03AtanP6) / (13 : Rat))) = q11EdgeS004G028082P03AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt59 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt60 : (-12516170254647275440400036925482794674995151381065955668075628067096203700208464640630575938305359223760206491799278826913974804944170902194749875791725799 : Int) * ((715 * 2 ^ 507 : Nat) : Int) = (-12516170254647275440400036925482794674995151381065955668075628067096203700208464640630575938305359223760206491799278826913974804944170902194749875791725799 : Int) * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G028082P03AtanDown * q11EdgeS004G028082P03AtanH0) + (((-q11EdgeS004G028082P03AtanDown) * q11EdgeS004G028082P03AtanP6) / (13 : Rat))) + (q11EdgeS004G028082P03AtanUp - q11EdgeS004G028082P03AtanDown)) = q11EdgeS004G028082P03AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_e380ed8db61669a9 : q11EdgeS004G028082P03AtanShifted.lo = N3.frac (17191347865663369399194133672862354713875262252389161552568256430309596997847879344018483933815500623867368212632078950124674418324421883094226744769882163308145395239479) (((68187713623046875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G028082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_54c81da96adb9094 : q11EdgeS004G028082P03AtanShifted.hi = N3.frac (17191347865689353888849092527299880073809911076931264143477807701030613906516861795693565228084080057716335684921025026483020776025196832276060326527423770323015144961481) (((68187713623046875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G028082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082P03AtanShifted_exact : atanS q11EdgeS004G028082P03AtanReduced = q11EdgeS004G028082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G028082P03AtanReduced q11EdgeS004G028082P03AtanRatio q11EdgeS004G028082P03AtanIndex q11EdgeS004G028082P03AtanSeries q11EdgeS004G028082P03AtanShifted
    q11EdgeS004G028082P03AtanIndex_exact q11EdgeS004G028082P03AtanRatio_exact q11EdgeS004G028082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G028082P03AtanSeries.lo = N3.frac (-12516170254919742562344837574554965689239887518442891457320497319517952670919823247098918205448102892773438775178151288086819559337294535628889610722605849) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6c4a8f11cdb16211
  have hBridge9 : q11EdgeS004G028082P03AtanSeries.hi = N3.frac (-12516170254647275440400036925482794674995151381065955668075628067096203700208464640630575938305359223760206491799278826913974804944170902194749875791725799) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b2a36a27014d93ac
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt12 : (((68187713623046875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt13 : ((643501108793284386802 : Int) * ((715 * 2 ^ 507 : Nat) : Int) + (-12516170254919742562344837574554965689239887518442891457320497319517952670919823247098918205448102892773438775178151288086819559337294535628889610722605849 : Int) * 1000000000000000000000) * (((68187713623046875 * 2 ^ 507 : Nat) : Int) : Int) = (17191347865663369399194133672862354713875262252389161552568256430309596997847879344018483933815500623867368212632078950124674418324421883094226744769882163308145395239479 : Int) * 1000000000000000000000 * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G028082P03AtanSeries.lo) = N3.frac (17191347865663369399194133672862354713875262252389161552568256430309596997847879344018483933815500623867368212632078950124674418324421883094226744769882163308145395239479) (((68187713623046875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt17 : (((68187713623046875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt18 : ((643501108793284386803 : Int) * ((715 * 2 ^ 507 : Nat) : Int) + (-12516170254647275440400036925482794674995151381065955668075628067096203700208464640630575938305359223760206491799278826913974804944170902194749875791725799 : Int) * 1000000000000000000000) * (((68187713623046875 * 2 ^ 507 : Nat) : Int) : Int) = (17191347865689353888849092527299880073809911076931264143477807701030613906516861795693565228084080057716335684921025026483020776025196832276060326527423770323015144961481 : Int) * 1000000000000000000000 * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G028082P03AtanSeries.hi) = N3.frac (17191347865689353888849092527299880073809911076931264143477807701030613906516861795693565228084080057716335684921025026483020776025196832276060326527423770323015144961481) (((68187713623046875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G028082P03AtanShifted.lo = N3.frac (17191347865663369399194133672862354713875262252389161552568256430309596997847879344018483933815500623867368212632078950124674418324421883094226744769882163308145395239479) (((68187713623046875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e380ed8db61669a9
  have hBridge21 : q11EdgeS004G028082P03AtanShifted.hi = N3.frac (17191347865689353888849092527299880073809911076931264143477807701030613906516861795693565228084080057716335684921025026483020776025196832276060326527423770323015144961481) (((68187713623046875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_54c81da96adb9094
  have hInt22 : (((68187713623046875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt23 : (((68187713623046875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt24 : (17191347865663369399194133672862354713875262252389161552568256430309596997847879344018483933815500623867368212632078950124674418324421883094226744769882163308145395239479 : Int) * ((68187713623046875 * 2 ^ 507 : Nat) : Int) = (17191347865663369399194133672862354713875262252389161552568256430309596997847879344018483933815500623867368212632078950124674418324421883094226744769882163308145395239479 : Int) * ((68187713623046875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G028082P03AtanSeries.lo) = q11EdgeS004G028082P03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((68187713623046875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt27 : (((68187713623046875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt28 : (17191347865689353888849092527299880073809911076931264143477807701030613906516861795693565228084080057716335684921025026483020776025196832276060326527423770323015144961481 : Int) * ((68187713623046875 * 2 ^ 507 : Nat) : Int) = (17191347865689353888849092527299880073809911076931264143477807701030613906516861795693565228084080057716335684921025026483020776025196832276060326527423770323015144961481 : Int) * ((68187713623046875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G028082P03AtanSeries.hi) = q11EdgeS004G028082P03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G028082P03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_f21c0a2ef1713ce3 : q11EdgeS004G028082P03AtanPositive.lo = N3.frac (27686684474147608478565048694227507189275702479329444247766810212444044207835316195627053315171220024994394152159388490401878962511300438400526533240167809816115791399479) (((68187713623046875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G028082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6ddab16c56315a27 : q11EdgeS004G028082P03AtanPositive.hi = N3.frac (27686684474173592968362858762327492353718373193106882128827417334173410196367613669774591620208191933620066831724519959360499000580190954646055814364793648766601379575241) (((68187713623046875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G028082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082P03AtanPositive_exact : atanP q11EdgeS004G028082P03AtanMagnitude = q11EdgeS004G028082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G028082P03AtanMagnitude q11EdgeS004G028082P03AtanReduced q11EdgeS004G028082P03AtanShifted q11EdgeS004G028082P03AtanPositive
    q11EdgeS004G028082P03AtanReduced_exact q11EdgeS004G028082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G028082P03AtanMagnitude = N3.frac (2003031482388481698399) (1375417587287500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1375417587287500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1375417587287499999999 rfl
  have hInt7 : (1 : Int) * 1375417587287500000000 < (2003031482388481698399 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 627613895100981698398 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G028082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G028082P03AtanShifted.lo = N3.frac (17191347865663369399194133672862354713875262252389161552568256430309596997847879344018483933815500623867368212632078950124674418324421883094226744769882163308145395239479) (((68187713623046875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e380ed8db61669a9
  have hBridge24 : q11EdgeS004G028082P03AtanShifted.hi = N3.frac (17191347865689353888849092527299880073809911076931264143477807701030613906516861795693565228084080057716335684921025026483020776025196832276060326527423770323015144961481) (((68187713623046875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_54c81da96adb9094
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((68187713623046875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt32 : (((68187713623046875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt33 : ((157079632679489661923 : Int) * ((68187713623046875 * 2 ^ 507 : Nat) : Int) - (17191347865689353888849092527299880073809911076931264143477807701030613906516861795693565228084080057716335684921025026483020776025196832276060326527423770323015144961481 : Int) * 100000000000000000000) * (((68187713623046875 * 2 ^ 507 : Nat) : Int) : Int) = (27686684474147608478565048694227507189275702479329444247766810212444044207835316195627053315171220024994394152159388490401878962511300438400526533240167809816115791399479 : Int) * 100000000000000000000 * ((68187713623046875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G028082P03AtanShifted.hi) = N3.frac (27686684474147608478565048694227507189275702479329444247766810212444044207835316195627053315171220024994394152159388490401878962511300438400526533240167809816115791399479) (((68187713623046875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((68187713623046875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt42 : (((68187713623046875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt43 : ((314159265358979323847 : Int) * ((68187713623046875 * 2 ^ 507 : Nat) : Int) - (17191347865663369399194133672862354713875262252389161552568256430309596997847879344018483933815500623867368212632078950124674418324421883094226744769882163308145395239479 : Int) * 200000000000000000000) * (((68187713623046875 * 2 ^ 507 : Nat) : Int) : Int) = (27686684474173592968362858762327492353718373193106882128827417334173410196367613669774591620208191933620066831724519959360499000580190954646055814364793648766601379575241 : Int) * 200000000000000000000 * ((68187713623046875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G028082P03AtanShifted.lo) = N3.frac (27686684474173592968362858762327492353718373193106882128827417334173410196367613669774591620208191933620066831724519959360499000580190954646055814364793648766601379575241) (((68187713623046875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G028082P03AtanPositive.lo = N3.frac (27686684474147608478565048694227507189275702479329444247766810212444044207835316195627053315171220024994394152159388490401878962511300438400526533240167809816115791399479) (((68187713623046875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f21c0a2ef1713ce3
  have hBridge46 : q11EdgeS004G028082P03AtanPositive.hi = N3.frac (27686684474173592968362858762327492353718373193106882128827417334173410196367613669774591620208191933620066831724519959360499000580190954646055814364793648766601379575241) (((68187713623046875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6ddab16c56315a27
  have hInt47 : (((68187713623046875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt48 : (((68187713623046875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt49 : (27686684474147608478565048694227507189275702479329444247766810212444044207835316195627053315171220024994394152159388490401878962511300438400526533240167809816115791399479 : Int) * ((68187713623046875 * 2 ^ 507 : Nat) : Int) = (27686684474147608478565048694227507189275702479329444247766810212444044207835316195627053315171220024994394152159388490401878962511300438400526533240167809816115791399479 : Int) * ((68187713623046875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G028082P03AtanShifted.hi) = q11EdgeS004G028082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((68187713623046875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt52 : (((68187713623046875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt53 : (27686684474173592968362858762327492353718373193106882128827417334173410196367613669774591620208191933620066831724519959360499000580190954646055814364793648766601379575241 : Int) * ((68187713623046875 * 2 ^ 507 : Nat) : Int) = (27686684474173592968362858762327492353718373193106882128827417334173410196367613669774591620208191933620066831724519959360499000580190954646055814364793648766601379575241 : Int) * ((68187713623046875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G028082P03AtanShifted.lo) = q11EdgeS004G028082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G028082P03AtanValue_exact : atanI q11EdgeS004G028082P03AtanArgument = q11EdgeS004G028082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G028082P03AtanArgument q11EdgeS004G028082P03AtanMagnitude q11EdgeS004G028082P03AtanPositive q11EdgeS004G028082P03AtanValue
    q11EdgeS004G028082P03AtanMagnitude_exact q11EdgeS004G028082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G028082P03AtanArgument = N3.frac (2003031482388481698399) (1375417587287500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1375417587287500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1375417587287499999999 rfl
  have hInt7 : (0 : Int) * 1375417587287500000000 ≤ (2003031482388481698399 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2003031482388481698399 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G028082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G028082P03AtanPositive.lo = N3.frac (27686684474147608478565048694227507189275702479329444247766810212444044207835316195627053315171220024994394152159388490401878962511300438400526533240167809816115791399479) (((68187713623046875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f21c0a2ef1713ce3
  have hBridge10 : q11EdgeS004G028082P03AtanPositive.hi = N3.frac (27686684474173592968362858762327492353718373193106882128827417334173410196367613669774591620208191933620066831724519959360499000580190954646055814364793648766601379575241) (((68187713623046875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6ddab16c56315a27
  have hInt11 : 0 < ((68187713623046875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 68187713623046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt12 : (1065508326230 : Int) * ((68187713623046875 * 2 ^ 507 : Nat) : Int) ≤ (27686684474147608478565048694227507189275702479329444247766810212444044207835316195627053315171220024994394152159388490401878962511300438400526533240167809816115791399479 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 8212691165513133021877808214685428462539069683247994783110254381722566182625363791542284090826397725139040233385204345491960791716315389597310093354265039339616368328704 rfl
  have hInt13 : (27686684474147608478565048694227507189275702479329444247766810212444044207835316195627053315171220024994394152159388490401878962511300438400526533240167809816115791399479 : Int) * 1099511627776 < ((1065508326230 : Int)+1) * ((68187713623046875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 20357551566978827879726569632381629567672100518421821189552750112768835971053131163798757364410680794915695840237909067247179081700530997525857597397734960660383631671295 rfl
  have hBridge14 : (rdn q11EdgeS004G028082P03AtanPositive.lo) = N3.frac (1065508326230) 1099511627776 := root129_rdn_cert (1065508326230 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((68187713623046875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 68187713623046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt16 : ((1065508326232 : Int)-1) * ((68187713623046875 * 2 ^ 507 : Nat) : Int) < (27686684474173592968362858762327492353718373193106882128827417334173410196367613669774591620208191933620066831724519959360499000580190954646055814364793648766601379575241 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 8212697107540185216969530045430282770522413869250596533920628078828908977959988590714245750588222176713657405896424576569720061750340974482610506000297560100471377494015 rfl
  have hInt17 : (27686684474173592968362858762327492353718373193106882128827417334173410196367613669774591620208191933620066831724519959360499000580190954646055814364793648766601379575241 : Int) * 1099511627776 ≤ (1065508326232 : Int) * ((68187713623046875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 20357545624951775684634847801636775259688756332419219438742376415662493175718506364626795704648856343341078667726688836169419811666505412640557184751702439899528622505984 rfl
  have hBridge18 : (rup q11EdgeS004G028082P03AtanPositive.hi) = N3.frac (1065508326232) 1099511627776 := root129_rup_cert (1065508326232 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G028082P03AtanValue.lo = N3.frac (532754163115) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G028082P03AtanValue.hi = N3.frac (133188540779) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1065508326230 : Int) * 549755813888 = (532754163115 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G028082P03AtanPositive.lo) = q11EdgeS004G028082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1065508326232 : Int) * 137438953472 = (133188540779 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G028082P03AtanPositive.hi) = q11EdgeS004G028082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G028082P03 : EV := ⟨⟨((175161568253 : Rat) / 1099511627776), ((87580784129 : Rat) / 549755813888)⟩, ⟨((1004817111059 : Rat) / 2199023255552), ((502408555531 : Rat) / 1099511627776)⟩, ⟨((532754163115 : Rat) / 549755813888), ((133188540779 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS004G028082P03AtU_exact : edge q11EdgeS004G028082P03U q11EdgeS004G028082Y = q11EdgeS004G028082P03 := by
  refine q11Edge082_exact q11EdgeS004G028082P03U q11EdgeS004G028082Y q11EdgeS004G028082P03LogArgument q11EdgeS004G028082P03AtanArgument q11EdgeS004G028082P03LogValue q11EdgeS004G028082P03AtanValue q11EdgeS004G028082P03
    q11EdgeS004G028082P03LogArgument_exact q11EdgeS004G028082P03AtanArgument_exact q11EdgeS004G028082P03LogValue_exact q11EdgeS004G028082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G028082P03U = N3.frac (2003031482388481698399) (1538594578962226911250) := rfl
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
  have hInt17 : 0 < (1538594578962226911250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1538594578962226911249 rfl
  have hInt18 : (0 : Int) * 1538594578962226911250 ≤ (2003031482388481698399 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2003031482388481698399 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G028082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1230875663169781529 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1230875663169781528 rfl
  have hInt22 : (0 : Int) * 1230875663169781529 ≤ (1100334069830000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1100334069830000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G028082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G028082P03LogValue.lo = N3.frac (1004817111059) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G028082P03LogValue.hi = N3.frac (502408555531) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1004817111059 : Int) * (2199023255552 : Int) = (1004817111059 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082P03LogValue.lo) = N3.frac (1004817111059) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (502408555531 : Int) * (1099511627776 : Int) = (502408555531 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082P03LogValue.hi) = N3.frac (502408555531) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G028082P03AtanValue.lo = N3.frac (532754163115) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G028082P03AtanValue.hi = N3.frac (133188540779) (137438953472) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1004817111059 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1194206144493 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082P03LogValue.lo) - (1 : Rat)) = N3.frac (-1194206144493) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1538594578962226911250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (3383405260004174952012720373760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2003031482388481698399 : Int) * (-1194206144493 : Int) * (3383405260004174952012720373760000 : Int) = (-2392032503881247159877162240766707 : Int) * 1538594578962226911250 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G028082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082P03LogValue.lo) - (1 : Rat))) = N3.frac (-2392032503881247159877162240766707) (3383405260004174952012720373760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1230875663169781529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (5286570718756523362519875584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1100334069830000000 : Int) * (532754163115 : Int) * (5286570718756523362519875584 : Int) = (4579746535306278283753515625 : Int) * 1230875663169781529 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G028082Y * q11EdgeS004G028082P03AtanValue.lo) = N3.frac (4579746535306278283753515625) (5286570718756523362519875584) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (3383405260004174952012720373760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (5286570718756523362519875584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (3383405260004174952012720373760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2392032503881247159877162240766707 : Int) * 5286570718756523362519875584 + (4579746535306278283753515625 : Int) * 3383405260004174952012720373760000) * (3383405260004174952012720373760000 : Int) = (539005278714770941725087759233293 : Int) * 3383405260004174952012720373760000 * 5286570718756523362519875584 := rfl
  have hBridge57 : ((q11EdgeS004G028082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G028082Y * q11EdgeS004G028082P03AtanValue.lo)) = N3.frac (539005278714770941725087759233293) (3383405260004174952012720373760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((502408555531 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-597103072245 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082P03LogValue.hi) - (1 : Rat)) = N3.frac (-597103072245) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1538594578962226911250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (338340526000417495201272037376000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2003031482388481698399 : Int) * (-597103072245 : Int) * (338340526000417495201272037376000 : Int) = (-239203250387523806542999679567151 : Int) * 1538594578962226911250 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G028082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082P03LogValue.hi) - (1 : Rat))) = N3.frac (-239203250387523806542999679567151) (338340526000417495201272037376000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1230875663169781529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1321642679689130840629968896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1100334069830000000 : Int) * (133188540779 : Int) * (1321642679689130840629968896 : Int) = (1144936633828718660918515625 : Int) * 1230875663169781529 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS004G028082Y * q11EdgeS004G028082P03AtanValue.hi) = N3.frac (1144936633828718660918515625) (1321642679689130840629968896) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (338340526000417495201272037376000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1321642679689130840629968896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (338340526000417495201272037376000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-239203250387523806542999679567151 : Int) * 1321642679689130840629968896 + (1144936633828718660918515625 : Int) * 338340526000417495201272037376000) * (338340526000417495201272037376000 : Int) = (53900527872628170652140320432849 : Int) * 338340526000417495201272037376000 * 1321642679689130840629968896 := rfl
  have hBridge77 : ((q11EdgeS004G028082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G028082Y * q11EdgeS004G028082P03AtanValue.hi)) = N3.frac (53900527872628170652140320432849) (338340526000417495201272037376000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (3383405260004174952012720373760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (175161568253 : Int) * 3383405260004174952012720373760000 ≤ (539005278714770941725087759233293 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1753861429206560178484449921466368 rfl
  have hInt80 : (539005278714770941725087759233293 : Int) * 1099511627776 < ((175161568253 : Int)+1) * 3383405260004174952012720373760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1629543830797614773528270452293631 rfl
  have hBridge81 : (rdn ((q11EdgeS004G028082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G028082Y * q11EdgeS004G028082P03AtanValue.lo))) = N3.frac (175161568253) 1099511627776 := root129_rdn_cert (175161568253 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (338340526000417495201272037376000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((175161568258 : Int)-1) * 338340526000417495201272037376000 < (53900527872628170652140320432849 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 87646012733333249422357717581823 rfl
  have hInt84 : (53900527872628170652140320432849 : Int) * 1099511627776 ≤ (175161568258 : Int) * 338340526000417495201272037376000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 250694513267084245778914319794176 rfl
  have hBridge85 : (rup ((q11EdgeS004G028082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G028082Y * q11EdgeS004G028082P03AtanValue.hi))) = N3.frac (175161568258) 1099511627776 := root129_rup_cert (175161568258 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G028082P03.g.lo = N3.frac (175161568253) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (175161568253 : Int) * 1099511627776 = (175161568253 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G028082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G028082Y * q11EdgeS004G028082P03AtanValue.lo))) = q11EdgeS004G028082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G028082P03.g.hi = N3.frac (87580784129) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (175161568258 : Int) * 549755813888 = (87580784129 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G028082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G028082Y * q11EdgeS004G028082P03AtanValue.hi))) = q11EdgeS004G028082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G028082P03.l.lo = N3.frac (1004817111059) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1004817111059 : Int) * 2199023255552 = (1004817111059 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082P03LogValue.lo) = q11EdgeS004G028082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G028082P03.l.hi = N3.frac (502408555531) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (502408555531 : Int) * 1099511627776 = (502408555531 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082P03LogValue.hi) = q11EdgeS004G028082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G028082P03.a.lo = N3.frac (532754163115) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (532754163115 : Int) * 549755813888 = (532754163115 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G028082P03AtanValue.lo = q11EdgeS004G028082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G028082P03.a.hi = N3.frac (133188540779) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (133188540779 : Int) * 137438953472 = (133188540779 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS004G028082P03AtanValue.hi = q11EdgeS004G028082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G028082P03_exact : edge (q11EdgeS004G028082X - pinnedEdge 3) q11EdgeS004G028082Y = q11EdgeS004G028082P03 := by
  rw [q11EdgeS004G028082P03U_exact]
  exact q11EdgeS004G028082P03AtU_exact

end Li2Lean.P0.Q11Data
end
