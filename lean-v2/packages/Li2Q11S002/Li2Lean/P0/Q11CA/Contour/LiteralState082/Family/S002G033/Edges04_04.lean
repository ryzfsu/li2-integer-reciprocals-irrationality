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
def q11EdgeS002G033082P04U : Rat := ((31462543548496901 : Rat) / 19218764272370000)
def q11EdgeS002G033082P04LogArgument : Rat := ((1004422821532961635845837383166301 : Rat) / 369360900156925575545416900000000)
def q11EdgeS002G033082P04AtanArgument : Rat := ((31462543548496901 : Rat) / 3811977832031250)
theorem q11EdgeS002G033082P04U_exact : q11EdgeS002G033082X - pinnedEdge 4 = q11EdgeS002G033082P04U := by
  have hBridge1 : q11EdgeS002G033082X = N3.frac (45876616752774401) (19218764272370000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((45876616752774401 : Int) * 32 - (24 : Int) * 19218764272370000) * (19218764272370000 : Int) = (31462543548496901 : Int) * 19218764272370000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G033082X - pinnedEdge 4) = N3.frac (31462543548496901) (19218764272370000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G033082P04U = N3.frac (31462543548496901) (19218764272370000) := rfl
  have hInt9 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (31462543548496901 : Int) * 19218764272370000 = (31462543548496901 : Int) * 19218764272370000 := rfl
  have hBridge12 : (q11EdgeS002G033082X - pinnedEdge 4) = q11EdgeS002G033082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G033082P04LogArgument_exact : q11EdgeS002G033082P04U ^ 2 + q11EdgeS002G033082Y ^ 2 = q11EdgeS002G033082P04LogArgument := by
  have hBridge1 : q11EdgeS002G033082P04U = N3.frac (31462543548496901) (19218764272370000) := rfl
  have hInt2 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (369360900156925575545416900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (31462543548496901 : Int) * (31462543548496901 : Int) * (369360900156925575545416900000000 : Int) = (989891646541063967007336406603801 : Int) * 19218764272370000 * 19218764272370000 := rfl
  have hBridge6 : (q11EdgeS002G033082P04U * q11EdgeS002G033082P04U) = N3.frac (989891646541063967007336406603801) (369360900156925575545416900000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P04U ^ 2) = (q11EdgeS002G033082P04U * q11EdgeS002G033082P04U) := pow_two q11EdgeS002G033082P04U
  have hBridge8 : (q11EdgeS002G033082P04U ^ 2) = N3.frac (989891646541063967007336406603801) (369360900156925575545416900000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((989891646541063967007336406603801 : Int) * 236390976100432368349066816 + (9299951994814508056640625 : Int) * 369360900156925575545416900000000) * (369360900156925575545416900000000 : Int) = (1004422821532961635845837383166301 : Int) * 369360900156925575545416900000000 * 236390976100432368349066816 := rfl
  have hBridge21 : ((q11EdgeS002G033082P04U ^ 2) + (q11EdgeS002G033082Y ^ 2)) = N3.frac (1004422821532961635845837383166301) (369360900156925575545416900000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G033082P04LogArgument = N3.frac (1004422821532961635845837383166301) (369360900156925575545416900000000) := rfl
  have hInt23 : (369360900156925575545416900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (369360900156925575545416900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1004422821532961635845837383166301 : Int) * 369360900156925575545416900000000 = (1004422821532961635845837383166301 : Int) * 369360900156925575545416900000000 := rfl
  have hBridge26 : ((q11EdgeS002G033082P04U ^ 2) + (q11EdgeS002G033082Y ^ 2)) = q11EdgeS002G033082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G033082P04AtanArgument_exact : q11EdgeS002G033082P04U / q11EdgeS002G033082Y = q11EdgeS002G033082P04AtanArgument := by
  have hBridge1 : q11EdgeS002G033082P04U = N3.frac (31462543548496901) (19218764272370000) := rfl
  have hBridge2 : q11EdgeS002G033082Y = N3.frac (3049582265625) (15375011417896) := rfl
  have hInt3 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15375011417896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3811977832031250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3049582265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (31462543548496901 : Int) * 15375011417896 * (3811977832031250 : Int) = (31462543548496901 : Int) * 19218764272370000 * (3049582265625 : Int) := rfl
  have hBridge8 : (q11EdgeS002G033082P04U / q11EdgeS002G033082Y) = N3.frac (31462543548496901) (3811977832031250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G033082P04AtanArgument = N3.frac (31462543548496901) (3811977832031250) := rfl
  have hInt10 : (3811977832031250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3811977832031250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (31462543548496901 : Int) * 3811977832031250 = (31462543548496901 : Int) * 3811977832031250 := rfl
  have hBridge13 : (q11EdgeS002G033082P04U / q11EdgeS002G033082Y) = q11EdgeS002G033082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G033082P04LogK : Int := 2
def q11EdgeS002G033082P04LogDown : Rat := ((186872543055 : Rat) / 274877906944)
def q11EdgeS002G033082P04LogUp : Rat := ((747490172221 : Rat) / 1099511627776)
def q11EdgeS002G033082P04LogY : Rat := ((-88005363889 : Rat) / 461750449999)
theorem q11EdgeS002G033082P04LogK_exact : logRed q11EdgeS002G033082P04LogArgument = q11EdgeS002G033082P04LogK := by
  have hBridge1 : q11EdgeS002G033082P04LogArgument = N3.frac (1004422821532961635845837383166301) (369360900156925575545416900000000) := rfl
  have hInt2 : (369360900156925575545416900000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-16740794006715231935095074476299 : Int) * 1004422821532961635845837383166301 + (45524135185351524885081154197140 : Int) * 369360900156925575545416900000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G033082P04LogArgument.num = (1004422821532961635845837383166301 : Int) ∧ q11EdgeS002G033082P04LogArgument.den = (369360900156925575545416900000000 : Nat) := N3.canonical hInt2 (-16740794006715231935095074476299) (45524135185351524885081154197140) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 109 ≤ 1004422821532961635845837383166301 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1004422821532961635845837383166301 : Nat) < 2 ^ (109 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1004422821532961635845837383166301 = 109 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 108 ≤ 369360900156925575545416900000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (369360900156925575545416900000000 : Nat) < 2 ^ (108 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 369360900156925575545416900000000 = 108 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (369360900156925575545416900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (738721800313851151090833800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1004422821532961635845837383166301 : Int) * 1 * (738721800313851151090833800000000 : Int) = (1004422821532961635845837383166301 : Int) * 369360900156925575545416900000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G033082P04LogArgument / pow2z (1 : Int)) = N3.frac (1004422821532961635845837383166301) (738721800313851151090833800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (738721800313851151090833800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 738721800313851151090833799999999 rfl
  have hInt41 : (4 : Int) * 738721800313851151090833800000000 < (1004422821532961635845837383166301 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 58381263343480303174176949498902 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G033082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (109 : Int) - 108 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G033082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G033082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1004422821532961635845837383166301 : Int) - (Nat.log2 369360900156925575545416900000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G033082P04LogArgument (1) he hBridge42
theorem q11EdgeS002G033082P04LogDown_exact : rdn (q11EdgeS002G033082P04LogArgument / pow2z q11EdgeS002G033082P04LogK) = q11EdgeS002G033082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G033082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G033082P04LogK]
  have hBridge8 : pow2z q11EdgeS002G033082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082P04LogArgument = N3.frac (1004422821532961635845837383166301) (369360900156925575545416900000000) := rfl
  have hInt10 : (369360900156925575545416900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1477443600627702302181667600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1004422821532961635845837383166301 : Int) * 1 * (1477443600627702302181667600000000 : Int) = (1004422821532961635845837383166301 : Int) * 369360900156925575545416900000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G033082P04LogArgument / pow2z q11EdgeS002G033082P04LogK) = N3.frac (1004422821532961635845837383166301) (1477443600627702302181667600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1477443600627702302181667600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (747490172220 : Int) * 1477443600627702302181667600000000 ≤ (1004422821532961635845837383166301 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 531297906351215708177761418776576 rfl
  have hInt18 : (1004422821532961635845837383166301 : Int) * 1099511627776 < ((747490172220 : Int)+1) * 1477443600627702302181667600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 946145694276486594003906181223423 rfl
  have hBridge19 : (rdn (q11EdgeS002G033082P04LogArgument / pow2z q11EdgeS002G033082P04LogK)) = N3.frac (747490172220) 1099511627776 := root129_rdn_cert (747490172220 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G033082P04LogDown = N3.frac (186872543055) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (747490172220 : Int) * 274877906944 = (186872543055 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G033082P04LogArgument / pow2z q11EdgeS002G033082P04LogK)) = q11EdgeS002G033082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G033082P04LogUp_exact : rup (q11EdgeS002G033082P04LogArgument / pow2z q11EdgeS002G033082P04LogK) = q11EdgeS002G033082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G033082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G033082P04LogK]
  have hBridge8 : pow2z q11EdgeS002G033082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082P04LogArgument = N3.frac (1004422821532961635845837383166301) (369360900156925575545416900000000) := rfl
  have hInt10 : (369360900156925575545416900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1477443600627702302181667600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1004422821532961635845837383166301 : Int) * 1 * (1477443600627702302181667600000000 : Int) = (1004422821532961635845837383166301 : Int) * 369360900156925575545416900000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G033082P04LogArgument / pow2z q11EdgeS002G033082P04LogK) = N3.frac (1004422821532961635845837383166301) (1477443600627702302181667600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1477443600627702302181667600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((747490172221 : Int)-1) * 1477443600627702302181667600000000 < (1004422821532961635845837383166301 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 531297906351215708177761418776575 rfl
  have hInt18 : (1004422821532961635845837383166301 : Int) * 1099511627776 ≤ (747490172221 : Int) * 1477443600627702302181667600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 946145694276486594003906181223424 rfl
  have hBridge19 : (rup (q11EdgeS002G033082P04LogArgument / pow2z q11EdgeS002G033082P04LogK)) = N3.frac (747490172221) 1099511627776 := root129_rup_cert (747490172221 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G033082P04LogUp = N3.frac (747490172221) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (747490172221 : Int) * 1099511627776 = (747490172221 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G033082P04LogArgument / pow2z q11EdgeS002G033082P04LogK)) = q11EdgeS002G033082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G033082P04LogY_exact : logCoordinate q11EdgeS002G033082P04LogDown = q11EdgeS002G033082P04LogY := by
  have hBridge1 : q11EdgeS002G033082P04LogDown = N3.frac (186872543055) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((186872543055 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-88005363889 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS002G033082P04LogDown - (1 : Rat)) = N3.frac (-88005363889) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((186872543055 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (461750449999 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS002G033082P04LogDown + (1 : Rat)) = N3.frac (461750449999) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (461750449999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (461750449999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-88005363889 : Int) * 274877906944 * (461750449999 : Int) = (-88005363889 : Int) * 274877906944 * (461750449999 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G033082P04LogDown - (1 : Rat)) / (q11EdgeS002G033082P04LogDown + (1 : Rat))) = N3.frac (-88005363889) (461750449999) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G033082P04LogDown = ((q11EdgeS002G033082P04LogDown - (1 : Rat)) / (q11EdgeS002G033082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G033082P04LogDown = N3.frac (-88005363889) (461750449999) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G033082P04LogY = N3.frac (-88005363889) (461750449999) := rfl
  have hInt23 : (461750449999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (461750449999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-88005363889 : Int) * 461750449999 = (-88005363889 : Int) * 461750449999 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G033082P04LogDown = q11EdgeS002G033082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G033082P04LogH0 : Rat := ((1545680528621316357227912002209672336548843016624573209221156742018075907218360618253153635750342382867189701816436046828 : Rat) / 1526780176484350747324461547505227084139629847268707263148380139483307775114610609317466636900247989116584950159407503465)
def q11EdgeS002G033082P04LogH1 : Rat := ((2440347142373920602551004481614951600418480708308782841304270265959893635850210890543100427362403 : Rat) / 7160805171765235715612823958383918450740045234794001460361274516981985470878123448346827526003465)
def q11EdgeS002G033082P04LogH2 : Rat := ((6896380995625464000792411007994707025647047467878159394965326431367861088 : Rat) / 33585143099023809843705235139880168013157940022917566989236550145644503465)
def q11EdgeS002G033082P04LogH3 : Rat := ((4631469875696105293860082270920616394429972708399 : Rat) / 31503771152144018680115072263837986912022752600693)
def q11EdgeS002G033082P04LogH4 : Rat := ((2415052755476186736938900 : Rat) / 21108134329353620910900099)
def q11EdgeS002G033082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G033082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G033082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G033082P04LogP1 : Rat := ((7744944073235305204321 : Rat) / 213213478074278999100001)
def q11EdgeS002G033082P04LogP2 : Rat := ((59984158697542680624159334418046547557071041 : Rat) / 45459987232531051486457535734253949367998200001)
def q11EdgeS002G033082P04LogP3 : Rat := ((464573954392539168682963347413560372734347798735495237710817168161 : Rat) / 9692681991060262581155912017281433770031151521765531598625266997300001)
def q11EdgeS002G033082P04LogP4 : Rat := ((3598099294651985219172015558151834463571459717729395362264251806879847557818998720823681 : Rat) / 2066610439181886209412070406460005324888901943663492484952748778349779356674783101975996400001)
def q11EdgeS002G033082P04LogP5 : Rat := ((27867077807027025010605239229157380250071219618378185389106741253378995550685834912727882194131766895120325601 : Rat) / 440629199562583188261027863637872174354871528793277709422331930586813210711287333136354007763419333078379494995500001)
def q11EdgeS002G033082P04LogP6 : Rat := ((215828959099921063543921508440298783960686312111647547208961596994335221451282452372092163757102972918543571581748144866423352121921 : Rat) / 93948084179823936151205800324856040645045255889876066685834615726629273861769009437569095225564987985355292740533463719775755457823994600001)
theorem q11EdgeS002G033082P04LogH6_exact : hsum (q11EdgeS002G033082P04LogY ^ 2) 6 0 = q11EdgeS002G033082P04LogH6 := by
  have hBridge1 : q11EdgeS002G033082P04LogY = N3.frac (-88005363889) (461750449999) := rfl
  have hInt2 : (461750449999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (461750449999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (213213478074278999100001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-88005363889 : Int) * (-88005363889 : Int) * (213213478074278999100001 : Int) = (7744944073235305204321 : Int) * 461750449999 * 461750449999 := rfl
  have hBridge6 : (q11EdgeS002G033082P04LogY * q11EdgeS002G033082P04LogY) = N3.frac (7744944073235305204321) (213213478074278999100001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P04LogY ^ 2) = (q11EdgeS002G033082P04LogY * q11EdgeS002G033082P04LogY) := pow_two q11EdgeS002G033082P04LogY
  have hBridge8 : (q11EdgeS002G033082P04LogY ^ 2) = N3.frac (7744944073235305204321) (213213478074278999100001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G033082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G033082P04LogH5_exact : hsum (q11EdgeS002G033082P04LogY ^ 2) 5 1 = q11EdgeS002G033082P04LogH5 := by
  have hBridge1 : q11EdgeS002G033082P04LogY = N3.frac (-88005363889) (461750449999) := rfl
  have hInt2 : (461750449999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (461750449999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (213213478074278999100001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-88005363889 : Int) * (-88005363889 : Int) * (213213478074278999100001 : Int) = (7744944073235305204321 : Int) * 461750449999 * 461750449999 := rfl
  have hBridge6 : (q11EdgeS002G033082P04LogY * q11EdgeS002G033082P04LogY) = N3.frac (7744944073235305204321) (213213478074278999100001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P04LogY ^ 2) = (q11EdgeS002G033082P04LogY * q11EdgeS002G033082P04LogY) := pow_two q11EdgeS002G033082P04LogY
  have hBridge8 : (q11EdgeS002G033082P04LogY ^ 2) = N3.frac (7744944073235305204321) (213213478074278999100001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G033082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (213213478074278999100001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7744944073235305204321 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 213213478074278999100001 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G033082P04LogY ^ 2) * q11EdgeS002G033082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G033082P04LogY ^ 2) * q11EdgeS002G033082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G033082P04LogY ^ 2) * q11EdgeS002G033082P04LogH6)) = q11EdgeS002G033082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G033082P04LogY ^ 2) 5 0 q11EdgeS002G033082P04LogH6 q11EdgeS002G033082P04LogH5 q11EdgeS002G033082P04LogH6_exact hBridge32
theorem q11EdgeS002G033082P04LogH4_exact : hsum (q11EdgeS002G033082P04LogY ^ 2) 4 2 = q11EdgeS002G033082P04LogH4 := by
  have hBridge1 : q11EdgeS002G033082P04LogY = N3.frac (-88005363889) (461750449999) := rfl
  have hInt2 : (461750449999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (461750449999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (213213478074278999100001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-88005363889 : Int) * (-88005363889 : Int) * (213213478074278999100001 : Int) = (7744944073235305204321 : Int) * 461750449999 * 461750449999 := rfl
  have hBridge6 : (q11EdgeS002G033082P04LogY * q11EdgeS002G033082P04LogY) = N3.frac (7744944073235305204321) (213213478074278999100001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P04LogY ^ 2) = (q11EdgeS002G033082P04LogY * q11EdgeS002G033082P04LogY) := pow_two q11EdgeS002G033082P04LogY
  have hBridge8 : (q11EdgeS002G033082P04LogY ^ 2) = N3.frac (7744944073235305204321) (213213478074278999100001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082P04LogH4 = N3.frac (2415052755476186736938900) (21108134329353620910900099) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G033082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (213213478074278999100001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2345348258817068990100011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7744944073235305204321 : Int) * (1 : Int) * (2345348258817068990100011 : Int) = (7744944073235305204321 : Int) * 213213478074278999100001 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G033082P04LogY ^ 2) * q11EdgeS002G033082P04LogH5) = N3.frac (7744944073235305204321) (2345348258817068990100011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2345348258817068990100011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (21108134329353620910900099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2345348258817068990100011 + (7744944073235305204321 : Int) * 9) * (21108134329353620910900099 : Int) = (2415052755476186736938900 : Int) * 9 * 2345348258817068990100011 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G033082P04LogY ^ 2) * q11EdgeS002G033082P04LogH5)) = N3.frac (2415052755476186736938900) (21108134329353620910900099) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (21108134329353620910900099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21108134329353620910900099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2415052755476186736938900 : Int) * 21108134329353620910900099 = (2415052755476186736938900 : Int) * 21108134329353620910900099 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G033082P04LogY ^ 2) * q11EdgeS002G033082P04LogH5)) = q11EdgeS002G033082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G033082P04LogY ^ 2) 4 1 q11EdgeS002G033082P04LogH5 q11EdgeS002G033082P04LogH4 q11EdgeS002G033082P04LogH5_exact hBridge32
theorem q11EdgeS002G033082P04LogH3_exact : hsum (q11EdgeS002G033082P04LogY ^ 2) 3 3 = q11EdgeS002G033082P04LogH3 := by
  have hBridge1 : q11EdgeS002G033082P04LogY = N3.frac (-88005363889) (461750449999) := rfl
  have hInt2 : (461750449999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (461750449999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (213213478074278999100001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-88005363889 : Int) * (-88005363889 : Int) * (213213478074278999100001 : Int) = (7744944073235305204321 : Int) * 461750449999 * 461750449999 := rfl
  have hBridge6 : (q11EdgeS002G033082P04LogY * q11EdgeS002G033082P04LogY) = N3.frac (7744944073235305204321) (213213478074278999100001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P04LogY ^ 2) = (q11EdgeS002G033082P04LogY * q11EdgeS002G033082P04LogY) := pow_two q11EdgeS002G033082P04LogY
  have hBridge8 : (q11EdgeS002G033082P04LogY ^ 2) = N3.frac (7744944073235305204321) (213213478074278999100001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082P04LogH3 = N3.frac (4631469875696105293860082270920616394429972708399) (31503771152144018680115072263837986912022752600693) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G033082P04LogH4 = N3.frac (2415052755476186736938900) (21108134329353620910900099) := rfl
  have hInt19 : (213213478074278999100001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (21108134329353620910900099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4500538736020574097159296037691140987431821800099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7744944073235305204321 : Int) * (2415052755476186736938900 : Int) * (4500538736020574097159296037691140987431821800099 : Int) = (18704448525075885242969461889925058142592986900 : Int) * 213213478074278999100001 * 21108134329353620910900099 := rfl
  have hBridge23 : ((q11EdgeS002G033082P04LogY ^ 2) * q11EdgeS002G033082P04LogH4) = N3.frac (18704448525075885242969461889925058142592986900) (4500538736020574097159296037691140987431821800099) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4500538736020574097159296037691140987431821800099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (31503771152144018680115072263837986912022752600693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4500538736020574097159296037691140987431821800099 + (18704448525075885242969461889925058142592986900 : Int) * 7) * (31503771152144018680115072263837986912022752600693 : Int) = (4631469875696105293860082270920616394429972708399 : Int) * 7 * 4500538736020574097159296037691140987431821800099 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G033082P04LogY ^ 2) * q11EdgeS002G033082P04LogH4)) = N3.frac (4631469875696105293860082270920616394429972708399) (31503771152144018680115072263837986912022752600693) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (31503771152144018680115072263837986912022752600693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (31503771152144018680115072263837986912022752600693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4631469875696105293860082270920616394429972708399 : Int) * 31503771152144018680115072263837986912022752600693 = (4631469875696105293860082270920616394429972708399 : Int) * 31503771152144018680115072263837986912022752600693 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G033082P04LogY ^ 2) * q11EdgeS002G033082P04LogH4)) = q11EdgeS002G033082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G033082P04LogY ^ 2) 3 2 q11EdgeS002G033082P04LogH4 q11EdgeS002G033082P04LogH3 q11EdgeS002G033082P04LogH4_exact hBridge32
theorem q11EdgeS002G033082P04LogH2_exact : hsum (q11EdgeS002G033082P04LogY ^ 2) 2 4 = q11EdgeS002G033082P04LogH2 := by
  have hBridge1 : q11EdgeS002G033082P04LogY = N3.frac (-88005363889) (461750449999) := rfl
  have hInt2 : (461750449999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (461750449999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (213213478074278999100001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-88005363889 : Int) * (-88005363889 : Int) * (213213478074278999100001 : Int) = (7744944073235305204321 : Int) * 461750449999 * 461750449999 := rfl
  have hBridge6 : (q11EdgeS002G033082P04LogY * q11EdgeS002G033082P04LogY) = N3.frac (7744944073235305204321) (213213478074278999100001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P04LogY ^ 2) = (q11EdgeS002G033082P04LogY * q11EdgeS002G033082P04LogY) := pow_two q11EdgeS002G033082P04LogY
  have hBridge8 : (q11EdgeS002G033082P04LogY ^ 2) = N3.frac (7744944073235305204321) (213213478074278999100001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082P04LogH2 = N3.frac (6896380995625464000792411007994707025647047467878159394965326431367861088) (33585143099023809843705235139880168013157940022917566989236550145644503465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G033082P04LogH3 = N3.frac (4631469875696105293860082270920616394429972708399) (31503771152144018680115072263837986912022752600693) := rfl
  have hInt19 : (213213478074278999100001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (31503771152144018680115072263837986912022752600693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6717028619804761968741047027976033602631588004583513397847310029128900693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7744944073235305204321 : Int) * (4631469875696105293860082270920616394429972708399 : Int) * (6717028619804761968741047027976033602631588004583513397847310029128900693 : Int) = (35870475164140406410272796003734684603091892658929199423603280447792079 : Int) * 213213478074278999100001 * 31503771152144018680115072263837986912022752600693 := rfl
  have hBridge23 : ((q11EdgeS002G033082P04LogY ^ 2) * q11EdgeS002G033082P04LogH3) = N3.frac (35870475164140406410272796003734684603091892658929199423603280447792079) (6717028619804761968741047027976033602631588004583513397847310029128900693) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6717028619804761968741047027976033602631588004583513397847310029128900693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (33585143099023809843705235139880168013157940022917566989236550145644503465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6717028619804761968741047027976033602631588004583513397847310029128900693 + (35870475164140406410272796003734684603091892658929199423603280447792079 : Int) * 5) * (33585143099023809843705235139880168013157940022917566989236550145644503465 : Int) = (6896380995625464000792411007994707025647047467878159394965326431367861088 : Int) * 5 * 6717028619804761968741047027976033602631588004583513397847310029128900693 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G033082P04LogY ^ 2) * q11EdgeS002G033082P04LogH3)) = N3.frac (6896380995625464000792411007994707025647047467878159394965326431367861088) (33585143099023809843705235139880168013157940022917566989236550145644503465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (33585143099023809843705235139880168013157940022917566989236550145644503465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (33585143099023809843705235139880168013157940022917566989236550145644503465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6896380995625464000792411007994707025647047467878159394965326431367861088 : Int) * 33585143099023809843705235139880168013157940022917566989236550145644503465 = (6896380995625464000792411007994707025647047467878159394965326431367861088 : Int) * 33585143099023809843705235139880168013157940022917566989236550145644503465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G033082P04LogY ^ 2) * q11EdgeS002G033082P04LogH3)) = q11EdgeS002G033082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G033082P04LogY ^ 2) 2 3 q11EdgeS002G033082P04LogH3 q11EdgeS002G033082P04LogH2 q11EdgeS002G033082P04LogH3_exact hBridge32
theorem q11EdgeS002G033082P04LogH1_exact : hsum (q11EdgeS002G033082P04LogY ^ 2) 1 5 = q11EdgeS002G033082P04LogH1 := by
  have hBridge1 : q11EdgeS002G033082P04LogY = N3.frac (-88005363889) (461750449999) := rfl
  have hInt2 : (461750449999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (461750449999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (213213478074278999100001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-88005363889 : Int) * (-88005363889 : Int) * (213213478074278999100001 : Int) = (7744944073235305204321 : Int) * 461750449999 * 461750449999 := rfl
  have hBridge6 : (q11EdgeS002G033082P04LogY * q11EdgeS002G033082P04LogY) = N3.frac (7744944073235305204321) (213213478074278999100001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P04LogY ^ 2) = (q11EdgeS002G033082P04LogY * q11EdgeS002G033082P04LogY) := pow_two q11EdgeS002G033082P04LogY
  have hBridge8 : (q11EdgeS002G033082P04LogY ^ 2) = N3.frac (7744944073235305204321) (213213478074278999100001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082P04LogH1 = N3.frac (2440347142373920602551004481614951600418480708308782841304270265959893635850210890543100427362403) (7160805171765235715612823958383918450740045234794001460361274516981985470878123448346827526003465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G033082P04LogH2 = N3.frac (6896380995625464000792411007994707025647047467878159394965326431367861088) (33585143099023809843705235139880168013157940022917566989236550145644503465) := rfl
  have hInt19 : (213213478074278999100001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (33585143099023809843705235139880168013157940022917566989236550145644503465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7160805171765235715612823958383918450740045234794001460361274516981985470878123448346827526003465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7744944073235305204321 : Int) * (6896380995625464000792411007994707025647047467878159394965326431367861088 : Int) * (7160805171765235715612823958383918450740045234794001460361274516981985470878123448346827526003465 : Int) = (53412085118842030680063162153645450171798963377449021183845426965898478890836407760824585361248 : Int) * 213213478074278999100001 * 33585143099023809843705235139880168013157940022917566989236550145644503465 := rfl
  have hBridge23 : ((q11EdgeS002G033082P04LogY ^ 2) * q11EdgeS002G033082P04LogH2) = N3.frac (53412085118842030680063162153645450171798963377449021183845426965898478890836407760824585361248) (7160805171765235715612823958383918450740045234794001460361274516981985470878123448346827526003465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7160805171765235715612823958383918450740045234794001460361274516981985470878123448346827526003465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7160805171765235715612823958383918450740045234794001460361274516981985470878123448346827526003465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7160805171765235715612823958383918450740045234794001460361274516981985470878123448346827526003465 + (53412085118842030680063162153645450171798963377449021183845426965898478890836407760824585361248 : Int) * 3) * (7160805171765235715612823958383918450740045234794001460361274516981985470878123448346827526003465 : Int) = (2440347142373920602551004481614951600418480708308782841304270265959893635850210890543100427362403 : Int) * 3 * 7160805171765235715612823958383918450740045234794001460361274516981985470878123448346827526003465 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G033082P04LogY ^ 2) * q11EdgeS002G033082P04LogH2)) = N3.frac (2440347142373920602551004481614951600418480708308782841304270265959893635850210890543100427362403) (7160805171765235715612823958383918450740045234794001460361274516981985470878123448346827526003465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7160805171765235715612823958383918450740045234794001460361274516981985470878123448346827526003465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7160805171765235715612823958383918450740045234794001460361274516981985470878123448346827526003465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2440347142373920602551004481614951600418480708308782841304270265959893635850210890543100427362403 : Int) * 7160805171765235715612823958383918450740045234794001460361274516981985470878123448346827526003465 = (2440347142373920602551004481614951600418480708308782841304270265959893635850210890543100427362403 : Int) * 7160805171765235715612823958383918450740045234794001460361274516981985470878123448346827526003465 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G033082P04LogY ^ 2) * q11EdgeS002G033082P04LogH2)) = q11EdgeS002G033082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G033082P04LogY ^ 2) 1 4 q11EdgeS002G033082P04LogH2 q11EdgeS002G033082P04LogH1 q11EdgeS002G033082P04LogH2_exact hBridge32
theorem q11EdgeS002G033082P04LogH0_exact : hsum (q11EdgeS002G033082P04LogY ^ 2) 0 6 = q11EdgeS002G033082P04LogH0 := by
  have hBridge1 : q11EdgeS002G033082P04LogY = N3.frac (-88005363889) (461750449999) := rfl
  have hInt2 : (461750449999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (461750449999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (213213478074278999100001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-88005363889 : Int) * (-88005363889 : Int) * (213213478074278999100001 : Int) = (7744944073235305204321 : Int) * 461750449999 * 461750449999 := rfl
  have hBridge6 : (q11EdgeS002G033082P04LogY * q11EdgeS002G033082P04LogY) = N3.frac (7744944073235305204321) (213213478074278999100001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P04LogY ^ 2) = (q11EdgeS002G033082P04LogY * q11EdgeS002G033082P04LogY) := pow_two q11EdgeS002G033082P04LogY
  have hBridge8 : (q11EdgeS002G033082P04LogY ^ 2) = N3.frac (7744944073235305204321) (213213478074278999100001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082P04LogH0 = N3.frac (1545680528621316357227912002209672336548843016624573209221156742018075907218360618253153635750342382867189701816436046828) (1526780176484350747324461547505227084139629847268707263148380139483307775114610609317466636900247989116584950159407503465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G033082P04LogH1 = N3.frac (2440347142373920602551004481614951600418480708308782841304270265959893635850210890543100427362403) (7160805171765235715612823958383918450740045234794001460361274516981985470878123448346827526003465) := rfl
  have hInt19 : (213213478074278999100001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7160805171765235715612823958383918450740045234794001460361274516981985470878123448346827526003465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1526780176484350747324461547505227084139629847268707263148380139483307775114610609317466636900247989116584950159407503465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7744944073235305204321 : Int) * (2440347142373920602551004481614951600418480708308782841304270265959893635850210890543100427362403 : Int) * (1526780176484350747324461547505227084139629847268707263148380139483307775114610609317466636900247989116584950159407503465 : Int) = (18900352136965609903450454704445252409213169355865946072776602534768132103750008935686998850094393750604751657028543363 : Int) * 213213478074278999100001 * 7160805171765235715612823958383918450740045234794001460361274516981985470878123448346827526003465 := rfl
  have hBridge23 : ((q11EdgeS002G033082P04LogY ^ 2) * q11EdgeS002G033082P04LogH1) = N3.frac (18900352136965609903450454704445252409213169355865946072776602534768132103750008935686998850094393750604751657028543363) (1526780176484350747324461547505227084139629847268707263148380139483307775114610609317466636900247989116584950159407503465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1526780176484350747324461547505227084139629847268707263148380139483307775114610609317466636900247989116584950159407503465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1526780176484350747324461547505227084139629847268707263148380139483307775114610609317466636900247989116584950159407503465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1526780176484350747324461547505227084139629847268707263148380139483307775114610609317466636900247989116584950159407503465 + (18900352136965609903450454704445252409213169355865946072776602534768132103750008935686998850094393750604751657028543363 : Int) * 1) * (1526780176484350747324461547505227084139629847268707263148380139483307775114610609317466636900247989116584950159407503465 : Int) = (1545680528621316357227912002209672336548843016624573209221156742018075907218360618253153635750342382867189701816436046828 : Int) * 1 * 1526780176484350747324461547505227084139629847268707263148380139483307775114610609317466636900247989116584950159407503465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G033082P04LogY ^ 2) * q11EdgeS002G033082P04LogH1)) = N3.frac (1545680528621316357227912002209672336548843016624573209221156742018075907218360618253153635750342382867189701816436046828) (1526780176484350747324461547505227084139629847268707263148380139483307775114610609317466636900247989116584950159407503465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1526780176484350747324461547505227084139629847268707263148380139483307775114610609317466636900247989116584950159407503465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1526780176484350747324461547505227084139629847268707263148380139483307775114610609317466636900247989116584950159407503465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1545680528621316357227912002209672336548843016624573209221156742018075907218360618253153635750342382867189701816436046828 : Int) * 1526780176484350747324461547505227084139629847268707263148380139483307775114610609317466636900247989116584950159407503465 = (1545680528621316357227912002209672336548843016624573209221156742018075907218360618253153635750342382867189701816436046828 : Int) * 1526780176484350747324461547505227084139629847268707263148380139483307775114610609317466636900247989116584950159407503465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G033082P04LogY ^ 2) * q11EdgeS002G033082P04LogH1)) = q11EdgeS002G033082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G033082P04LogY ^ 2) 0 5 q11EdgeS002G033082P04LogH1 q11EdgeS002G033082P04LogH0 q11EdgeS002G033082P04LogH1_exact hBridge32
theorem q11EdgeS002G033082P04LogP0_exact : (q11EdgeS002G033082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G033082P04LogP0 := by
  have hBridge1 : q11EdgeS002G033082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G033082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G033082P04LogP1_exact : (q11EdgeS002G033082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G033082P04LogP1 := by
  have hBridge1 : q11EdgeS002G033082P04LogP1 = N3.frac (7744944073235305204321) (213213478074278999100001) := rfl
  have hBridge2 : q11EdgeS002G033082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G033082P04LogY = N3.frac (-88005363889) (461750449999) := rfl
  have hInt4 : (461750449999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (461750449999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (213213478074278999100001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-88005363889 : Int) * (-88005363889 : Int) * (213213478074278999100001 : Int) = (7744944073235305204321 : Int) * 461750449999 * 461750449999 := rfl
  have hBridge8 : (q11EdgeS002G033082P04LogY * q11EdgeS002G033082P04LogY) = N3.frac (7744944073235305204321) (213213478074278999100001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082P04LogY ^ 2) = (q11EdgeS002G033082P04LogY * q11EdgeS002G033082P04LogY) := pow_two q11EdgeS002G033082P04LogY
  have hBridge10 : (q11EdgeS002G033082P04LogY ^ 2) = N3.frac (7744944073235305204321) (213213478074278999100001) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (213213478074278999100001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (213213478074278999100001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (7744944073235305204321 : Int) * (213213478074278999100001 : Int) = (7744944073235305204321 : Int) * 1 * 213213478074278999100001 := rfl
  have hBridge15 : (q11EdgeS002G033082P04LogP0 * (q11EdgeS002G033082P04LogY ^ 2)) = N3.frac (7744944073235305204321) (213213478074278999100001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (213213478074278999100001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (213213478074278999100001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7744944073235305204321 : Int) * 213213478074278999100001 = (7744944073235305204321 : Int) * 213213478074278999100001 := rfl
  have hBridge19 : (q11EdgeS002G033082P04LogP0 * (q11EdgeS002G033082P04LogY ^ 2)) = q11EdgeS002G033082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082P04LogY ^ 2) 0 q11EdgeS002G033082P04LogP0 q11EdgeS002G033082P04LogP1 q11EdgeS002G033082P04LogP0_exact hBridge19
theorem q11EdgeS002G033082P04LogP2_exact : (q11EdgeS002G033082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G033082P04LogP2 := by
  have hBridge1 : q11EdgeS002G033082P04LogP2 = N3.frac (59984158697542680624159334418046547557071041) (45459987232531051486457535734253949367998200001) := rfl
  have hBridge2 : q11EdgeS002G033082P04LogP1 = N3.frac (7744944073235305204321) (213213478074278999100001) := rfl
  have hBridge3 : q11EdgeS002G033082P04LogY = N3.frac (-88005363889) (461750449999) := rfl
  have hInt4 : (461750449999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (461750449999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (213213478074278999100001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-88005363889 : Int) * (-88005363889 : Int) * (213213478074278999100001 : Int) = (7744944073235305204321 : Int) * 461750449999 * 461750449999 := rfl
  have hBridge8 : (q11EdgeS002G033082P04LogY * q11EdgeS002G033082P04LogY) = N3.frac (7744944073235305204321) (213213478074278999100001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082P04LogY ^ 2) = (q11EdgeS002G033082P04LogY * q11EdgeS002G033082P04LogY) := pow_two q11EdgeS002G033082P04LogY
  have hBridge10 : (q11EdgeS002G033082P04LogY ^ 2) = N3.frac (7744944073235305204321) (213213478074278999100001) := hBridge9.trans hBridge8
  have hInt11 : (213213478074278999100001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (213213478074278999100001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (45459987232531051486457535734253949367998200001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7744944073235305204321 : Int) * (7744944073235305204321 : Int) * (45459987232531051486457535734253949367998200001 : Int) = (59984158697542680624159334418046547557071041 : Int) * 213213478074278999100001 * 213213478074278999100001 := rfl
  have hBridge15 : (q11EdgeS002G033082P04LogP1 * (q11EdgeS002G033082P04LogY ^ 2)) = N3.frac (59984158697542680624159334418046547557071041) (45459987232531051486457535734253949367998200001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (45459987232531051486457535734253949367998200001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (45459987232531051486457535734253949367998200001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (59984158697542680624159334418046547557071041 : Int) * 45459987232531051486457535734253949367998200001 = (59984158697542680624159334418046547557071041 : Int) * 45459987232531051486457535734253949367998200001 := rfl
  have hBridge19 : (q11EdgeS002G033082P04LogP1 * (q11EdgeS002G033082P04LogY ^ 2)) = q11EdgeS002G033082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082P04LogY ^ 2) 1 q11EdgeS002G033082P04LogP1 q11EdgeS002G033082P04LogP2 q11EdgeS002G033082P04LogP1_exact hBridge19
theorem q11EdgeS002G033082P04LogP3_exact : (q11EdgeS002G033082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G033082P04LogP3 := by
  have hBridge1 : q11EdgeS002G033082P04LogP3 = N3.frac (464573954392539168682963347413560372734347798735495237710817168161) (9692681991060262581155912017281433770031151521765531598625266997300001) := rfl
  have hBridge2 : q11EdgeS002G033082P04LogP2 = N3.frac (59984158697542680624159334418046547557071041) (45459987232531051486457535734253949367998200001) := rfl
  have hBridge3 : q11EdgeS002G033082P04LogY = N3.frac (-88005363889) (461750449999) := rfl
  have hInt4 : (461750449999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (461750449999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (213213478074278999100001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-88005363889 : Int) * (-88005363889 : Int) * (213213478074278999100001 : Int) = (7744944073235305204321 : Int) * 461750449999 * 461750449999 := rfl
  have hBridge8 : (q11EdgeS002G033082P04LogY * q11EdgeS002G033082P04LogY) = N3.frac (7744944073235305204321) (213213478074278999100001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082P04LogY ^ 2) = (q11EdgeS002G033082P04LogY * q11EdgeS002G033082P04LogY) := pow_two q11EdgeS002G033082P04LogY
  have hBridge10 : (q11EdgeS002G033082P04LogY ^ 2) = N3.frac (7744944073235305204321) (213213478074278999100001) := hBridge9.trans hBridge8
  have hInt11 : (45459987232531051486457535734253949367998200001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (213213478074278999100001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9692681991060262581155912017281433770031151521765531598625266997300001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (59984158697542680624159334418046547557071041 : Int) * (7744944073235305204321 : Int) * (9692681991060262581155912017281433770031151521765531598625266997300001 : Int) = (464573954392539168682963347413560372734347798735495237710817168161 : Int) * 45459987232531051486457535734253949367998200001 * 213213478074278999100001 := rfl
  have hBridge15 : (q11EdgeS002G033082P04LogP2 * (q11EdgeS002G033082P04LogY ^ 2)) = N3.frac (464573954392539168682963347413560372734347798735495237710817168161) (9692681991060262581155912017281433770031151521765531598625266997300001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9692681991060262581155912017281433770031151521765531598625266997300001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9692681991060262581155912017281433770031151521765531598625266997300001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (464573954392539168682963347413560372734347798735495237710817168161 : Int) * 9692681991060262581155912017281433770031151521765531598625266997300001 = (464573954392539168682963347413560372734347798735495237710817168161 : Int) * 9692681991060262581155912017281433770031151521765531598625266997300001 := rfl
  have hBridge19 : (q11EdgeS002G033082P04LogP2 * (q11EdgeS002G033082P04LogY ^ 2)) = q11EdgeS002G033082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082P04LogY ^ 2) 2 q11EdgeS002G033082P04LogP2 q11EdgeS002G033082P04LogP3 q11EdgeS002G033082P04LogP2_exact hBridge19
theorem q11EdgeS002G033082P04LogP4_exact : (q11EdgeS002G033082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G033082P04LogP4 := by
  have hBridge1 : q11EdgeS002G033082P04LogP4 = N3.frac (3598099294651985219172015558151834463571459717729395362264251806879847557818998720823681) (2066610439181886209412070406460005324888901943663492484952748778349779356674783101975996400001) := rfl
  have hBridge2 : q11EdgeS002G033082P04LogP3 = N3.frac (464573954392539168682963347413560372734347798735495237710817168161) (9692681991060262581155912017281433770031151521765531598625266997300001) := rfl
  have hBridge3 : q11EdgeS002G033082P04LogY = N3.frac (-88005363889) (461750449999) := rfl
  have hInt4 : (461750449999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (461750449999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (213213478074278999100001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-88005363889 : Int) * (-88005363889 : Int) * (213213478074278999100001 : Int) = (7744944073235305204321 : Int) * 461750449999 * 461750449999 := rfl
  have hBridge8 : (q11EdgeS002G033082P04LogY * q11EdgeS002G033082P04LogY) = N3.frac (7744944073235305204321) (213213478074278999100001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082P04LogY ^ 2) = (q11EdgeS002G033082P04LogY * q11EdgeS002G033082P04LogY) := pow_two q11EdgeS002G033082P04LogY
  have hBridge10 : (q11EdgeS002G033082P04LogY ^ 2) = N3.frac (7744944073235305204321) (213213478074278999100001) := hBridge9.trans hBridge8
  have hInt11 : (9692681991060262581155912017281433770031151521765531598625266997300001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (213213478074278999100001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2066610439181886209412070406460005324888901943663492484952748778349779356674783101975996400001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (464573954392539168682963347413560372734347798735495237710817168161 : Int) * (7744944073235305204321 : Int) * (2066610439181886209412070406460005324888901943663492484952748778349779356674783101975996400001 : Int) = (3598099294651985219172015558151834463571459717729395362264251806879847557818998720823681 : Int) * 9692681991060262581155912017281433770031151521765531598625266997300001 * 213213478074278999100001 := rfl
  have hBridge15 : (q11EdgeS002G033082P04LogP3 * (q11EdgeS002G033082P04LogY ^ 2)) = N3.frac (3598099294651985219172015558151834463571459717729395362264251806879847557818998720823681) (2066610439181886209412070406460005324888901943663492484952748778349779356674783101975996400001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2066610439181886209412070406460005324888901943663492484952748778349779356674783101975996400001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2066610439181886209412070406460005324888901943663492484952748778349779356674783101975996400001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3598099294651985219172015558151834463571459717729395362264251806879847557818998720823681 : Int) * 2066610439181886209412070406460005324888901943663492484952748778349779356674783101975996400001 = (3598099294651985219172015558151834463571459717729395362264251806879847557818998720823681 : Int) * 2066610439181886209412070406460005324888901943663492484952748778349779356674783101975996400001 := rfl
  have hBridge19 : (q11EdgeS002G033082P04LogP3 * (q11EdgeS002G033082P04LogY ^ 2)) = q11EdgeS002G033082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082P04LogY ^ 2) 3 q11EdgeS002G033082P04LogP3 q11EdgeS002G033082P04LogP4 q11EdgeS002G033082P04LogP3_exact hBridge19
theorem q11EdgeS002G033082P04LogP5_exact : (q11EdgeS002G033082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G033082P04LogP5 := by
  have hBridge1 : q11EdgeS002G033082P04LogP5 = N3.frac (27867077807027025010605239229157380250071219618378185389106741253378995550685834912727882194131766895120325601) (440629199562583188261027863637872174354871528793277709422331930586813210711287333136354007763419333078379494995500001) := rfl
  have hBridge2 : q11EdgeS002G033082P04LogP4 = N3.frac (3598099294651985219172015558151834463571459717729395362264251806879847557818998720823681) (2066610439181886209412070406460005324888901943663492484952748778349779356674783101975996400001) := rfl
  have hBridge3 : q11EdgeS002G033082P04LogY = N3.frac (-88005363889) (461750449999) := rfl
  have hInt4 : (461750449999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (461750449999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (213213478074278999100001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-88005363889 : Int) * (-88005363889 : Int) * (213213478074278999100001 : Int) = (7744944073235305204321 : Int) * 461750449999 * 461750449999 := rfl
  have hBridge8 : (q11EdgeS002G033082P04LogY * q11EdgeS002G033082P04LogY) = N3.frac (7744944073235305204321) (213213478074278999100001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082P04LogY ^ 2) = (q11EdgeS002G033082P04LogY * q11EdgeS002G033082P04LogY) := pow_two q11EdgeS002G033082P04LogY
  have hBridge10 : (q11EdgeS002G033082P04LogY ^ 2) = N3.frac (7744944073235305204321) (213213478074278999100001) := hBridge9.trans hBridge8
  have hInt11 : (2066610439181886209412070406460005324888901943663492484952748778349779356674783101975996400001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (213213478074278999100001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (440629199562583188261027863637872174354871528793277709422331930586813210711287333136354007763419333078379494995500001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3598099294651985219172015558151834463571459717729395362264251806879847557818998720823681 : Int) * (7744944073235305204321 : Int) * (440629199562583188261027863637872174354871528793277709422331930586813210711287333136354007763419333078379494995500001 : Int) = (27867077807027025010605239229157380250071219618378185389106741253378995550685834912727882194131766895120325601 : Int) * 2066610439181886209412070406460005324888901943663492484952748778349779356674783101975996400001 * 213213478074278999100001 := rfl
  have hBridge15 : (q11EdgeS002G033082P04LogP4 * (q11EdgeS002G033082P04LogY ^ 2)) = N3.frac (27867077807027025010605239229157380250071219618378185389106741253378995550685834912727882194131766895120325601) (440629199562583188261027863637872174354871528793277709422331930586813210711287333136354007763419333078379494995500001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (440629199562583188261027863637872174354871528793277709422331930586813210711287333136354007763419333078379494995500001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (440629199562583188261027863637872174354871528793277709422331930586813210711287333136354007763419333078379494995500001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (27867077807027025010605239229157380250071219618378185389106741253378995550685834912727882194131766895120325601 : Int) * 440629199562583188261027863637872174354871528793277709422331930586813210711287333136354007763419333078379494995500001 = (27867077807027025010605239229157380250071219618378185389106741253378995550685834912727882194131766895120325601 : Int) * 440629199562583188261027863637872174354871528793277709422331930586813210711287333136354007763419333078379494995500001 := rfl
  have hBridge19 : (q11EdgeS002G033082P04LogP4 * (q11EdgeS002G033082P04LogY ^ 2)) = q11EdgeS002G033082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082P04LogY ^ 2) 4 q11EdgeS002G033082P04LogP4 q11EdgeS002G033082P04LogP5 q11EdgeS002G033082P04LogP4_exact hBridge19
theorem q11EdgeS002G033082P04LogP6_exact : (q11EdgeS002G033082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G033082P04LogP6 := by
  have hBridge1 : q11EdgeS002G033082P04LogP6 = N3.frac (215828959099921063543921508440298783960686312111647547208961596994335221451282452372092163757102972918543571581748144866423352121921) (93948084179823936151205800324856040645045255889876066685834615726629273861769009437569095225564987985355292740533463719775755457823994600001) := rfl
  have hBridge2 : q11EdgeS002G033082P04LogP5 = N3.frac (27867077807027025010605239229157380250071219618378185389106741253378995550685834912727882194131766895120325601) (440629199562583188261027863637872174354871528793277709422331930586813210711287333136354007763419333078379494995500001) := rfl
  have hBridge3 : q11EdgeS002G033082P04LogY = N3.frac (-88005363889) (461750449999) := rfl
  have hInt4 : (461750449999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (461750449999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (213213478074278999100001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-88005363889 : Int) * (-88005363889 : Int) * (213213478074278999100001 : Int) = (7744944073235305204321 : Int) * 461750449999 * 461750449999 := rfl
  have hBridge8 : (q11EdgeS002G033082P04LogY * q11EdgeS002G033082P04LogY) = N3.frac (7744944073235305204321) (213213478074278999100001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082P04LogY ^ 2) = (q11EdgeS002G033082P04LogY * q11EdgeS002G033082P04LogY) := pow_two q11EdgeS002G033082P04LogY
  have hBridge10 : (q11EdgeS002G033082P04LogY ^ 2) = N3.frac (7744944073235305204321) (213213478074278999100001) := hBridge9.trans hBridge8
  have hInt11 : (440629199562583188261027863637872174354871528793277709422331930586813210711287333136354007763419333078379494995500001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (213213478074278999100001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (93948084179823936151205800324856040645045255889876066685834615726629273861769009437569095225564987985355292740533463719775755457823994600001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27867077807027025010605239229157380250071219618378185389106741253378995550685834912727882194131766895120325601 : Int) * (7744944073235305204321 : Int) * (93948084179823936151205800324856040645045255889876066685834615726629273861769009437569095225564987985355292740533463719775755457823994600001 : Int) = (215828959099921063543921508440298783960686312111647547208961596994335221451282452372092163757102972918543571581748144866423352121921 : Int) * 440629199562583188261027863637872174354871528793277709422331930586813210711287333136354007763419333078379494995500001 * 213213478074278999100001 := rfl
  have hBridge15 : (q11EdgeS002G033082P04LogP5 * (q11EdgeS002G033082P04LogY ^ 2)) = N3.frac (215828959099921063543921508440298783960686312111647547208961596994335221451282452372092163757102972918543571581748144866423352121921) (93948084179823936151205800324856040645045255889876066685834615726629273861769009437569095225564987985355292740533463719775755457823994600001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (93948084179823936151205800324856040645045255889876066685834615726629273861769009437569095225564987985355292740533463719775755457823994600001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (93948084179823936151205800324856040645045255889876066685834615726629273861769009437569095225564987985355292740533463719775755457823994600001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (215828959099921063543921508440298783960686312111647547208961596994335221451282452372092163757102972918543571581748144866423352121921 : Int) * 93948084179823936151205800324856040645045255889876066685834615726629273861769009437569095225564987985355292740533463719775755457823994600001 = (215828959099921063543921508440298783960686312111647547208961596994335221451282452372092163757102972918543571581748144866423352121921 : Int) * 93948084179823936151205800324856040645045255889876066685834615726629273861769009437569095225564987985355292740533463719775755457823994600001 := rfl
  have hBridge19 : (q11EdgeS002G033082P04LogP5 * (q11EdgeS002G033082P04LogY ^ 2)) = q11EdgeS002G033082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082P04LogY ^ 2) 5 q11EdgeS002G033082P04LogP5 q11EdgeS002G033082P04LogP6 q11EdgeS002G033082P04LogP5_exact hBridge19
def q11EdgeS002G033082P04LogPositive : QI := ⟨((137493122627 : Rat) / 137438953472), ((137493122877 : Rat) / 137438953472)⟩
theorem q11EdgeS002G033082P04LogPositive_exact : logPos q11EdgeS002G033082P04LogArgument q11EdgeS002G033082P04LogK = q11EdgeS002G033082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G033082P04LogArgument q11EdgeS002G033082P04LogK q11EdgeS002G033082P04LogDown q11EdgeS002G033082P04LogUp q11EdgeS002G033082P04LogY q11EdgeS002G033082P04LogH0 q11EdgeS002G033082P04LogP6 q11EdgeS002G033082P04LogPositive
    q11EdgeS002G033082P04LogDown_exact q11EdgeS002G033082P04LogUp_exact q11EdgeS002G033082P04LogY_exact q11EdgeS002G033082P04LogH0_exact q11EdgeS002G033082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G033082P04LogDown = N3.frac (186872543055) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G033082P04LogUp = N3.frac (747490172221) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G033082P04LogY = N3.frac (-88005363889) (461750449999) := rfl
  have hBridge7 : q11EdgeS002G033082P04LogH0 = N3.frac (1545680528621316357227912002209672336548843016624573209221156742018075907218360618253153635750342382867189701816436046828) (1526780176484350747324461547505227084139629847268707263148380139483307775114610609317466636900247989116584950159407503465) := rfl
  have hBridge8 : q11EdgeS002G033082P04LogP6 = N3.frac (215828959099921063543921508440298783960686312111647547208961596994335221451282452372092163757102972918543571581748144866423352121921) (93948084179823936151205800324856040645045255889876066685834615726629273861769009437569095225564987985355292740533463719775755457823994600001) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (186872543055 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 186872543054 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G033082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (461750449999 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 461750449998 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-88005363889 : Int) * 1 < (0 : Int) * 461750449999 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 88005363888 rfl
  have hBridge16 : q11EdgeS002G033082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G033082P04LogY) = N3.frac (88005363889) (461750449999) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-88005363889) (461750449999))
  have hInt18 : (461750449999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1526780176484350747324461547505227084139629847268707263148380139483307775114610609317466636900247989116584950159407503465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (704991433541201595358422064820910521906156717725617219829764238914331752508186942651999801839358647449277955210217401508180901746535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-88005363889 : Int) * (1545680528621316357227912002209672336548843016624573209221156742018075907218360618253153635750342382867189701816436046828 : Int) * (704991433541201595358422064820910521906156717725617219829764238914331752508186942651999801839358647449277955210217401508180901746535 : Int) = (-136028177377460825500030311062132786053437804099982041776828429358806466430375627991395801236032240960566388867148858582194784194092 : Int) * 461750449999 * 1526780176484350747324461547505227084139629847268707263148380139483307775114610609317466636900247989116584950159407503465 := rfl
  have hBridge22 : (q11EdgeS002G033082P04LogY * q11EdgeS002G033082P04LogH0) = N3.frac (-136028177377460825500030311062132786053437804099982041776828429358806466430375627991395801236032240960566388867148858582194784194092) (704991433541201595358422064820910521906156717725617219829764238914331752508186942651999801839358647449277955210217401508180901746535) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (704991433541201595358422064820910521906156717725617219829764238914331752508186942651999801839358647449277955210217401508180901746535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (704991433541201595358422064820910521906156717725617219829764238914331752508186942651999801839358647449277955210217401508180901746535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-136028177377460825500030311062132786053437804099982041776828429358806466430375627991395801236032240960566388867148858582194784194092 : Int) * (704991433541201595358422064820910521906156717725617219829764238914331752508186942651999801839358647449277955210217401508180901746535 : Int) = (-272056354754921651000060622124265572106875608199964083553656858717612932860751255982791602472064481921132777734297717164389568388184 : Int) * 1 * 704991433541201595358422064820910521906156717725617219829764238914331752508186942651999801839358647449277955210217401508180901746535 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G033082P04LogY * q11EdgeS002G033082P04LogH0)) = N3.frac (-272056354754921651000060622124265572106875608199964083553656858717612932860751255982791602472064481921132777734297717164389568388184) (704991433541201595358422064820910521906156717725617219829764238914331752508186942651999801839358647449277955210217401508180901746535) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (461750449999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (93948084179823936151205800324856040645045255889876066685834615726629273861769009437569095225564987985355292740533463719775755457823994600001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (43380570146577635354410722406461217152743081136870378980524266370662309573118448629990007617059915611256834844837704819924595518020409771890207755849999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (88005363889 : Int) * (215828959099921063543921508440298783960686312111647547208961596994335221451282452372092163757102972918543571581748144866423352121921 : Int) * (43380570146577635354410722406461217152743081136870378980524266370662309573118448629990007617059915611256834844837704819924595518020409771890207755849999 : Int) = (18994106083372651108358704284342279314344395567566970387438971665313039835469510906726282099689224540140139372953464799720274401416837898710769 : Int) * 461750449999 * 93948084179823936151205800324856040645045255889876066685834615726629273861769009437569095225564987985355292740533463719775755457823994600001 := rfl
  have hBridge32 : ((-q11EdgeS002G033082P04LogY) * q11EdgeS002G033082P04LogP6) = N3.frac (18994106083372651108358704284342279314344395567566970387438971665313039835469510906726282099689224540140139372953464799720274401416837898710769) (43380570146577635354410722406461217152743081136870378980524266370662309573118448629990007617059915611256834844837704819924595518020409771890207755849999) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (461750449999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (461750449999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (213213478074278999100001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-88005363889 : Int) * (-88005363889 : Int) * (213213478074278999100001 : Int) = (7744944073235305204321 : Int) * 461750449999 * 461750449999 := rfl
  have hBridge37 : (q11EdgeS002G033082P04LogY * q11EdgeS002G033082P04LogY) = N3.frac (7744944073235305204321) (213213478074278999100001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G033082P04LogY ^ 2) = (q11EdgeS002G033082P04LogY * q11EdgeS002G033082P04LogY) := pow_two q11EdgeS002G033082P04LogY
  have hBridge39 : (q11EdgeS002G033082P04LogY ^ 2) = N3.frac (7744944073235305204321) (213213478074278999100001) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (213213478074278999100001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (213213478074278999100001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 213213478074278999100001 - (7744944073235305204321 : Int) * 1) * (213213478074278999100001 : Int) = (205468534001043693895680 : Int) * 1 * 213213478074278999100001 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G033082P04LogY ^ 2)) = N3.frac (205468534001043693895680) (213213478074278999100001) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (43380570146577635354410722406461217152743081136870378980524266370662309573118448629990007617059915611256834844837704819924595518020409771890207755849999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (213213478074278999100001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (41804778162483381140678161824777292932745602294218563661667255203708546713545871072210003663345944939495032921174621620043813922591164808780379922104320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (205468534001043693895680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (18994106083372651108358704284342279314344395567566970387438971665313039835469510906726282099689224540140139372953464799720274401416837898710769 : Int) * 213213478074278999100001 * (41804778162483381140678161824777292932745602294218563661667255203708546713545871072210003663345944939495032921174621620043813922591164808780379922104320 : Int) = (18994106083372651108358704284342279314344395567566970387438971665313039835469510906726282099689224540140139372953464799720274401416837898710769 : Int) * 43380570146577635354410722406461217152743081136870378980524266370662309573118448629990007617059915611256834844837704819924595518020409771890207755849999 * (205468534001043693895680 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G033082P04LogY) * q11EdgeS002G033082P04LogP6) / ((1 : Rat) - (q11EdgeS002G033082P04LogY ^ 2))) = N3.frac (18994106083372651108358704284342279314344395567566970387438971665313039835469510906726282099689224540140139372953464799720274401416837898710769) (41804778162483381140678161824777292932745602294218563661667255203708546713545871072210003663345944939495032921174621620043813922591164808780379922104320) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (41804778162483381140678161824777292932745602294218563661667255203708546713545871072210003663345944939495032921174621620043813922591164808780379922104320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (20902389081241690570339080912388646466372801147109281830833627601854273356772935536105001831672972469747516460587310810021906961295582404390189961052160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (18994106083372651108358704284342279314344395567566970387438971665313039835469510906726282099689224540140139372953464799720274401416837898710769 : Int) * (20902389081241690570339080912388646466372801147109281830833627601854273356772935536105001831672972469747516460587310810021906961295582404390189961052160 : Int) = (18994106083372651108358704284342279314344395567566970387438971665313039835469510906726282099689224540140139372953464799720274401416837898710769 : Int) * 1 * 41804778162483381140678161824777292932745602294218563661667255203708546713545871072210003663345944939495032921174621620043813922591164808780379922104320 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G033082P04LogY) * q11EdgeS002G033082P04LogP6) / ((1 : Rat) - (q11EdgeS002G033082P04LogY ^ 2)))) = N3.frac (18994106083372651108358704284342279314344395567566970387438971665313039835469510906726282099689224540140139372953464799720274401416837898710769) (20902389081241690570339080912388646466372801147109281830833627601854273356772935536105001831672972469747516460587310810021906961295582404390189961052160) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS002G033082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G033082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G033082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G033082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((747490172221 : Int) * 274877906944 - (186872543055 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS002G033082P04LogUp - q11EdgeS002G033082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (747490172220 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (186872543055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (747490172220 : Int) = (1 : Int) * 1099511627776 * (186872543055 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G033082P04LogUp - q11EdgeS002G033082P04LogDown) / q11EdgeS002G033082P04LogDown) = N3.frac (1) (747490172220) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (704991433541201595358422064820910521906156717725617219829764238914331752508186942651999801839358647449277955210217401508180901746535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (20902389081241690570339080912388646466372801147109281830833627601854273356772935536105001831672972469747516460587310810021906961295582404390189961052160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (146316723568691833992373566386720525264609608029764972815835393212979913497410548752735012821710807288232615224111175670153348729069076830731329727365120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-272056354754921651000060622124265572106875608199964083553656858717612932860751255982791602472064481921132777734297717164389568388184 : Int) * 20902389081241690570339080912388646466372801147109281830833627601854273356772935536105001831672972469747516460587310810021906961295582404390189961052160 - (18994106083372651108358704284342279314344395567566970387438971665313039835469510906726282099689224540140139372953464799720274401416837898710769 : Int) * 704991433541201595358422064820910521906156717725617219829764238914331752508186942651999801839358647449277955210217401508180901746535) * (146316723568691833992373566386720525264609608029764972815835393212979913497410548752735012821710807288232615224111175670153348729069076830731329727365120 : Int) = (-56463657079586646091265885241931378036953593250124029628785737122732646545599282400176179935744578463915798405145037696154870133384488440075660783339671 : Int) * 704991433541201595358422064820910521906156717725617219829764238914331752508186942651999801839358647449277955210217401508180901746535 * 20902389081241690570339080912388646466372801147109281830833627601854273356772935536105001831672972469747516460587310810021906961295582404390189961052160 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G033082P04LogY * q11EdgeS002G033082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G033082P04LogY) * q11EdgeS002G033082P04LogP6) / ((1 : Rat) - (q11EdgeS002G033082P04LogY ^ 2))))) = N3.frac (-56463657079586646091265885241931378036953593250124029628785737122732646545599282400176179935744578463915798405145037696154870133384488440075660783339671) (146316723568691833992373566386720525264609608029764972815835393212979913497410548752735012821710807288232615224111175670153348729069076830731329727365120) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G033082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (146316723568691833992373566386720525264609608029764972815835393212979913497410548752735012821710807288232615224111175670153348729069076830731329727365120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (13953850132817443274724346769973804975949250033356187135299243279741278981915526271127225191279488304923306963358991209998450158030421908448346112000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-56463657079586646091265885241931378036953593250124029628785737122732646545599282400176179935744578463915798405145037696154870133384488440075660783339671 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 146316723568691833992373566386720525264609608029764972815835393212979913497410548752735012821710807288232615224111175670153348729069076830731329727365120) * (13953850132817443274724346769973804975949250033356187135299243279741278981915526271127225191279488304923306963358991209998450158030421908448346112000000000000000000000 : Int) = (13959349798319687085487697957098626626104378162550263390277467544089009509001983149344662820127557715390454381246086313039780775423093718781321730585835727109320139033 : Int) * 146316723568691833992373566386720525264609608029764972815835393212979913497410548752735012821710807288232615224111175670153348729069076830731329727365120 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G033082P04LogY * q11EdgeS002G033082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G033082P04LogY) * q11EdgeS002G033082P04LogP6) / ((1 : Rat) - (q11EdgeS002G033082P04LogY ^ 2))))) + ((q11EdgeS002G033082P04LogK : Rat) * L2.lo)) = N3.frac (13959349798319687085487697957098626626104378162550263390277467544089009509001983149344662820127557715390454381246086313039780775423093718781321730585835727109320139033) (13953850132817443274724346769973804975949250033356187135299243279741278981915526271127225191279488304923306963358991209998450158030421908448346112000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (704991433541201595358422064820910521906156717725617219829764238914331752508186942651999801839358647449277955210217401508180901746535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (20902389081241690570339080912388646466372801147109281830833627601854273356772935536105001831672972469747516460587310810021906961295582404390189961052160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (3251482745970929644274968141927122783657991289550332729240786515843998077720234416727444729371351273071835893869137237114518860645979485127362882830336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-272056354754921651000060622124265572106875608199964083553656858717612932860751255982791602472064481921132777734297717164389568388184 : Int) * 20902389081241690570339080912388646466372801147109281830833627601854273356772935536105001831672972469747516460587310810021906961295582404390189961052160 + (18994106083372651108358704284342279314344395567566970387438971665313039835469510906726282099689224540140139372953464799720274401416837898710769 : Int) * 704991433541201595358422064820910521906156717725617219829764238914331752508186942651999801839358647449277955210217401508180901746535) * (3251482745970929644274968141927122783657991289550332729240786515843998077720234416727444729371351273071835893869137237114518860645979485127362882830336 : Int) = (-1254747929192648020534417104997989290136926285540055370729958926635267627360371660080067272035036201517036774292957477217919176384458818227554004475309 : Int) * 704991433541201595358422064820910521906156717725617219829764238914331752508186942651999801839358647449277955210217401508180901746535 * 20902389081241690570339080912388646466372801147109281830833627601854273356772935536105001831672972469747516460587310810021906961295582404390189961052160 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G033082P04LogY * q11EdgeS002G033082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G033082P04LogY) * q11EdgeS002G033082P04LogP6) / ((1 : Rat) - (q11EdgeS002G033082P04LogY ^ 2))))) = N3.frac (-1254747929192648020534417104997989290136926285540055370729958926635267627360371660080067272035036201517036774292957477217919176384458818227554004475309) (3251482745970929644274968141927122783657991289550332729240786515843998077720234416727444729371351273071835893869137237114518860645979485127362882830336) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (3251482745970929644274968141927122783657991289550332729240786515843998077720234416727444729371351273071835893869137237114518860645979485127362882830336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (747490172220 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (146316723568691833992373566386720525264609608029764972815835393212979913497410548752735012821710807288232615224111175670153348729069076830731329727365120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1254747929192648020534417104997989290136926285540055370729958926635267627360371660080067272035036201517036774292957477217919176384458818227554004475309 : Int) * 747490172220 + (1 : Int) * 3251482745970929644274968141927122783657991289550332729240786515843998077720234416727444729371351273071835893869137237114518860645979485127362882830336) * (146316723568691833992373566386720525264609608029764972815835393212979913497410548752735012821710807288232615224111175670153348729069076830731329727365120 : Int) = (-56463656813473416914285885308223784033272270143781409844711118682953376639311924029811219313273141930786346089314193213460640978866530421083362469263209 : Int) * 3251482745970929644274968141927122783657991289550332729240786515843998077720234416727444729371351273071835893869137237114518860645979485127362882830336 * 747490172220 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G033082P04LogY * q11EdgeS002G033082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G033082P04LogY) * q11EdgeS002G033082P04LogP6) / ((1 : Rat) - (q11EdgeS002G033082P04LogY ^ 2))))) + ((q11EdgeS002G033082P04LogUp - q11EdgeS002G033082P04LogDown) / q11EdgeS002G033082P04LogDown)) = N3.frac (-56463656813473416914285885308223784033272270143781409844711118682953376639311924029811219313273141930786346089314193213460640978866530421083362469263209) (146316723568691833992373566386720525264609608029764972815835393212979913497410548752735012821710807288232615224111175670153348729069076830731329727365120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G033082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (146316723568691833992373566386720525264609608029764972815835393212979913497410548752735012821710807288232615224111175670153348729069076830731329727365120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (13953850132817443274724346769973804975949250033356187135299243279741278981915526271127225191279488304923306963358991209998450158030421908448346112000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-56463656813473416914285885308223784033272270143781409844711118682953376639311924029811219313273141930786346089314193213460640978866530421083362469263209 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 146316723568691833992373566386720525264609608029764972815835393212979913497410548752735012821710807288232615224111175670153348729069076830731329727365120) * (13953850132817443274724346769973804975949250033356187135299243279741278981915526271127225191279488304923306963358991209998450158030421908448346112000000000000000000000 : Int) = (13959349823698222277717220030924937515507346592031394069847077916235501499274412535177537161087703439747575118462488948353834729067481952951530185817940996890572300007 : Int) * 146316723568691833992373566386720525264609608029764972815835393212979913497410548752735012821710807288232615224111175670153348729069076830731329727365120 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G033082P04LogY * q11EdgeS002G033082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G033082P04LogY) * q11EdgeS002G033082P04LogP6) / ((1 : Rat) - (q11EdgeS002G033082P04LogY ^ 2))))) + ((q11EdgeS002G033082P04LogUp - q11EdgeS002G033082P04LogDown) / q11EdgeS002G033082P04LogDown)) + ((q11EdgeS002G033082P04LogK : Rat) * L2.hi)) = N3.frac (13959349823698222277717220030924937515507346592031394069847077916235501499274412535177537161087703439747575118462488948353834729067481952951530185817940996890572300007) (13953850132817443274724346769973804975949250033356187135299243279741278981915526271127225191279488304923306963358991209998450158030421908448346112000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (13953850132817443274724346769973804975949250033356187135299243279741278981915526271127225191279488304923306963358991209998450158030421908448346112000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1099944981016 : Int) * 13953850132817443274724346769973804975949250033356187135299243279741278981915526271127225191279488304923306963358991209998450158030421908448346112000000000000000000000 ≤ (13959349798319687085487697957098626626104378162550263390277467544089009509001983149344662820127557715390454381246086313039780775423093718781321730585835727109320139033 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3064735581215567100702942754295602666499398358649138882129205119679666137388143073643947295285326988309055205107526563442643800365684800756156611305117168872464580608 rfl
  have hInt115 : (13959349798319687085487697957098626626104378162550263390277467544089009509001983149344662820127557715390454381246086313039780775423093718781321730585835727109320139033 : Int) * 1099511627776 < ((1099944981016 : Int)+1) * 13953850132817443274724346769973804975949250033356187135299243279741278981915526271127225191279488304923306963358991209998450158030421908448346112000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10889114551601876174021404015678202309449851674707048253170038160061612844527383197483277895994161316614251758251464646555806357664737107692189500694882831127535419391 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G033082P04LogY * q11EdgeS002G033082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G033082P04LogY) * q11EdgeS002G033082P04LogP6) / ((1 : Rat) - (q11EdgeS002G033082P04LogY ^ 2))))) + ((q11EdgeS002G033082P04LogK : Rat) * L2.lo))) = N3.frac (1099944981016) 1099511627776 := root129_rdn_cert (1099944981016 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (13953850132817443274724346769973804975949250033356187135299243279741278981915526271127225191279488304923306963358991209998450158030421908448346112000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1099944983016 : Int)-1) * 13953850132817443274724346769973804975949250033356187135299243279741278981915526271127225191279488304923306963358991209998450158030421908448346112000000000000000000000 < (13959349823698222277717220030924937515507346592031394069847077916235501499274412535177537161087703439747575118462488948353834729067481952951530185817940996890572300007 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13312859857929342922024080281151582449084842250186422799824428269447772999370747212273846057652638359990440171655661317570532697740453070002767795877304128912786194431 rfl
  have hInt119 : (13959349823698222277717220030924937515507346592031394069847077916235501499274412535177537161087703439747575118462488948353834729067481952951530185817940996890572300007 : Int) * 1099511627776 ≤ (1099944983016 : Int) * 13953850132817443274724346769973804975949250033356187135299243279741278981915526271127225191279488304923306963358991209998450158030421908448346112000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 640990274888100352700266488822222526864407783169764335474815010293505982544779058853379133626849944932866791703329892427917460289968838445578316122695871087213805568 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G033082P04LogY * q11EdgeS002G033082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G033082P04LogY) * q11EdgeS002G033082P04LogP6) / ((1 : Rat) - (q11EdgeS002G033082P04LogY ^ 2))))) + ((q11EdgeS002G033082P04LogUp - q11EdgeS002G033082P04LogDown) / q11EdgeS002G033082P04LogDown)) + ((q11EdgeS002G033082P04LogK : Rat) * L2.hi))) = N3.frac (1099944983016) 1099511627776 := root129_rup_cert (1099944983016 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G033082P04LogPositive.lo = N3.frac (137493122627) (137438953472) := rfl
  have hBridge122 : q11EdgeS002G033082P04LogPositive.hi = N3.frac (137493122877) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1099944981016 : Int) * 137438953472 = (137493122627 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G033082P04LogY * q11EdgeS002G033082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G033082P04LogY) * q11EdgeS002G033082P04LogP6) / ((1 : Rat) - (q11EdgeS002G033082P04LogY ^ 2))))) + ((q11EdgeS002G033082P04LogK : Rat) * L2.lo))) = q11EdgeS002G033082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1099944983016 : Int) * 137438953472 = (137493122877 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G033082P04LogY * q11EdgeS002G033082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G033082P04LogY) * q11EdgeS002G033082P04LogP6) / ((1 : Rat) - (q11EdgeS002G033082P04LogY ^ 2))))) + ((q11EdgeS002G033082P04LogUp - q11EdgeS002G033082P04LogDown) / q11EdgeS002G033082P04LogDown)) + ((q11EdgeS002G033082P04LogK : Rat) * L2.hi))) = q11EdgeS002G033082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G033082P04LogValue : QI := ⟨((137493122627 : Rat) / 137438953472), ((137493122877 : Rat) / 137438953472)⟩
theorem q11EdgeS002G033082P04LogValue_exact : logI q11EdgeS002G033082P04LogArgument = q11EdgeS002G033082P04LogValue := by
  refine q11LogI082_exact q11EdgeS002G033082P04LogArgument q11EdgeS002G033082P04LogK q11EdgeS002G033082P04LogPositive q11EdgeS002G033082P04LogValue q11EdgeS002G033082P04LogK_exact q11EdgeS002G033082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G033082P04LogArgument = N3.frac (1004422821532961635845837383166301) (369360900156925575545416900000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (369360900156925575545416900000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 369360900156925575545416899999999 rfl
  have hInt7 : (0 : Int) * 369360900156925575545416900000000 < (1004422821532961635845837383166301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1004422821532961635845837383166300 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G033082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G033082P04LogPositive.lo = N3.frac (137493122627) (137438953472) := rfl
  have hBridge10 : q11EdgeS002G033082P04LogPositive.hi = N3.frac (137493122877) (137438953472) := rfl
  have hBridge11 : q11EdgeS002G033082P04LogValue.lo = N3.frac (137493122627) (137438953472) := rfl
  have hBridge12 : q11EdgeS002G033082P04LogValue.hi = N3.frac (137493122877) (137438953472) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137493122627 : Int) * 137438953472 = (137493122627 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS002G033082P04LogPositive.lo = q11EdgeS002G033082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (137493122877 : Int) * 137438953472 = (137493122877 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS002G033082P04LogPositive.hi = q11EdgeS002G033082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G033082P04AtanMagnitude : Rat := ((31462543548496901 : Rat) / 3811977832031250)
def q11EdgeS002G033082P04AtanReduced : Rat := ((3811977832031250 : Rat) / 31462543548496901)
def q11EdgeS002G033082P04AtanRatio : Rat := ((3811977832031250 : Rat) / 31462543548496901)
def q11EdgeS002G033082P04AtanDown : Rat := ((133215992047 : Rat) / 1099511627776)
def q11EdgeS002G033082P04AtanUp : Rat := ((8325999503 : Rat) / 68719476736)
def q11EdgeS002G033082P04AtanIndex : Nat := 0
theorem q11EdgeS002G033082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G033082P04AtanArgument = q11EdgeS002G033082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS002G033082P04AtanArgument = N3.frac (31462543548496901) (3811977832031250) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3811977832031250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3811977832031249 rfl
  have hInt5 : (0 : Int) * 3811977832031250 ≤ (31462543548496901 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31462543548496901 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G033082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G033082P04AtanMagnitude = N3.frac (31462543548496901) (3811977832031250) := rfl
  have hInt8 : (3811977832031250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3811977832031250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (31462543548496901 : Int) * 3811977832031250 = (31462543548496901 : Int) * 3811977832031250 := rfl
  have hBridge11 : q11EdgeS002G033082P04AtanArgument = q11EdgeS002G033082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G033082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS002G033082P04AtanMagnitude = q11EdgeS002G033082P04AtanReduced := by
  have hBridge1 : q11EdgeS002G033082P04AtanMagnitude = N3.frac (31462543548496901) (3811977832031250) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3811977832031250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3811977832031249 rfl
  have hInt5 : (1 : Int) * 3811977832031250 < (31462543548496901 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27650565716465650 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G033082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (3811977832031250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (31462543548496901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (31462543548496901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 3811977832031250 * (31462543548496901 : Int) = (3811977832031250 : Int) * 1 * (31462543548496901 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G033082P04AtanMagnitude) = N3.frac (3811977832031250) (31462543548496901) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G033082P04AtanReduced = N3.frac (3811977832031250) (31462543548496901) := rfl
  have hInt14 : (31462543548496901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (31462543548496901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3811977832031250 : Int) * 31462543548496901 = (3811977832031250 : Int) * 31462543548496901 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G033082P04AtanMagnitude) = q11EdgeS002G033082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G033082P04AtanIndex_exact : atIdx q11EdgeS002G033082P04AtanReduced = q11EdgeS002G033082P04AtanIndex := by
  have hBridge1 : q11EdgeS002G033082P04AtanReduced = N3.frac (3811977832031250) (31462543548496901) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (31462543548496901 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31462543548496900 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (3811977832031250 : Int) * 8 < (1 : Int) * 31462543548496901 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 966720892246900 rfl
  have hBridge13 : q11EdgeS002G033082P04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G033082P04AtanIndex]
theorem q11EdgeS002G033082P04AtanRatio_exact : (q11EdgeS002G033082P04AtanReduced - (q11EdgeS002G033082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS002G033082P04AtanReduced * ((q11EdgeS002G033082P04AtanIndex : Rat) / 4)) = q11EdgeS002G033082P04AtanRatio := by
  have hBridge1 : q11EdgeS002G033082P04AtanReduced = N3.frac (3811977832031250) (31462543548496901) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G033082P04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G033082P04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G033082P04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G033082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (31462543548496901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31462543548496901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3811977832031250 : Int) * 1 - (0 : Int) * 31462543548496901) * (31462543548496901 : Int) = (3811977832031250 : Int) * 31462543548496901 * 1 := rfl
  have hBridge16 : (q11EdgeS002G033082P04AtanReduced - ((q11EdgeS002G033082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (3811977832031250) (31462543548496901) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (31462543548496901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3811977832031250 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 31462543548496901 * 1 := rfl
  have hBridge22 : (q11EdgeS002G033082P04AtanReduced * ((q11EdgeS002G033082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G033082P04AtanReduced * ((q11EdgeS002G033082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (31462543548496901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (31462543548496901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (3811977832031250 : Int) * 1 * (31462543548496901 : Int) = (3811977832031250 : Int) * 31462543548496901 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G033082P04AtanReduced - ((q11EdgeS002G033082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G033082P04AtanReduced * ((q11EdgeS002G033082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (3811977832031250) (31462543548496901) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G033082P04AtanRatio = N3.frac (3811977832031250) (31462543548496901) := rfl
  have hInt35 : (31462543548496901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (31462543548496901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3811977832031250 : Int) * 31462543548496901 = (3811977832031250 : Int) * 31462543548496901 := rfl
  have hBridge38 : ((q11EdgeS002G033082P04AtanReduced - ((q11EdgeS002G033082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G033082P04AtanReduced * ((q11EdgeS002G033082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G033082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G033082P04AtanDown_exact : rdn q11EdgeS002G033082P04AtanRatio = q11EdgeS002G033082P04AtanDown := by
  have hBridge1 : q11EdgeS002G033082P04AtanRatio = N3.frac (3811977832031250) (31462543548496901) := rfl
  have hInt2 : 0 < (31462543548496901 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (133215992047 : Int) * 31462543548496901 ≤ (3811977832031250 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7752877579853653 rfl
  have hInt4 : (3811977832031250 : Int) * 1099511627776 < ((133215992047 : Int)+1) * 31462543548496901 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23709665968643247 rfl
  have hBridge5 : (rdn q11EdgeS002G033082P04AtanRatio) = N3.frac (133215992047) 1099511627776 := root129_rdn_cert (133215992047 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G033082P04AtanDown = N3.frac (133215992047) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (133215992047 : Int) * 1099511627776 = (133215992047 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G033082P04AtanRatio) = q11EdgeS002G033082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G033082P04AtanUp_exact : rup q11EdgeS002G033082P04AtanRatio = q11EdgeS002G033082P04AtanUp := by
  have hBridge1 : q11EdgeS002G033082P04AtanRatio = N3.frac (3811977832031250) (31462543548496901) := rfl
  have hInt2 : 0 < (31462543548496901 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((133215992048 : Int)-1) * 31462543548496901 < (3811977832031250 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7752877579853652 rfl
  have hInt4 : (3811977832031250 : Int) * 1099511627776 ≤ (133215992048 : Int) * 31462543548496901 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23709665968643248 rfl
  have hBridge5 : (rup q11EdgeS002G033082P04AtanRatio) = N3.frac (133215992048) 1099511627776 := root129_rup_cert (133215992048 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G033082P04AtanUp = N3.frac (8325999503) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (133215992048 : Int) * 68719476736 = (8325999503 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G033082P04AtanRatio) = q11EdgeS002G033082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G033082P04AtanH0 : Rat := ((8904095677311495104851773950099110670154944066858574084283917400695029120619890383251799061145033889342269139186513794668773 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS002G033082P04AtanH1 : Rat := ((2445561037174348529687842048275881452424701708010451523664783603215730919537959223345233800907455163 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS002G033082P04AtanH2 : Rat := ((1211731251994619439670368326615902281208507823039949608880922301252767368613 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G033082P04AtanH3 : Rat := ((143056529599038091059869991559055163950427967516159 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G033082P04AtanH4 : Rat := ((13138465510927323616516055 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G033082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G033082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G033082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G033082P04AtanP1 : Rat := ((17746500537066367250209 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G033082P04AtanP2 : Rat := ((314938281312096861251950868336366304010543681 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G033082P04AtanP3 : Rat := ((5589052378447885600519992938438092691020073126600601009651050879329 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G033082P04AtanP4 : Rat := ((99186121035817459073774279543944538474295736850278498122929695633443710017161217209029761 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G033082P04AtanP5 : Rat := ((1760206550231664243798755030100599662132788132306020667820729790228412566929044793866646473021884331802414470049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G033082P04AtanP6 : Rat := ((31237506489033967045517050649394413819786926979493730442373219311838804620408911015341755814455942862138225336402536533397064119490241 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G033082P04AtanH6_exact : hsum (-q11EdgeS002G033082P04AtanDown ^ 2) 6 0 = q11EdgeS002G033082P04AtanH6 := by
  have hBridge1 : q11EdgeS002G033082P04AtanDown = N3.frac (133215992047) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (133215992047 : Int) * (133215992047 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17746500537066367250209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G033082P04AtanDown * q11EdgeS002G033082P04AtanDown) = N3.frac (17746500537066367250209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P04AtanDown ^ 2) = (q11EdgeS002G033082P04AtanDown * q11EdgeS002G033082P04AtanDown) := pow_two q11EdgeS002G033082P04AtanDown
  have hBridge8 : (q11EdgeS002G033082P04AtanDown ^ 2) = N3.frac (17746500537066367250209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G033082P04AtanDown ^ 2)) = N3.frac (-17746500537066367250209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17746500537066367250209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G033082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G033082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G033082P04AtanH5_exact : hsum (-q11EdgeS002G033082P04AtanDown ^ 2) 5 1 = q11EdgeS002G033082P04AtanH5 := by
  have hBridge1 : q11EdgeS002G033082P04AtanDown = N3.frac (133215992047) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (133215992047 : Int) * (133215992047 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17746500537066367250209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G033082P04AtanDown * q11EdgeS002G033082P04AtanDown) = N3.frac (17746500537066367250209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P04AtanDown ^ 2) = (q11EdgeS002G033082P04AtanDown * q11EdgeS002G033082P04AtanDown) := pow_two q11EdgeS002G033082P04AtanDown
  have hBridge8 : (q11EdgeS002G033082P04AtanDown ^ 2) = N3.frac (17746500537066367250209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G033082P04AtanDown ^ 2)) = N3.frac (-17746500537066367250209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17746500537066367250209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G033082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G033082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-17746500537066367250209 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G033082P04AtanDown ^ 2)) * q11EdgeS002G033082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G033082P04AtanDown ^ 2)) * q11EdgeS002G033082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G033082P04AtanDown ^ 2)) * q11EdgeS002G033082P04AtanH6)) = q11EdgeS002G033082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G033082P04AtanDown ^ 2) 5 0 q11EdgeS002G033082P04AtanH6 q11EdgeS002G033082P04AtanH5 q11EdgeS002G033082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_67b20e534fdeaee6 : q11EdgeS002G033082P04AtanH4 = N3.frac (13138465510927323616516055) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G033082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082P04AtanH4_exact : hsum (-q11EdgeS002G033082P04AtanDown ^ 2) 4 2 = q11EdgeS002G033082P04AtanH4 := by
  have hBridge1 : q11EdgeS002G033082P04AtanDown = N3.frac (133215992047) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (133215992047 : Int) * (133215992047 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17746500537066367250209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G033082P04AtanDown * q11EdgeS002G033082P04AtanDown) = N3.frac (17746500537066367250209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P04AtanDown ^ 2) = (q11EdgeS002G033082P04AtanDown * q11EdgeS002G033082P04AtanDown) := pow_two q11EdgeS002G033082P04AtanDown
  have hBridge8 : (q11EdgeS002G033082P04AtanDown ^ 2) = N3.frac (17746500537066367250209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G033082P04AtanDown ^ 2)) = N3.frac (-17746500537066367250209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17746500537066367250209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G033082P04AtanH4 = N3.frac (13138465510927323616516055) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_67b20e534fdeaee6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G033082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-17746500537066367250209 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-17746500537066367250209 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G033082P04AtanDown ^ 2)) * q11EdgeS002G033082P04AtanH5) = N3.frac (-17746500537066367250209) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-17746500537066367250209 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13138465510927323616516055 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G033082P04AtanDown ^ 2)) * q11EdgeS002G033082P04AtanH5)) = N3.frac (13138465510927323616516055) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13138465510927323616516055 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13138465510927323616516055 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G033082P04AtanDown ^ 2)) * q11EdgeS002G033082P04AtanH5)) = q11EdgeS002G033082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G033082P04AtanDown ^ 2) 4 1 q11EdgeS002G033082P04AtanH5 q11EdgeS002G033082P04AtanH4 q11EdgeS002G033082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_2472d1a17c8daa9b : q11EdgeS002G033082P04AtanH3 = N3.frac (143056529599038091059869991559055163950427967516159) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G033082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082P04AtanH3_exact : hsum (-q11EdgeS002G033082P04AtanDown ^ 2) 3 3 = q11EdgeS002G033082P04AtanH3 := by
  have hBridge1 : q11EdgeS002G033082P04AtanDown = N3.frac (133215992047) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (133215992047 : Int) * (133215992047 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17746500537066367250209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G033082P04AtanDown * q11EdgeS002G033082P04AtanDown) = N3.frac (17746500537066367250209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P04AtanDown ^ 2) = (q11EdgeS002G033082P04AtanDown * q11EdgeS002G033082P04AtanDown) := pow_two q11EdgeS002G033082P04AtanDown
  have hBridge8 : (q11EdgeS002G033082P04AtanDown ^ 2) = N3.frac (17746500537066367250209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G033082P04AtanDown ^ 2)) = N3.frac (-17746500537066367250209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17746500537066367250209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G033082P04AtanH3 = N3.frac (143056529599038091059869991559055163950427967516159) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2472d1a17c8daa9b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G033082P04AtanH4 = N3.frac (13138465510927323616516055) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_67b20e534fdeaee6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-17746500537066367250209 : Int) * (13138465510927323616516055 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-233161785245899691756400982836693570787050605495 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G033082P04AtanDown ^ 2)) * q11EdgeS002G033082P04AtanH4) = N3.frac (-233161785245899691756400982836693570787050605495) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-233161785245899691756400982836693570787050605495 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143056529599038091059869991559055163950427967516159 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G033082P04AtanDown ^ 2)) * q11EdgeS002G033082P04AtanH4)) = N3.frac (143056529599038091059869991559055163950427967516159) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143056529599038091059869991559055163950427967516159 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143056529599038091059869991559055163950427967516159 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G033082P04AtanDown ^ 2)) * q11EdgeS002G033082P04AtanH4)) = q11EdgeS002G033082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G033082P04AtanDown ^ 2) 3 2 q11EdgeS002G033082P04AtanH4 q11EdgeS002G033082P04AtanH3 q11EdgeS002G033082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_62e7191539cd02e7 : q11EdgeS002G033082P04AtanH2 = N3.frac (1211731251994619439670368326615902281208507823039949608880922301252767368613) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G033082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082P04AtanH2_exact : hsum (-q11EdgeS002G033082P04AtanDown ^ 2) 2 4 = q11EdgeS002G033082P04AtanH2 := by
  have hBridge1 : q11EdgeS002G033082P04AtanDown = N3.frac (133215992047) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (133215992047 : Int) * (133215992047 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17746500537066367250209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G033082P04AtanDown * q11EdgeS002G033082P04AtanDown) = N3.frac (17746500537066367250209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P04AtanDown ^ 2) = (q11EdgeS002G033082P04AtanDown * q11EdgeS002G033082P04AtanDown) := pow_two q11EdgeS002G033082P04AtanDown
  have hBridge8 : (q11EdgeS002G033082P04AtanDown ^ 2) = N3.frac (17746500537066367250209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G033082P04AtanDown ^ 2)) = N3.frac (-17746500537066367250209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17746500537066367250209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G033082P04AtanH2 = N3.frac (1211731251994619439670368326615902281208507823039949608880922301252767368613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_62e7191539cd02e7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G033082P04AtanH3 = N3.frac (143056529599038091059869991559055163950427967516159) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2472d1a17c8daa9b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-17746500537066367250209 : Int) * (143056529599038091059869991559055163950427967516159 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-2538752779360180146171368279788050051987703498970865819470159248603627231 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G033082P04AtanDown ^ 2)) * q11EdgeS002G033082P04AtanH3) = N3.frac (-2538752779360180146171368279788050051987703498970865819470159248603627231) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-2538752779360180146171368279788050051987703498970865819470159248603627231 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1211731251994619439670368326615902281208507823039949608880922301252767368613 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G033082P04AtanDown ^ 2)) * q11EdgeS002G033082P04AtanH3)) = N3.frac (1211731251994619439670368326615902281208507823039949608880922301252767368613) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1211731251994619439670368326615902281208507823039949608880922301252767368613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1211731251994619439670368326615902281208507823039949608880922301252767368613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G033082P04AtanDown ^ 2)) * q11EdgeS002G033082P04AtanH3)) = q11EdgeS002G033082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G033082P04AtanDown ^ 2) 2 3 q11EdgeS002G033082P04AtanH3 q11EdgeS002G033082P04AtanH2 q11EdgeS002G033082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_06aeb05514d547f4 : q11EdgeS002G033082P04AtanH1 = N3.frac (2445561037174348529687842048275881452424701708010451523664783603215730919537959223345233800907455163) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G033082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082P04AtanH1_exact : hsum (-q11EdgeS002G033082P04AtanDown ^ 2) 1 5 = q11EdgeS002G033082P04AtanH1 := by
  have hBridge1 : q11EdgeS002G033082P04AtanDown = N3.frac (133215992047) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (133215992047 : Int) * (133215992047 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17746500537066367250209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G033082P04AtanDown * q11EdgeS002G033082P04AtanDown) = N3.frac (17746500537066367250209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P04AtanDown ^ 2) = (q11EdgeS002G033082P04AtanDown * q11EdgeS002G033082P04AtanDown) := pow_two q11EdgeS002G033082P04AtanDown
  have hBridge8 : (q11EdgeS002G033082P04AtanDown ^ 2) = N3.frac (17746500537066367250209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G033082P04AtanDown ^ 2)) = N3.frac (-17746500537066367250209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17746500537066367250209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G033082P04AtanH1 = N3.frac (2445561037174348529687842048275881452424701708010451523664783603215730919537959223345233800907455163) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_06aeb05514d547f4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G033082P04AtanH2 = N3.frac (1211731251994619439670368326615902281208507823039949608880922301252767368613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_62e7191539cd02e7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-17746500537066367250209 : Int) * (1211731251994619439670368326615902281208507823039949608880922301252767368613 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-21503989314302615478408022349951239941422015311482425624049453818932863738680611931287409504290117 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G033082P04AtanDown ^ 2)) * q11EdgeS002G033082P04AtanH2) = N3.frac (-21503989314302615478408022349951239941422015311482425624049453818932863738680611931287409504290117) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-21503989314302615478408022349951239941422015311482425624049453818932863738680611931287409504290117 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2445561037174348529687842048275881452424701708010451523664783603215730919537959223345233800907455163 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G033082P04AtanDown ^ 2)) * q11EdgeS002G033082P04AtanH2)) = N3.frac (2445561037174348529687842048275881452424701708010451523664783603215730919537959223345233800907455163) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2445561037174348529687842048275881452424701708010451523664783603215730919537959223345233800907455163 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2445561037174348529687842048275881452424701708010451523664783603215730919537959223345233800907455163 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G033082P04AtanDown ^ 2)) * q11EdgeS002G033082P04AtanH2)) = q11EdgeS002G033082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G033082P04AtanDown ^ 2) 1 4 q11EdgeS002G033082P04AtanH2 q11EdgeS002G033082P04AtanH1 q11EdgeS002G033082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_01b44f949c6193b6 : q11EdgeS002G033082P04AtanH0 = N3.frac (8904095677311495104851773950099110670154944066858574084283917400695029120619890383251799061145033889342269139186513794668773) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G033082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082P04AtanH0_exact : hsum (-q11EdgeS002G033082P04AtanDown ^ 2) 0 6 = q11EdgeS002G033082P04AtanH0 := by
  have hBridge1 : q11EdgeS002G033082P04AtanDown = N3.frac (133215992047) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (133215992047 : Int) * (133215992047 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17746500537066367250209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G033082P04AtanDown * q11EdgeS002G033082P04AtanDown) = N3.frac (17746500537066367250209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P04AtanDown ^ 2) = (q11EdgeS002G033082P04AtanDown * q11EdgeS002G033082P04AtanDown) := pow_two q11EdgeS002G033082P04AtanDown
  have hBridge8 : (q11EdgeS002G033082P04AtanDown ^ 2) = N3.frac (17746500537066367250209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G033082P04AtanDown ^ 2)) = N3.frac (-17746500537066367250209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17746500537066367250209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G033082P04AtanH0 = N3.frac (8904095677311495104851773950099110670154944066858574084283917400695029120619890383251799061145033889342269139186513794668773) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_01b44f949c6193b6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G033082P04AtanH1 = N3.frac (2445561037174348529687842048275881452424701708010451523664783603215730919537959223345233800907455163) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_06aeb05514d547f4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-17746500537066367250209 : Int) * (2445561037174348529687842048275881452424701708010451523664783603215730919537959223345233800907455163 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-43400150259643158305985980891325474397486505294685387674317269718314889668464356139922087970643696583135351699056269879067 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G033082P04AtanDown ^ 2)) * q11EdgeS002G033082P04AtanH1) = N3.frac (-43400150259643158305985980891325474397486505294685387674317269718314889668464356139922087970643696583135351699056269879067) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-43400150259643158305985980891325474397486505294685387674317269718314889668464356139922087970643696583135351699056269879067 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8904095677311495104851773950099110670154944066858574084283917400695029120619890383251799061145033889342269139186513794668773 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G033082P04AtanDown ^ 2)) * q11EdgeS002G033082P04AtanH1)) = N3.frac (8904095677311495104851773950099110670154944066858574084283917400695029120619890383251799061145033889342269139186513794668773) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8904095677311495104851773950099110670154944066858574084283917400695029120619890383251799061145033889342269139186513794668773 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8904095677311495104851773950099110670154944066858574084283917400695029120619890383251799061145033889342269139186513794668773 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G033082P04AtanDown ^ 2)) * q11EdgeS002G033082P04AtanH1)) = q11EdgeS002G033082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G033082P04AtanDown ^ 2) 0 5 q11EdgeS002G033082P04AtanH1 q11EdgeS002G033082P04AtanH0 q11EdgeS002G033082P04AtanH1_exact hBridge33
theorem q11EdgeS002G033082P04AtanP0_exact : (q11EdgeS002G033082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G033082P04AtanP0 := by
  have hBridge1 : q11EdgeS002G033082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G033082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_06ab35c78e8bfecd : q11EdgeS002G033082P04AtanP1 = N3.frac (17746500537066367250209) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G033082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082P04AtanP1_exact : (q11EdgeS002G033082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G033082P04AtanP1 := by
  have hBridge1 : q11EdgeS002G033082P04AtanP1 = N3.frac (17746500537066367250209) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_06ab35c78e8bfecd
  have hBridge2 : q11EdgeS002G033082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G033082P04AtanDown = N3.frac (133215992047) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (133215992047 : Int) * (133215992047 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17746500537066367250209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G033082P04AtanDown * q11EdgeS002G033082P04AtanDown) = N3.frac (17746500537066367250209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082P04AtanDown ^ 2) = (q11EdgeS002G033082P04AtanDown * q11EdgeS002G033082P04AtanDown) := pow_two q11EdgeS002G033082P04AtanDown
  have hBridge10 : (q11EdgeS002G033082P04AtanDown ^ 2) = N3.frac (17746500537066367250209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (17746500537066367250209 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17746500537066367250209 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G033082P04AtanP0 * (q11EdgeS002G033082P04AtanDown ^ 2)) = N3.frac (17746500537066367250209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17746500537066367250209 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (17746500537066367250209 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G033082P04AtanP0 * (q11EdgeS002G033082P04AtanDown ^ 2)) = q11EdgeS002G033082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082P04AtanDown ^ 2) 0 q11EdgeS002G033082P04AtanP0 q11EdgeS002G033082P04AtanP1 q11EdgeS002G033082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_df592fea103293d2 : q11EdgeS002G033082P04AtanP2 = N3.frac (314938281312096861251950868336366304010543681) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G033082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082P04AtanP2_exact : (q11EdgeS002G033082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G033082P04AtanP2 := by
  have hBridge1 : q11EdgeS002G033082P04AtanP2 = N3.frac (314938281312096861251950868336366304010543681) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_df592fea103293d2
  have hBridge2 : q11EdgeS002G033082P04AtanP1 = N3.frac (17746500537066367250209) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_06ab35c78e8bfecd
  have hBridge3 : q11EdgeS002G033082P04AtanDown = N3.frac (133215992047) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (133215992047 : Int) * (133215992047 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17746500537066367250209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G033082P04AtanDown * q11EdgeS002G033082P04AtanDown) = N3.frac (17746500537066367250209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082P04AtanDown ^ 2) = (q11EdgeS002G033082P04AtanDown * q11EdgeS002G033082P04AtanDown) := pow_two q11EdgeS002G033082P04AtanDown
  have hBridge10 : (q11EdgeS002G033082P04AtanDown ^ 2) = N3.frac (17746500537066367250209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17746500537066367250209 : Int) * (17746500537066367250209 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (314938281312096861251950868336366304010543681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G033082P04AtanP1 * (q11EdgeS002G033082P04AtanDown ^ 2)) = N3.frac (314938281312096861251950868336366304010543681) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (314938281312096861251950868336366304010543681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (314938281312096861251950868336366304010543681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G033082P04AtanP1 * (q11EdgeS002G033082P04AtanDown ^ 2)) = q11EdgeS002G033082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082P04AtanDown ^ 2) 1 q11EdgeS002G033082P04AtanP1 q11EdgeS002G033082P04AtanP2 q11EdgeS002G033082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_122fe8d7bc11a008 : q11EdgeS002G033082P04AtanP3 = N3.frac (5589052378447885600519992938438092691020073126600601009651050879329) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G033082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082P04AtanP3_exact : (q11EdgeS002G033082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G033082P04AtanP3 := by
  have hBridge1 : q11EdgeS002G033082P04AtanP3 = N3.frac (5589052378447885600519992938438092691020073126600601009651050879329) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_122fe8d7bc11a008
  have hBridge2 : q11EdgeS002G033082P04AtanP2 = N3.frac (314938281312096861251950868336366304010543681) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_df592fea103293d2
  have hBridge3 : q11EdgeS002G033082P04AtanDown = N3.frac (133215992047) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (133215992047 : Int) * (133215992047 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17746500537066367250209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G033082P04AtanDown * q11EdgeS002G033082P04AtanDown) = N3.frac (17746500537066367250209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082P04AtanDown ^ 2) = (q11EdgeS002G033082P04AtanDown * q11EdgeS002G033082P04AtanDown) := pow_two q11EdgeS002G033082P04AtanDown
  have hBridge10 : (q11EdgeS002G033082P04AtanDown ^ 2) = N3.frac (17746500537066367250209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (314938281312096861251950868336366304010543681 : Int) * (17746500537066367250209 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (5589052378447885600519992938438092691020073126600601009651050879329 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G033082P04AtanP2 * (q11EdgeS002G033082P04AtanDown ^ 2)) = N3.frac (5589052378447885600519992938438092691020073126600601009651050879329) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5589052378447885600519992938438092691020073126600601009651050879329 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (5589052378447885600519992938438092691020073126600601009651050879329 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G033082P04AtanP2 * (q11EdgeS002G033082P04AtanDown ^ 2)) = q11EdgeS002G033082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082P04AtanDown ^ 2) 2 q11EdgeS002G033082P04AtanP2 q11EdgeS002G033082P04AtanP3 q11EdgeS002G033082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a2b415d60d60a5a9 : q11EdgeS002G033082P04AtanP4 = N3.frac (99186121035817459073774279543944538474295736850278498122929695633443710017161217209029761) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G033082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082P04AtanP4_exact : (q11EdgeS002G033082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G033082P04AtanP4 := by
  have hBridge1 : q11EdgeS002G033082P04AtanP4 = N3.frac (99186121035817459073774279543944538474295736850278498122929695633443710017161217209029761) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a2b415d60d60a5a9
  have hBridge2 : q11EdgeS002G033082P04AtanP3 = N3.frac (5589052378447885600519992938438092691020073126600601009651050879329) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_122fe8d7bc11a008
  have hBridge3 : q11EdgeS002G033082P04AtanDown = N3.frac (133215992047) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (133215992047 : Int) * (133215992047 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17746500537066367250209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G033082P04AtanDown * q11EdgeS002G033082P04AtanDown) = N3.frac (17746500537066367250209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082P04AtanDown ^ 2) = (q11EdgeS002G033082P04AtanDown * q11EdgeS002G033082P04AtanDown) := pow_two q11EdgeS002G033082P04AtanDown
  have hBridge10 : (q11EdgeS002G033082P04AtanDown ^ 2) = N3.frac (17746500537066367250209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5589052378447885600519992938438092691020073126600601009651050879329 : Int) * (17746500537066367250209 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (99186121035817459073774279543944538474295736850278498122929695633443710017161217209029761 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G033082P04AtanP3 * (q11EdgeS002G033082P04AtanDown ^ 2)) = N3.frac (99186121035817459073774279543944538474295736850278498122929695633443710017161217209029761) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (99186121035817459073774279543944538474295736850278498122929695633443710017161217209029761 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (99186121035817459073774279543944538474295736850278498122929695633443710017161217209029761 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G033082P04AtanP3 * (q11EdgeS002G033082P04AtanDown ^ 2)) = q11EdgeS002G033082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082P04AtanDown ^ 2) 3 q11EdgeS002G033082P04AtanP3 q11EdgeS002G033082P04AtanP4 q11EdgeS002G033082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_7d37114824f49ff2 : q11EdgeS002G033082P04AtanP5 = N3.frac (1760206550231664243798755030100599662132788132306020667820729790228412566929044793866646473021884331802414470049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G033082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082P04AtanP5_exact : (q11EdgeS002G033082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G033082P04AtanP5 := by
  have hBridge1 : q11EdgeS002G033082P04AtanP5 = N3.frac (1760206550231664243798755030100599662132788132306020667820729790228412566929044793866646473021884331802414470049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7d37114824f49ff2
  have hBridge2 : q11EdgeS002G033082P04AtanP4 = N3.frac (99186121035817459073774279543944538474295736850278498122929695633443710017161217209029761) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a2b415d60d60a5a9
  have hBridge3 : q11EdgeS002G033082P04AtanDown = N3.frac (133215992047) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (133215992047 : Int) * (133215992047 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17746500537066367250209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G033082P04AtanDown * q11EdgeS002G033082P04AtanDown) = N3.frac (17746500537066367250209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082P04AtanDown ^ 2) = (q11EdgeS002G033082P04AtanDown * q11EdgeS002G033082P04AtanDown) := pow_two q11EdgeS002G033082P04AtanDown
  have hBridge10 : (q11EdgeS002G033082P04AtanDown ^ 2) = N3.frac (17746500537066367250209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (99186121035817459073774279543944538474295736850278498122929695633443710017161217209029761 : Int) * (17746500537066367250209 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1760206550231664243798755030100599662132788132306020667820729790228412566929044793866646473021884331802414470049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G033082P04AtanP4 * (q11EdgeS002G033082P04AtanDown ^ 2)) = N3.frac (1760206550231664243798755030100599662132788132306020667820729790228412566929044793866646473021884331802414470049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1760206550231664243798755030100599662132788132306020667820729790228412566929044793866646473021884331802414470049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1760206550231664243798755030100599662132788132306020667820729790228412566929044793866646473021884331802414470049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G033082P04AtanP4 * (q11EdgeS002G033082P04AtanDown ^ 2)) = q11EdgeS002G033082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082P04AtanDown ^ 2) 4 q11EdgeS002G033082P04AtanP4 q11EdgeS002G033082P04AtanP5 q11EdgeS002G033082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_8e7b5452dab3861a : q11EdgeS002G033082P04AtanP6 = N3.frac (31237506489033967045517050649394413819786926979493730442373219311838804620408911015341755814455942862138225336402536533397064119490241) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G033082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082P04AtanP6_exact : (q11EdgeS002G033082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G033082P04AtanP6 := by
  have hBridge1 : q11EdgeS002G033082P04AtanP6 = N3.frac (31237506489033967045517050649394413819786926979493730442373219311838804620408911015341755814455942862138225336402536533397064119490241) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_8e7b5452dab3861a
  have hBridge2 : q11EdgeS002G033082P04AtanP5 = N3.frac (1760206550231664243798755030100599662132788132306020667820729790228412566929044793866646473021884331802414470049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7d37114824f49ff2
  have hBridge3 : q11EdgeS002G033082P04AtanDown = N3.frac (133215992047) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (133215992047 : Int) * (133215992047 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17746500537066367250209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G033082P04AtanDown * q11EdgeS002G033082P04AtanDown) = N3.frac (17746500537066367250209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082P04AtanDown ^ 2) = (q11EdgeS002G033082P04AtanDown * q11EdgeS002G033082P04AtanDown) := pow_two q11EdgeS002G033082P04AtanDown
  have hBridge10 : (q11EdgeS002G033082P04AtanDown ^ 2) = N3.frac (17746500537066367250209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1760206550231664243798755030100599662132788132306020667820729790228412566929044793866646473021884331802414470049 : Int) * (17746500537066367250209 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (31237506489033967045517050649394413819786926979493730442373219311838804620408911015341755814455942862138225336402536533397064119490241 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G033082P04AtanP5 * (q11EdgeS002G033082P04AtanDown ^ 2)) = N3.frac (31237506489033967045517050649394413819786926979493730442373219311838804620408911015341755814455942862138225336402536533397064119490241) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (31237506489033967045517050649394413819786926979493730442373219311838804620408911015341755814455942862138225336402536533397064119490241 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (31237506489033967045517050649394413819786926979493730442373219311838804620408911015341755814455942862138225336402536533397064119490241 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G033082P04AtanP5 * (q11EdgeS002G033082P04AtanDown ^ 2)) = q11EdgeS002G033082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082P04AtanDown ^ 2) 5 q11EdgeS002G033082P04AtanP5 q11EdgeS002G033082P04AtanP6 q11EdgeS002G033082P04AtanP5_exact hBridge19
def q11EdgeS002G033082P04AtanSeries : QI := ⟨((18641857621085692731089733136590905745968139023528900241422774679984063067087115390281643299569802643162134284650864840064496450148230143705317144588952825421273 : Rat) / (45045 * 2 ^ 520)), ((18641857621255149948971675037390763617562918673119651772498360514704527831682706575970940217710016178974958742213003875426594448327071493958182351149632951755303 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G033082P04AtanShifted : QI := ⟨((18641857621085692731089733136590905745968139023528900241422774679984063067087115390281643299569802643162134284650864840064496450148230143705317144588952825421273 : Rat) / (45045 * 2 ^ 520)), ((18641857621255149948971675037390763617562918673119651772498360514704527831682706575970940217710016178974958742213003875426594448327071493958182351149632951755303 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G033082P04AtanPositive : QI := ⟨((4276709379222236449040635690344526613353146567342666367552548063183329281215306675431943429650183765711783936553234943157509053229750994163089944780594796847280224455462405557 : Rat) / (859165191650390625 * 2 ^ 520)), ((4276709379225468588983853996453026448522427171768617465513122024774245967178193966424429027258379682421349599034469056592004574375484150145652402941649374043122461789922343499 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS002G033082P04AtanValue : QI := ⟨((797269501545 : Rat) / 549755813888), ((398634750773 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_7bad70ad6f18c4f1 : q11EdgeS002G033082P04AtanSeries.lo = N3.frac (18641857621085692731089733136590905745968139023528900241422774679984063067087115390281643299569802643162134284650864840064496450148230143705317144588952825421273) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G033082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1c3a0dab4de2ec37 : q11EdgeS002G033082P04AtanSeries.hi = N3.frac (18641857621255149948971675037390763617562918673119651772498360514704527831682706575970940217710016178974958742213003875426594448327071493958182351149632951755303) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G033082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082P04AtanSeries_exact : atser q11EdgeS002G033082P04AtanRatio = q11EdgeS002G033082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G033082P04AtanRatio q11EdgeS002G033082P04AtanDown q11EdgeS002G033082P04AtanUp q11EdgeS002G033082P04AtanH0 q11EdgeS002G033082P04AtanP6 q11EdgeS002G033082P04AtanSeries
    q11EdgeS002G033082P04AtanDown_exact q11EdgeS002G033082P04AtanUp_exact q11EdgeS002G033082P04AtanH0_exact q11EdgeS002G033082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G033082P04AtanDown = N3.frac (133215992047) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G033082P04AtanUp = N3.frac (8325999503) (68719476736) := rfl
  have hBridge6 : q11EdgeS002G033082P04AtanH0 = N3.frac (8904095677311495104851773950099110670154944066858574084283917400695029120619890383251799061145033889342269139186513794668773) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_01b44f949c6193b6
  have hBridge7 : q11EdgeS002G033082P04AtanP6 = N3.frac (31237506489033967045517050649394413819786926979493730442373219311838804620408911015341755814455942862138225336402536533397064119490241) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_8e7b5452dab3861a
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (133215992047 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 133215992047 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G033082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (133215992047 : Int) * (8904095677311495104851773950099110670154944066858574084283917400695029120619890383251799061145033889342269139186513794668773 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (1186167938934455210229613349650244901897133869068361641485726648140993911604932721005283445727938901316165203706804157720251054967248331 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G033082P04AtanDown * q11EdgeS002G033082P04AtanH0) = N3.frac (1186167938934455210229613349650244901897133869068361641485726648140993911604932721005283445727938901316165203706804157720251054967248331) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (133215992047 : Int) * (31237506489033967045517050649394413819786926979493730442373219311838804620408911015341755814455942862138225336402536533397064119490241 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (4161335416011259846648459506312622416782962155734806526697552575651705009258380343707698037565578891954492243828894206423650243635161002750113327 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G033082P04AtanDown * q11EdgeS002G033082P04AtanP6) = N3.frac (4161335416011259846648459506312622416782962155734806526697552575651705009258380343707698037565578891954492243828894206423650243635161002750113327) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (4161335416011259846648459506312622416782962155734806526697552575651705009258380343707698037565578891954492243828894206423650243635161002750113327 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (4161335416011259846648459506312622416782962155734806526697552575651705009258380343707698037565578891954492243828894206423650243635161002750113327 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G033082P04AtanDown * q11EdgeS002G033082P04AtanP6) / (13 : Rat)) = N3.frac (4161335416011259846648459506312622416782962155734806526697552575651705009258380343707698037565578891954492243828894206423650243635161002750113327) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((1186167938934455210229613349650244901897133869068361641485726648140993911604932721005283445727938901316165203706804157720251054967248331 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (4161335416011259846648459506312622416782962155734806526697552575651705009258380343707698037565578891954492243828894206423650243635161002750113327 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (18641857621085692731089733136590905745968139023528900241422774679984063067087115390281643299569802643162134284650864840064496450148230143705317144588952825421273 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G033082P04AtanDown * q11EdgeS002G033082P04AtanH0) - ((q11EdgeS002G033082P04AtanDown * q11EdgeS002G033082P04AtanP6) / (13 : Rat))) = N3.frac (18641857621085692731089733136590905745968139023528900241422774679984063067087115390281643299569802643162134284650864840064496450148230143705317144588952825421273) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((1186167938934455210229613349650244901897133869068361641485726648140993911604932721005283445727938901316165203706804157720251054967248331 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (4161335416011259846648459506312622416782962155734806526697552575651705009258380343707698037565578891954492243828894206423650243635161002750113327 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (18641857621114530785522691167328179570346885496877206169162016889214077106436381705995803875351696990562463746372109471314230686998746039893708810338011110777383 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G033082P04AtanDown * q11EdgeS002G033082P04AtanH0) + ((q11EdgeS002G033082P04AtanDown * q11EdgeS002G033082P04AtanP6) / (13 : Rat))) = N3.frac (18641857621114530785522691167328179570346885496877206169162016889214077106436381705995803875351696990562463746372109471314230686998746039893708810338011110777383) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((8325999503 : Int) * 1099511627776 - (133215992047 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G033082P04AtanUp - q11EdgeS002G033082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((18641857621114530785522691167328179570346885496877206169162016889214077106436381705995803875351696990562463746372109471314230686998746039893708810338011110777383 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (18641857621255149948971675037390763617562918673119651772498360514704527831682706575970940217710016178974958742213003875426594448327071493958182351149632951755303 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G033082P04AtanDown * q11EdgeS002G033082P04AtanH0) + ((q11EdgeS002G033082P04AtanDown * q11EdgeS002G033082P04AtanP6) / (13 : Rat))) + (q11EdgeS002G033082P04AtanUp - q11EdgeS002G033082P04AtanDown)) = N3.frac (18641857621255149948971675037390763617562918673119651772498360514704527831682706575970940217710016178974958742213003875426594448327071493958182351149632951755303) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G033082P04AtanSeries.lo = N3.frac (18641857621085692731089733136590905745968139023528900241422774679984063067087115390281643299569802643162134284650864840064496450148230143705317144588952825421273) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7bad70ad6f18c4f1
  have hBridge52 : q11EdgeS002G033082P04AtanSeries.hi = N3.frac (18641857621255149948971675037390763617562918673119651772498360514704527831682706575970940217710016178974958742213003875426594448327071493958182351149632951755303) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1c3a0dab4de2ec37
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (18641857621085692731089733136590905745968139023528900241422774679984063067087115390281643299569802643162134284650864840064496450148230143705317144588952825421273 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (18641857621085692731089733136590905745968139023528900241422774679984063067087115390281643299569802643162134284650864840064496450148230143705317144588952825421273 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G033082P04AtanDown * q11EdgeS002G033082P04AtanH0) - ((q11EdgeS002G033082P04AtanDown * q11EdgeS002G033082P04AtanP6) / (13 : Rat))) = q11EdgeS002G033082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (18641857621255149948971675037390763617562918673119651772498360514704527831682706575970940217710016178974958742213003875426594448327071493958182351149632951755303 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (18641857621255149948971675037390763617562918673119651772498360514704527831682706575970940217710016178974958742213003875426594448327071493958182351149632951755303 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G033082P04AtanDown * q11EdgeS002G033082P04AtanH0) + ((q11EdgeS002G033082P04AtanDown * q11EdgeS002G033082P04AtanP6) / (13 : Rat))) + (q11EdgeS002G033082P04AtanUp - q11EdgeS002G033082P04AtanDown)) = q11EdgeS002G033082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_ce9ebf0c6f46d312 : q11EdgeS002G033082P04AtanShifted.lo = N3.frac (18641857621085692731089733136590905745968139023528900241422774679984063067087115390281643299569802643162134284650864840064496450148230143705317144588952825421273) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G033082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_19c9529450427bc0 : q11EdgeS002G033082P04AtanShifted.hi = N3.frac (18641857621255149948971675037390763617562918673119651772498360514704527831682706575970940217710016178974958742213003875426594448327071493958182351149632951755303) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G033082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082P04AtanShifted_exact : atanS q11EdgeS002G033082P04AtanReduced = q11EdgeS002G033082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G033082P04AtanReduced q11EdgeS002G033082P04AtanRatio q11EdgeS002G033082P04AtanIndex q11EdgeS002G033082P04AtanSeries q11EdgeS002G033082P04AtanShifted
    q11EdgeS002G033082P04AtanIndex_exact q11EdgeS002G033082P04AtanRatio_exact q11EdgeS002G033082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G033082P04AtanSeries.lo = N3.frac (18641857621085692731089733136590905745968139023528900241422774679984063067087115390281643299569802643162134284650864840064496450148230143705317144588952825421273) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7bad70ad6f18c4f1
  have hBridge5 : q11EdgeS002G033082P04AtanSeries.hi = N3.frac (18641857621255149948971675037390763617562918673119651772498360514704527831682706575970940217710016178974958742213003875426594448327071493958182351149632951755303) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1c3a0dab4de2ec37
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (18641857621085692731089733136590905745968139023528900241422774679984063067087115390281643299569802643162134284650864840064496450148230143705317144588952825421273 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (18641857621085692731089733136590905745968139023528900241422774679984063067087115390281643299569802643162134284650864840064496450148230143705317144588952825421273 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G033082P04AtanSeries.lo) = N3.frac (18641857621085692731089733136590905745968139023528900241422774679984063067087115390281643299569802643162134284650864840064496450148230143705317144588952825421273) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (18641857621255149948971675037390763617562918673119651772498360514704527831682706575970940217710016178974958742213003875426594448327071493958182351149632951755303 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (18641857621255149948971675037390763617562918673119651772498360514704527831682706575970940217710016178974958742213003875426594448327071493958182351149632951755303 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G033082P04AtanSeries.hi) = N3.frac (18641857621255149948971675037390763617562918673119651772498360514704527831682706575970940217710016178974958742213003875426594448327071493958182351149632951755303) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G033082P04AtanShifted.lo = N3.frac (18641857621085692731089733136590905745968139023528900241422774679984063067087115390281643299569802643162134284650864840064496450148230143705317144588952825421273) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ce9ebf0c6f46d312
  have hBridge17 : q11EdgeS002G033082P04AtanShifted.hi = N3.frac (18641857621255149948971675037390763617562918673119651772498360514704527831682706575970940217710016178974958742213003875426594448327071493958182351149632951755303) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_19c9529450427bc0
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (18641857621085692731089733136590905745968139023528900241422774679984063067087115390281643299569802643162134284650864840064496450148230143705317144588952825421273 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (18641857621085692731089733136590905745968139023528900241422774679984063067087115390281643299569802643162134284650864840064496450148230143705317144588952825421273 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G033082P04AtanSeries.lo) = q11EdgeS002G033082P04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (18641857621255149948971675037390763617562918673119651772498360514704527831682706575970940217710016178974958742213003875426594448327071493958182351149632951755303 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (18641857621255149948971675037390763617562918673119651772498360514704527831682706575970940217710016178974958742213003875426594448327071493958182351149632951755303 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G033082P04AtanSeries.hi) = q11EdgeS002G033082P04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G033082P04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_723a477be0e7666e : q11EdgeS002G033082P04AtanPositive.lo = N3.frac (4276709379222236449040635690344526613353146567342666367552548063183329281215306675431943429650183765711783936553234943157509053229750994163089944780594796847280224455462405557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G033082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7ebb47b5bc98f7e5 : q11EdgeS002G033082P04AtanPositive.hi = N3.frac (4276709379225468588983853996453026448522427171768617465513122024774245967178193966424429027258379682421349599034469056592004574375484150145652402941649374043122461789922343499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G033082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082P04AtanPositive_exact : atanP q11EdgeS002G033082P04AtanMagnitude = q11EdgeS002G033082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G033082P04AtanMagnitude q11EdgeS002G033082P04AtanReduced q11EdgeS002G033082P04AtanShifted q11EdgeS002G033082P04AtanPositive
    q11EdgeS002G033082P04AtanReduced_exact q11EdgeS002G033082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G033082P04AtanMagnitude = N3.frac (31462543548496901) (3811977832031250) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3811977832031250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3811977832031249 rfl
  have hInt7 : (1 : Int) * 3811977832031250 < (31462543548496901 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27650565716465650 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G033082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G033082P04AtanShifted.lo = N3.frac (18641857621085692731089733136590905745968139023528900241422774679984063067087115390281643299569802643162134284650864840064496450148230143705317144588952825421273) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ce9ebf0c6f46d312
  have hBridge24 : q11EdgeS002G033082P04AtanShifted.hi = N3.frac (18641857621255149948971675037390763617562918673119651772498360514704527831682706575970940217710016178974958742213003875426594448327071493958182351149632951755303) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_19c9529450427bc0
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (18641857621255149948971675037390763617562918673119651772498360514704527831682706575970940217710016178974958742213003875426594448327071493958182351149632951755303 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4276709379222236449040635690344526613353146567342666367552548063183329281215306675431943429650183765711783936553234943157509053229750994163089944780594796847280224455462405557 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G033082P04AtanShifted.hi) = N3.frac (4276709379222236449040635690344526613353146567342666367552548063183329281215306675431943429650183765711783936553234943157509053229750994163089944780594796847280224455462405557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (18641857621085692731089733136590905745968139023528900241422774679984063067087115390281643299569802643162134284650864840064496450148230143705317144588952825421273 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4276709379225468588983853996453026448522427171768617465513122024774245967178193966424429027258379682421349599034469056592004574375484150145652402941649374043122461789922343499 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G033082P04AtanShifted.lo) = N3.frac (4276709379225468588983853996453026448522427171768617465513122024774245967178193966424429027258379682421349599034469056592004574375484150145652402941649374043122461789922343499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G033082P04AtanPositive.lo = N3.frac (4276709379222236449040635690344526613353146567342666367552548063183329281215306675431943429650183765711783936553234943157509053229750994163089944780594796847280224455462405557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_723a477be0e7666e
  have hBridge46 : q11EdgeS002G033082P04AtanPositive.hi = N3.frac (4276709379225468588983853996453026448522427171768617465513122024774245967178193966424429027258379682421349599034469056592004574375484150145652402941649374043122461789922343499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7ebb47b5bc98f7e5
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4276709379222236449040635690344526613353146567342666367552548063183329281215306675431943429650183765711783936553234943157509053229750994163089944780594796847280224455462405557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4276709379222236449040635690344526613353146567342666367552548063183329281215306675431943429650183765711783936553234943157509053229750994163089944780594796847280224455462405557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G033082P04AtanShifted.hi) = q11EdgeS002G033082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4276709379225468588983853996453026448522427171768617465513122024774245967178193966424429027258379682421349599034469056592004574375484150145652402941649374043122461789922343499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4276709379225468588983853996453026448522427171768617465513122024774245967178193966424429027258379682421349599034469056592004574375484150145652402941649374043122461789922343499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G033082P04AtanShifted.lo) = q11EdgeS002G033082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G033082P04AtanValue_exact : atanI q11EdgeS002G033082P04AtanArgument = q11EdgeS002G033082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G033082P04AtanArgument q11EdgeS002G033082P04AtanMagnitude q11EdgeS002G033082P04AtanPositive q11EdgeS002G033082P04AtanValue
    q11EdgeS002G033082P04AtanMagnitude_exact q11EdgeS002G033082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G033082P04AtanArgument = N3.frac (31462543548496901) (3811977832031250) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3811977832031250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3811977832031249 rfl
  have hInt7 : (0 : Int) * 3811977832031250 ≤ (31462543548496901 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31462543548496901 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G033082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G033082P04AtanPositive.lo = N3.frac (4276709379222236449040635690344526613353146567342666367552548063183329281215306675431943429650183765711783936553234943157509053229750994163089944780594796847280224455462405557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_723a477be0e7666e
  have hBridge10 : q11EdgeS002G033082P04AtanPositive.hi = N3.frac (4276709379225468588983853996453026448522427171768617465513122024774245967178193966424429027258379682421349599034469056592004574375484150145652402941649374043122461789922343499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7ebb47b5bc98f7e5
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1594539003090 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4276709379222236449040635690344526613353146567342666367552548063183329281215306675431943429650183765711783936553234943157509053229750994163089944780594796847280224455462405557 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1557850412890307685129098544786256951419735028152037979901790520413660255838429253015264254943942734756149584842393060580850586498164020420930084250801813440112748749737951232 rfl
  have hInt13 : (4276709379222236449040635690344526613353146567342666367552548063183329281215306675431943429650183765711783936553234943157509053229750994163089944780594796847280224455462405557 : Int) * 1099511627776 < ((1594539003090 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1391147185763326525565784053085727124812237791128159088943706673104146681342542053479073771232464320421084228888125807391353239924024130180813586254467024959887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS002G033082P04AtanPositive.lo) = N3.frac (1594539003090) 1099511627776 := root129_rdn_cert (1594539003090 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1594539003092 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4276709379225468588983853996453026448522427171768617465513122024774245967178193966424429027258379682421349599034469056592004574375484150145652402941649374043122461789922343499 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2162628264404461435912313783317682758470403984476951291126001325949468562628279956944550888818595064276446886814274596935137611396936914068200155121480885945878453218101428223 rfl
  have hInt17 : (4276709379225468588983853996453026448522427171768617465513122024774245967178193966424429027258379682421349599034469056592004574375484150145652402941649374043122461789922343499 : Int) * 1099511627776 ≤ (1594539003092 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 786369334249172774782568814554301317761568834803245777719495867568338374552691349549787137357811990900786926916244271037066215025251236533543515383787952454121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS002G033082P04AtanPositive.hi) = N3.frac (1594539003092) 1099511627776 := root129_rup_cert (1594539003092 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G033082P04AtanValue.lo = N3.frac (797269501545) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G033082P04AtanValue.hi = N3.frac (398634750773) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1594539003090 : Int) * 549755813888 = (797269501545 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G033082P04AtanPositive.lo) = q11EdgeS002G033082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1594539003092 : Int) * 274877906944 = (398634750773 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G033082P04AtanPositive.hi) = q11EdgeS002G033082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G033082P04 : EV := ⟨⟨((-583364858787 : Rat) / 1099511627776), ((-583364857149 : Rat) / 1099511627776)⟩, ⟨((137493122627 : Rat) / 274877906944), ((137493122877 : Rat) / 274877906944)⟩, ⟨((797269501545 : Rat) / 549755813888), ((398634750773 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS002G033082P04AtU_exact : edge q11EdgeS002G033082P04U q11EdgeS002G033082Y = q11EdgeS002G033082P04 := by
  refine q11Edge082_exact q11EdgeS002G033082P04U q11EdgeS002G033082Y q11EdgeS002G033082P04LogArgument q11EdgeS002G033082P04AtanArgument q11EdgeS002G033082P04LogValue q11EdgeS002G033082P04AtanValue q11EdgeS002G033082P04
    q11EdgeS002G033082P04LogArgument_exact q11EdgeS002G033082P04AtanArgument_exact q11EdgeS002G033082P04LogValue_exact q11EdgeS002G033082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G033082P04U = N3.frac (31462543548496901) (19218764272370000) := rfl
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
  have hInt18 : (0 : Int) * 19218764272370000 ≤ (31462543548496901 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31462543548496901 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G033082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15375011417896 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15375011417895 rfl
  have hInt22 : (0 : Int) * 15375011417896 ≤ (3049582265625 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3049582265625 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G033082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G033082P04LogValue.lo = N3.frac (137493122627) (137438953472) := rfl
  have hBridge25 : q11EdgeS002G033082P04LogValue.hi = N3.frac (137493122877) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (137493122627 : Int) * (274877906944 : Int) = (137493122627 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082P04LogValue.lo) = N3.frac (137493122627) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (137493122877 : Int) * (274877906944 : Int) = (137493122877 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082P04LogValue.hi) = N3.frac (137493122877) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G033082P04AtanValue.lo = N3.frac (797269501545) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G033082P04AtanValue.hi = N3.frac (398634750773) (274877906944) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((137493122627 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-137384784317 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082P04LogValue.lo) - (1 : Rat)) = N3.frac (-137384784317) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5282813697239192730337280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (31462543548496901 : Int) * (-137384784317 : Int) * (5282813697239192730337280000 : Int) = (-4322474759474466573427901617 : Int) * 19218764272370000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS002G033082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082P04LogValue.lo) - (1 : Rat))) = N3.frac (-4322474759474466573427901617) (5282813697239192730337280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15375011417896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8452501915582708368539648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (3049582265625 : Int) * (797269501545 : Int) * (8452501915582708368539648 : Int) = (2431338932835315537890625 : Int) * 15375011417896 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G033082Y * q11EdgeS002G033082P04AtanValue.lo) = N3.frac (2431338932835315537890625) (8452501915582708368539648) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5282813697239192730337280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8452501915582708368539648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (20635991004840596602880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-4322474759474466573427901617 : Int) * 8452501915582708368539648 + (2431338932835315537890625 : Int) * 5282813697239192730337280000) * (20635991004840596602880000 : Int) = (-10948780962704665477524457 : Int) * 5282813697239192730337280000 * 8452501915582708368539648 := rfl
  have hBridge57 : ((q11EdgeS002G033082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G033082Y * q11EdgeS002G033082P04AtanValue.lo)) = N3.frac (-10948780962704665477524457) (20635991004840596602880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((137493122877 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-137384784067 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082P04LogValue.hi) - (1 : Rat)) = N3.frac (-137384784067) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5282813697239192730337280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (31462543548496901 : Int) * (-137384784067 : Int) * (5282813697239192730337280000 : Int) = (-4322474751608830686303676367 : Int) * 19218764272370000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS002G033082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082P04LogValue.hi) - (1 : Rat))) = N3.frac (-4322474751608830686303676367) (5282813697239192730337280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15375011417896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4226250957791354184269824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (3049582265625 : Int) * (398634750773 : Int) * (4226250957791354184269824 : Int) = (1215669466419182560078125 : Int) * 15375011417896 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS002G033082Y * q11EdgeS002G033082P04AtanValue.hi) = N3.frac (1215669466419182560078125) (4226250957791354184269824) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5282813697239192730337280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4226250957791354184269824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5282813697239192730337280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-4322474751608830686303676367 : Int) * 4226250957791354184269824 + (1215669466419182560078125 : Int) * 5282813697239192730337280000) * (5282813697239192730337280000 : Int) = (-2802887918584852486206020117 : Int) * 5282813697239192730337280000 * 4226250957791354184269824 := rfl
  have hBridge77 : ((q11EdgeS002G033082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G033082Y * q11EdgeS002G033082P04AtanValue.hi)) = N3.frac (-2802887918584852486206020117) (5282813697239192730337280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (20635991004840596602880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-583364858787 : Int) * 20635991004840596602880000 ≤ (-10948780962704665477524457 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2349783941455058586042368 rfl
  have hInt80 : (-10948780962704665477524457 : Int) * 1099511627776 < ((-583364858787 : Int)+1) * 20635991004840596602880000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18286207063385538016837631 rfl
  have hBridge81 : (rdn ((q11EdgeS002G033082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G033082Y * q11EdgeS002G033082P04AtanValue.lo))) = N3.frac (-583364858787) 1099511627776 := root129_rdn_cert (-583364858787 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5282813697239192730337280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-583364857149 : Int)-1) * 5282813697239192730337280000 < (-2802887918584852486206020117 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3089297029304053186280030207 rfl
  have hInt84 : (-2802887918584852486206020117 : Int) * 1099511627776 ≤ (-583364857149 : Int) * 5282813697239192730337280000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2193516667935139544057249792 rfl
  have hBridge85 : (rup ((q11EdgeS002G033082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G033082Y * q11EdgeS002G033082P04AtanValue.hi))) = N3.frac (-583364857149) 1099511627776 := root129_rup_cert (-583364857149 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G033082P04.g.lo = N3.frac (-583364858787) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-583364858787 : Int) * 1099511627776 = (-583364858787 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G033082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G033082Y * q11EdgeS002G033082P04AtanValue.lo))) = q11EdgeS002G033082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G033082P04.g.hi = N3.frac (-583364857149) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-583364857149 : Int) * 1099511627776 = (-583364857149 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G033082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G033082Y * q11EdgeS002G033082P04AtanValue.hi))) = q11EdgeS002G033082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G033082P04.l.lo = N3.frac (137493122627) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (137493122627 : Int) * 274877906944 = (137493122627 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082P04LogValue.lo) = q11EdgeS002G033082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G033082P04.l.hi = N3.frac (137493122877) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (137493122877 : Int) * 274877906944 = (137493122877 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082P04LogValue.hi) = q11EdgeS002G033082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G033082P04.a.lo = N3.frac (797269501545) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (797269501545 : Int) * 549755813888 = (797269501545 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G033082P04AtanValue.lo = q11EdgeS002G033082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G033082P04.a.hi = N3.frac (398634750773) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (398634750773 : Int) * 274877906944 = (398634750773 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS002G033082P04AtanValue.hi = q11EdgeS002G033082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G033082P04_exact : edge (q11EdgeS002G033082X - pinnedEdge 4) q11EdgeS002G033082Y = q11EdgeS002G033082P04 := by
  rw [q11EdgeS002G033082P04U_exact]
  exact q11EdgeS002G033082P04AtU_exact

end Li2Lean.P0.Q11Data
end
