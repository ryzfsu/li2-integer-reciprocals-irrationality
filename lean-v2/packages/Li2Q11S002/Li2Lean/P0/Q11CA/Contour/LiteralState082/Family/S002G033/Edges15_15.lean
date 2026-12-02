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
def q11EdgeS002G033082E2U : Rat := ((7439088208034401 : Rat) / 19218764272370000)
def q11EdgeS002G033082E2LogArgument : Rat := ((69871208358814144249388975991301 : Rat) / 369360900156925575545416900000000)
def q11EdgeS002G033082E2AtanArgument : Rat := ((7439088208034401 : Rat) / 3811977832031250)
theorem q11EdgeS002G033082E2U_exact : q11EdgeS002G033082X - 2 = q11EdgeS002G033082E2U := by
  have hBridge1 : q11EdgeS002G033082X = N3.frac (45876616752774401) (19218764272370000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((45876616752774401 : Int) * 1 - (2 : Int) * 19218764272370000) * (19218764272370000 : Int) = (7439088208034401 : Int) * 19218764272370000 * 1 := rfl
  have hBridge7 : (q11EdgeS002G033082X - (2 : Rat)) = N3.frac (7439088208034401) (19218764272370000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G033082E2U = N3.frac (7439088208034401) (19218764272370000) := rfl
  have hInt9 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7439088208034401 : Int) * 19218764272370000 = (7439088208034401 : Int) * 19218764272370000 := rfl
  have hBridge12 : (q11EdgeS002G033082X - (2 : Rat)) = q11EdgeS002G033082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G033082E2LogArgument_exact : q11EdgeS002G033082E2U ^ 2 + q11EdgeS002G033082Y ^ 2 = q11EdgeS002G033082E2LogArgument := by
  have hBridge1 : q11EdgeS002G033082E2U = N3.frac (7439088208034401) (19218764272370000) := rfl
  have hInt2 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (369360900156925575545416900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7439088208034401 : Int) * (7439088208034401 : Int) * (369360900156925575545416900000000 : Int) = (55340033366916475410887999428801 : Int) * 19218764272370000 * 19218764272370000 := rfl
  have hBridge6 : (q11EdgeS002G033082E2U * q11EdgeS002G033082E2U) = N3.frac (55340033366916475410887999428801) (369360900156925575545416900000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082E2U ^ 2) = (q11EdgeS002G033082E2U * q11EdgeS002G033082E2U) := pow_two q11EdgeS002G033082E2U
  have hBridge8 : (q11EdgeS002G033082E2U ^ 2) = N3.frac (55340033366916475410887999428801) (369360900156925575545416900000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((55340033366916475410887999428801 : Int) * 236390976100432368349066816 + (9299951994814508056640625 : Int) * 369360900156925575545416900000000) * (369360900156925575545416900000000 : Int) = (69871208358814144249388975991301 : Int) * 369360900156925575545416900000000 * 236390976100432368349066816 := rfl
  have hBridge21 : ((q11EdgeS002G033082E2U ^ 2) + (q11EdgeS002G033082Y ^ 2)) = N3.frac (69871208358814144249388975991301) (369360900156925575545416900000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G033082E2LogArgument = N3.frac (69871208358814144249388975991301) (369360900156925575545416900000000) := rfl
  have hInt23 : (369360900156925575545416900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (369360900156925575545416900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (69871208358814144249388975991301 : Int) * 369360900156925575545416900000000 = (69871208358814144249388975991301 : Int) * 369360900156925575545416900000000 := rfl
  have hBridge26 : ((q11EdgeS002G033082E2U ^ 2) + (q11EdgeS002G033082Y ^ 2)) = q11EdgeS002G033082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G033082E2AtanArgument_exact : q11EdgeS002G033082E2U / q11EdgeS002G033082Y = q11EdgeS002G033082E2AtanArgument := by
  have hBridge1 : q11EdgeS002G033082E2U = N3.frac (7439088208034401) (19218764272370000) := rfl
  have hBridge2 : q11EdgeS002G033082Y = N3.frac (3049582265625) (15375011417896) := rfl
  have hInt3 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15375011417896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3811977832031250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3049582265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7439088208034401 : Int) * 15375011417896 * (3811977832031250 : Int) = (7439088208034401 : Int) * 19218764272370000 * (3049582265625 : Int) := rfl
  have hBridge8 : (q11EdgeS002G033082E2U / q11EdgeS002G033082Y) = N3.frac (7439088208034401) (3811977832031250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G033082E2AtanArgument = N3.frac (7439088208034401) (3811977832031250) := rfl
  have hInt10 : (3811977832031250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3811977832031250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (7439088208034401 : Int) * 3811977832031250 = (7439088208034401 : Int) * 3811977832031250 := rfl
  have hBridge13 : (q11EdgeS002G033082E2U / q11EdgeS002G033082Y) = q11EdgeS002G033082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G033082E2LogK : Int := -2
def q11EdgeS002G033082E2LogDown : Rat := ((831969014637 : Rat) / 1099511627776)
def q11EdgeS002G033082E2LogUp : Rat := ((415984507319 : Rat) / 549755813888)
def q11EdgeS002G033082E2LogY : Rat := ((-267542613139 : Rat) / 1931480642413)
theorem q11EdgeS002G033082E2LogK_exact : logRed q11EdgeS002G033082E2LogArgument = q11EdgeS002G033082E2LogK := by
  have hBridge1 : q11EdgeS002G033082E2LogArgument = N3.frac (69871208358814144249388975991301) (369360900156925575545416900000000) := rfl
  have hInt2 : (369360900156925575545416900000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (240411358683595298657002698701 : Int) * 69871208358814144249388975991301 + (-45478100489982594638657983873 : Int) * 369360900156925575545416900000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G033082E2LogArgument.num = (69871208358814144249388975991301 : Int) ∧ q11EdgeS002G033082E2LogArgument.den = (369360900156925575545416900000000 : Nat) := N3.canonical hInt2 (240411358683595298657002698701) (-45478100489982594638657983873) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 105 ≤ 69871208358814144249388975991301 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (69871208358814144249388975991301 : Nat) < 2 ^ (105 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 69871208358814144249388975991301 = 105 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 108 ≤ 369360900156925575545416900000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (369360900156925575545416900000000 : Nat) < 2 ^ (108 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 369360900156925575545416900000000 = 108 := N3.log2 hInt8 hInt9
  have hInt11 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt12 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge13 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge13]
  have hBridge16 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge15
  have hBridge17 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge16.trans hBridge14
  have hInt18 : (369360900156925575545416900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (46170112519615696943177112500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (69871208358814144249388975991301 : Int) * 8 * (46170112519615696943177112500000 : Int) = (69871208358814144249388975991301 : Int) * 369360900156925575545416900000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS002G033082E2LogArgument / pow2z (-3 : Int)) = N3.frac (69871208358814144249388975991301) (46170112519615696943177112500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hBridge24 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge25 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := rfl
  have hBridge31 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge24 hBridge25).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
  have hBridge32 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge33 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt34 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := rfl
  have hBridge39 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge33).trans (N3.div hInt34 hInt37 hInt35 hInt36 hInt38)
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : 0 < (46170112519615696943177112500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46170112519615696943177112499999 rfl
  have hInt42 : (4 : Int) * 46170112519615696943177112500000 < (69871208358814144249388975991301 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24933174997979644975458477973902 rfl
  have hBridge43 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G033082E2LogArgument / pow2z (-3 : Int)) := by simpa only [hBridge31, hBridge23] using N3.lt hInt40 hInt41 hInt42
  have hInt44 : (105 : Int) - 108 = -3 := rfl
  have he : (Nat.log2 q11EdgeS002G033082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G033082E2LogArgument.den : Int) = -3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 69871208358814144249388975991301 : Int) - (Nat.log2 369360900156925575545416900000000 : Int)) = -3
    rw [hBridge7, hBridge10]
    exact hInt44
  exact root129_logRed_upper q11EdgeS002G033082E2LogArgument (-3) he hBridge43
theorem q11EdgeS002G033082E2LogDown_exact : rdn (q11EdgeS002G033082E2LogArgument / pow2z q11EdgeS002G033082E2LogK) = q11EdgeS002G033082E2LogDown := by
  have hInt1 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt2 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS002G033082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS002G033082E2LogK]
  have hBridge9 : pow2z q11EdgeS002G033082E2LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS002G033082E2LogArgument = N3.frac (69871208358814144249388975991301) (369360900156925575545416900000000) := rfl
  have hInt11 : (369360900156925575545416900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (92340225039231393886354225000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (69871208358814144249388975991301 : Int) * 4 * (92340225039231393886354225000000 : Int) = (69871208358814144249388975991301 : Int) * 369360900156925575545416900000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS002G033082E2LogArgument / pow2z q11EdgeS002G033082E2LogK) = N3.frac (69871208358814144249388975991301) (92340225039231393886354225000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (92340225039231393886354225000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (831969014637 : Int) * 92340225039231393886354225000000 ≤ (69871208358814144249388975991301 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27619781231992151993354400976576 rfl
  have hInt19 : (69871208358814144249388975991301 : Int) * 1099511627776 < ((831969014637 : Int)+1) * 92340225039231393886354225000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64720443807239241892999824023423 rfl
  have hBridge20 : (rdn (q11EdgeS002G033082E2LogArgument / pow2z q11EdgeS002G033082E2LogK)) = N3.frac (831969014637) 1099511627776 := root129_rdn_cert (831969014637 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS002G033082E2LogDown = N3.frac (831969014637) (1099511627776) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (831969014637 : Int) * 1099511627776 = (831969014637 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS002G033082E2LogArgument / pow2z q11EdgeS002G033082E2LogK)) = q11EdgeS002G033082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS002G033082E2LogUp_exact : rup (q11EdgeS002G033082E2LogArgument / pow2z q11EdgeS002G033082E2LogK) = q11EdgeS002G033082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge8 : ((1 : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt10 : (-(-2 : Int)).toNat = 2 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 2 = 4 := rfl
  have hBridge12 : (2 : Rat) ^ 2 = 4 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-2 : Int) = ((1 : Rat) / (4 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS002G033082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS002G033082E2LogK]
  have hBridge16 : pow2z q11EdgeS002G033082E2LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS002G033082E2LogArgument = N3.frac (69871208358814144249388975991301) (369360900156925575545416900000000) := rfl
  have hInt18 : (369360900156925575545416900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (92340225039231393886354225000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (69871208358814144249388975991301 : Int) * 4 * (92340225039231393886354225000000 : Int) = (69871208358814144249388975991301 : Int) * 369360900156925575545416900000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS002G033082E2LogArgument / pow2z q11EdgeS002G033082E2LogK) = N3.frac (69871208358814144249388975991301) (92340225039231393886354225000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (92340225039231393886354225000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((831969014638 : Int)-1) * 92340225039231393886354225000000 < (69871208358814144249388975991301 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27619781231992151993354400976575 rfl
  have hInt26 : (69871208358814144249388975991301 : Int) * 1099511627776 ≤ (831969014638 : Int) * 92340225039231393886354225000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 64720443807239241892999824023424 rfl
  have hBridge27 : (rup (q11EdgeS002G033082E2LogArgument / pow2z q11EdgeS002G033082E2LogK)) = N3.frac (831969014638) 1099511627776 := root129_rup_cert (831969014638 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS002G033082E2LogUp = N3.frac (415984507319) (549755813888) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (831969014638 : Int) * 549755813888 = (415984507319 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS002G033082E2LogArgument / pow2z q11EdgeS002G033082E2LogK)) = q11EdgeS002G033082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS002G033082E2LogY_exact : logCoordinate q11EdgeS002G033082E2LogDown = q11EdgeS002G033082E2LogY := by
  have hBridge1 : q11EdgeS002G033082E2LogDown = N3.frac (831969014637) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((831969014637 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-267542613139 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G033082E2LogDown - (1 : Rat)) = N3.frac (-267542613139) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((831969014637 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1931480642413 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G033082E2LogDown + (1 : Rat)) = N3.frac (1931480642413) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1931480642413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1931480642413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-267542613139 : Int) * 1099511627776 * (1931480642413 : Int) = (-267542613139 : Int) * 1099511627776 * (1931480642413 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G033082E2LogDown - (1 : Rat)) / (q11EdgeS002G033082E2LogDown + (1 : Rat))) = N3.frac (-267542613139) (1931480642413) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G033082E2LogDown = ((q11EdgeS002G033082E2LogDown - (1 : Rat)) / (q11EdgeS002G033082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G033082E2LogDown = N3.frac (-267542613139) (1931480642413) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G033082E2LogY = N3.frac (-267542613139) (1931480642413) := rfl
  have hInt23 : (1931480642413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1931480642413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-267542613139 : Int) * 1931480642413 = (-267542613139 : Int) * 1931480642413 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G033082E2LogDown = q11EdgeS002G033082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G033082E2LogH0 : Rat := ((360006016014859949580104413066701152001227763685496939833380718871385866480837658598618380551748707614015769040306791276651476 : Rat) / 357691646934999724280098700593810077245378023146305860455235644900863004040218896578492811196931214671289709734849351352705255)
def q11EdgeS002G033082E2LogH1 : Rat := ((32333051149239045011358816352226322229979400152174942469159092309129977996218498869255466454944444901 : Rat) / 95880011718728336981193406761905456167489972305326240549729124273914518138605879257764834828079474895)
def q11EdgeS002G033082E2LogH2 : Rat := ((5211681962848094016719445301031778915918411925635232847669448989651103430816 : Rat) / 25700842404223224901351202840021944966423992428288411289826883779203148174455)
def q11EdgeS002G033082E2LogH3 : Rat := ((199816795998445528369851651999298461295695505978985 : Rat) / 1377833165528693852041263742079941280342980225896339)
def q11EdgeS002G033082E2LogH4 : Rat := ((41681003640784688457988148 : Rat) / 369331129729597382271794331)
def q11EdgeS002G033082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G033082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G033082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G033082E2LogP1 : Rat := ((71579049845244615433321 : Rat) / 3730617472016135174462569)
def q11EdgeS002G033082E2LogP2 : Rat := ((5123560376748013204614140102480708820597089041 : Rat) / 13917506722512059111527916586666073538817982079761)
def q11EdgeS002G033082E2LogP3 : Rat := ((366739583592366318119498239650152582538222321062835832430715435335161 : Rat) / 51920893745905504851214551191963525184694934198562447050155320766066966009)
def q11EdgeS002G033082E2LogP4 : Rat := ((26250870934182243008331100951042593463110010914469673897722067627285488701024598562882299681 : Rat) / 193696993371168357537764458104859507409070651121871193029755806613968723512335109611646130965817121)
def q11EdgeS002G033082E2LogP5 : Rat := ((1879012399078913854775853258682671337086202919172025117014079349399333724383296549245243877328666127048188795070601 : Rat) / 722609387747474190464845859785474903526016208376375475667142716971440412202462417330288507468547908426847898454241113843849)
def q11EdgeS002G033082E2LogP6 : Rat := ((134497922173502242331678111999512636485246287367954059964946543379979574217132671363900517493377727501896482311931866813861256932402895921 : Rat) / 2695779207373609367356805432307175664551621998280231927254252343532880267994429779044010575127132976106514348500895686372796276079632170234361388081)
theorem q11EdgeS002G033082E2LogH6_exact : hsum (q11EdgeS002G033082E2LogY ^ 2) 6 0 = q11EdgeS002G033082E2LogH6 := by
  have hBridge1 : q11EdgeS002G033082E2LogY = N3.frac (-267542613139) (1931480642413) := rfl
  have hInt2 : (1931480642413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1931480642413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3730617472016135174462569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-267542613139 : Int) * (-267542613139 : Int) * (3730617472016135174462569 : Int) = (71579049845244615433321 : Int) * 1931480642413 * 1931480642413 := rfl
  have hBridge6 : (q11EdgeS002G033082E2LogY * q11EdgeS002G033082E2LogY) = N3.frac (71579049845244615433321) (3730617472016135174462569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082E2LogY ^ 2) = (q11EdgeS002G033082E2LogY * q11EdgeS002G033082E2LogY) := pow_two q11EdgeS002G033082E2LogY
  have hBridge8 : (q11EdgeS002G033082E2LogY ^ 2) = N3.frac (71579049845244615433321) (3730617472016135174462569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G033082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G033082E2LogH5_exact : hsum (q11EdgeS002G033082E2LogY ^ 2) 5 1 = q11EdgeS002G033082E2LogH5 := by
  have hBridge1 : q11EdgeS002G033082E2LogY = N3.frac (-267542613139) (1931480642413) := rfl
  have hInt2 : (1931480642413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1931480642413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3730617472016135174462569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-267542613139 : Int) * (-267542613139 : Int) * (3730617472016135174462569 : Int) = (71579049845244615433321 : Int) * 1931480642413 * 1931480642413 := rfl
  have hBridge6 : (q11EdgeS002G033082E2LogY * q11EdgeS002G033082E2LogY) = N3.frac (71579049845244615433321) (3730617472016135174462569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082E2LogY ^ 2) = (q11EdgeS002G033082E2LogY * q11EdgeS002G033082E2LogY) := pow_two q11EdgeS002G033082E2LogY
  have hBridge8 : (q11EdgeS002G033082E2LogY ^ 2) = N3.frac (71579049845244615433321) (3730617472016135174462569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G033082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3730617472016135174462569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (71579049845244615433321 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3730617472016135174462569 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G033082E2LogY ^ 2) * q11EdgeS002G033082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G033082E2LogY ^ 2) * q11EdgeS002G033082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G033082E2LogY ^ 2) * q11EdgeS002G033082E2LogH6)) = q11EdgeS002G033082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G033082E2LogY ^ 2) 5 0 q11EdgeS002G033082E2LogH6 q11EdgeS002G033082E2LogH5 q11EdgeS002G033082E2LogH6_exact hBridge32
theorem q11EdgeS002G033082E2LogH4_exact : hsum (q11EdgeS002G033082E2LogY ^ 2) 4 2 = q11EdgeS002G033082E2LogH4 := by
  have hBridge1 : q11EdgeS002G033082E2LogY = N3.frac (-267542613139) (1931480642413) := rfl
  have hInt2 : (1931480642413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1931480642413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3730617472016135174462569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-267542613139 : Int) * (-267542613139 : Int) * (3730617472016135174462569 : Int) = (71579049845244615433321 : Int) * 1931480642413 * 1931480642413 := rfl
  have hBridge6 : (q11EdgeS002G033082E2LogY * q11EdgeS002G033082E2LogY) = N3.frac (71579049845244615433321) (3730617472016135174462569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082E2LogY ^ 2) = (q11EdgeS002G033082E2LogY * q11EdgeS002G033082E2LogY) := pow_two q11EdgeS002G033082E2LogY
  have hBridge8 : (q11EdgeS002G033082E2LogY ^ 2) = N3.frac (71579049845244615433321) (3730617472016135174462569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082E2LogH4 = N3.frac (41681003640784688457988148) (369331129729597382271794331) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G033082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3730617472016135174462569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (41036792192177486919088259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (71579049845244615433321 : Int) * (1 : Int) * (41036792192177486919088259 : Int) = (71579049845244615433321 : Int) * 3730617472016135174462569 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G033082E2LogY ^ 2) * q11EdgeS002G033082E2LogH5) = N3.frac (71579049845244615433321) (41036792192177486919088259) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (41036792192177486919088259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (369331129729597382271794331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 41036792192177486919088259 + (71579049845244615433321 : Int) * 9) * (369331129729597382271794331 : Int) = (41681003640784688457988148 : Int) * 9 * 41036792192177486919088259 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G033082E2LogY ^ 2) * q11EdgeS002G033082E2LogH5)) = N3.frac (41681003640784688457988148) (369331129729597382271794331) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (369331129729597382271794331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (369331129729597382271794331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41681003640784688457988148 : Int) * 369331129729597382271794331 = (41681003640784688457988148 : Int) * 369331129729597382271794331 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G033082E2LogY ^ 2) * q11EdgeS002G033082E2LogH5)) = q11EdgeS002G033082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G033082E2LogY ^ 2) 4 1 q11EdgeS002G033082E2LogH5 q11EdgeS002G033082E2LogH4 q11EdgeS002G033082E2LogH5_exact hBridge32
theorem q11EdgeS002G033082E2LogH3_exact : hsum (q11EdgeS002G033082E2LogY ^ 2) 3 3 = q11EdgeS002G033082E2LogH3 := by
  have hBridge1 : q11EdgeS002G033082E2LogY = N3.frac (-267542613139) (1931480642413) := rfl
  have hInt2 : (1931480642413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1931480642413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3730617472016135174462569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-267542613139 : Int) * (-267542613139 : Int) * (3730617472016135174462569 : Int) = (71579049845244615433321 : Int) * 1931480642413 * 1931480642413 := rfl
  have hBridge6 : (q11EdgeS002G033082E2LogY * q11EdgeS002G033082E2LogY) = N3.frac (71579049845244615433321) (3730617472016135174462569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082E2LogY ^ 2) = (q11EdgeS002G033082E2LogY * q11EdgeS002G033082E2LogY) := pow_two q11EdgeS002G033082E2LogY
  have hBridge8 : (q11EdgeS002G033082E2LogY ^ 2) = N3.frac (71579049845244615433321) (3730617472016135174462569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082E2LogH3 = N3.frac (199816795998445528369851651999298461295695505978985) (1377833165528693852041263742079941280342980225896339) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G033082E2LogH4 = N3.frac (41681003640784688457988148) (369331129729597382271794331) := rfl
  have hInt19 : (3730617472016135174462569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (369331129729597382271794331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1377833165528693852041263742079941280342980225896339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (71579049845244615433321 : Int) * (41681003640784688457988148 : Int) * (1377833165528693852041263742079941280342980225896339 : Int) = (2983486637203549506813974559306849818126902279508 : Int) * 3730617472016135174462569 * 369331129729597382271794331 := rfl
  have hBridge23 : ((q11EdgeS002G033082E2LogY ^ 2) * q11EdgeS002G033082E2LogH4) = N3.frac (2983486637203549506813974559306849818126902279508) (1377833165528693852041263742079941280342980225896339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1377833165528693852041263742079941280342980225896339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1377833165528693852041263742079941280342980225896339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1377833165528693852041263742079941280342980225896339 + (2983486637203549506813974559306849818126902279508 : Int) * 7) * (1377833165528693852041263742079941280342980225896339 : Int) = (199816795998445528369851651999298461295695505978985 : Int) * 7 * 1377833165528693852041263742079941280342980225896339 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G033082E2LogY ^ 2) * q11EdgeS002G033082E2LogH4)) = N3.frac (199816795998445528369851651999298461295695505978985) (1377833165528693852041263742079941280342980225896339) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1377833165528693852041263742079941280342980225896339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1377833165528693852041263742079941280342980225896339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (199816795998445528369851651999298461295695505978985 : Int) * 1377833165528693852041263742079941280342980225896339 = (199816795998445528369851651999298461295695505978985 : Int) * 1377833165528693852041263742079941280342980225896339 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G033082E2LogY ^ 2) * q11EdgeS002G033082E2LogH4)) = q11EdgeS002G033082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G033082E2LogY ^ 2) 3 2 q11EdgeS002G033082E2LogH4 q11EdgeS002G033082E2LogH3 q11EdgeS002G033082E2LogH4_exact hBridge32
theorem q11EdgeS002G033082E2LogH2_exact : hsum (q11EdgeS002G033082E2LogY ^ 2) 2 4 = q11EdgeS002G033082E2LogH2 := by
  have hBridge1 : q11EdgeS002G033082E2LogY = N3.frac (-267542613139) (1931480642413) := rfl
  have hInt2 : (1931480642413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1931480642413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3730617472016135174462569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-267542613139 : Int) * (-267542613139 : Int) * (3730617472016135174462569 : Int) = (71579049845244615433321 : Int) * 1931480642413 * 1931480642413 := rfl
  have hBridge6 : (q11EdgeS002G033082E2LogY * q11EdgeS002G033082E2LogY) = N3.frac (71579049845244615433321) (3730617472016135174462569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082E2LogY ^ 2) = (q11EdgeS002G033082E2LogY * q11EdgeS002G033082E2LogY) := pow_two q11EdgeS002G033082E2LogY
  have hBridge8 : (q11EdgeS002G033082E2LogY ^ 2) = N3.frac (71579049845244615433321) (3730617472016135174462569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082E2LogH2 = N3.frac (5211681962848094016719445301031778915918411925635232847669448989651103430816) (25700842404223224901351202840021944966423992428288411289826883779203148174455) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G033082E2LogH3 = N3.frac (199816795998445528369851651999298461295695505978985) (1377833165528693852041263742079941280342980225896339) := rfl
  have hInt19 : (3730617472016135174462569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1377833165528693852041263742079941280342980225896339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5140168480844644980270240568004388993284798485657682257965376755840629634891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (71579049845244615433321 : Int) * (199816795998445528369851651999298461295695505978985 : Int) * (5140168480844644980270240568004388993284798485657682257965376755840629634891 : Int) = (14302696400689807289840946605477984526722687995510117940814446762094759185 : Int) * 3730617472016135174462569 * 1377833165528693852041263742079941280342980225896339 := rfl
  have hBridge23 : ((q11EdgeS002G033082E2LogY ^ 2) * q11EdgeS002G033082E2LogH3) = N3.frac (14302696400689807289840946605477984526722687995510117940814446762094759185) (5140168480844644980270240568004388993284798485657682257965376755840629634891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5140168480844644980270240568004388993284798485657682257965376755840629634891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (25700842404223224901351202840021944966423992428288411289826883779203148174455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5140168480844644980270240568004388993284798485657682257965376755840629634891 + (14302696400689807289840946605477984526722687995510117940814446762094759185 : Int) * 5) * (25700842404223224901351202840021944966423992428288411289826883779203148174455 : Int) = (5211681962848094016719445301031778915918411925635232847669448989651103430816 : Int) * 5 * 5140168480844644980270240568004388993284798485657682257965376755840629634891 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G033082E2LogY ^ 2) * q11EdgeS002G033082E2LogH3)) = N3.frac (5211681962848094016719445301031778915918411925635232847669448989651103430816) (25700842404223224901351202840021944966423992428288411289826883779203148174455) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (25700842404223224901351202840021944966423992428288411289826883779203148174455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (25700842404223224901351202840021944966423992428288411289826883779203148174455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5211681962848094016719445301031778915918411925635232847669448989651103430816 : Int) * 25700842404223224901351202840021944966423992428288411289826883779203148174455 = (5211681962848094016719445301031778915918411925635232847669448989651103430816 : Int) * 25700842404223224901351202840021944966423992428288411289826883779203148174455 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G033082E2LogY ^ 2) * q11EdgeS002G033082E2LogH3)) = q11EdgeS002G033082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G033082E2LogY ^ 2) 2 3 q11EdgeS002G033082E2LogH3 q11EdgeS002G033082E2LogH2 q11EdgeS002G033082E2LogH3_exact hBridge32
theorem q11EdgeS002G033082E2LogH1_exact : hsum (q11EdgeS002G033082E2LogY ^ 2) 1 5 = q11EdgeS002G033082E2LogH1 := by
  have hBridge1 : q11EdgeS002G033082E2LogY = N3.frac (-267542613139) (1931480642413) := rfl
  have hInt2 : (1931480642413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1931480642413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3730617472016135174462569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-267542613139 : Int) * (-267542613139 : Int) * (3730617472016135174462569 : Int) = (71579049845244615433321 : Int) * 1931480642413 * 1931480642413 := rfl
  have hBridge6 : (q11EdgeS002G033082E2LogY * q11EdgeS002G033082E2LogY) = N3.frac (71579049845244615433321) (3730617472016135174462569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082E2LogY ^ 2) = (q11EdgeS002G033082E2LogY * q11EdgeS002G033082E2LogY) := pow_two q11EdgeS002G033082E2LogY
  have hBridge8 : (q11EdgeS002G033082E2LogY ^ 2) = N3.frac (71579049845244615433321) (3730617472016135174462569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082E2LogH1 = N3.frac (32333051149239045011358816352226322229979400152174942469159092309129977996218498869255466454944444901) (95880011718728336981193406761905456167489972305326240549729124273914518138605879257764834828079474895) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G033082E2LogH2 = N3.frac (5211681962848094016719445301031778915918411925635232847669448989651103430816) (25700842404223224901351202840021944966423992428288411289826883779203148174455) := rfl
  have hInt19 : (3730617472016135174462569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (25700842404223224901351202840021944966423992428288411289826883779203148174455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (95880011718728336981193406761905456167489972305326240549729124273914518138605879257764834828079474895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (71579049845244615433321 : Int) * (5211681962848094016719445301031778915918411925635232847669448989651103430816 : Int) * (95880011718728336981193406761905456167489972305326240549729124273914518138605879257764834828079474895 : Int) = (373047242996266017627680764924503507482742717066195619249384217825138616683205783333854845584619936 : Int) * 3730617472016135174462569 * 25700842404223224901351202840021944966423992428288411289826883779203148174455 := rfl
  have hBridge23 : ((q11EdgeS002G033082E2LogY ^ 2) * q11EdgeS002G033082E2LogH2) = N3.frac (373047242996266017627680764924503507482742717066195619249384217825138616683205783333854845584619936) (95880011718728336981193406761905456167489972305326240549729124273914518138605879257764834828079474895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (95880011718728336981193406761905456167489972305326240549729124273914518138605879257764834828079474895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (95880011718728336981193406761905456167489972305326240549729124273914518138605879257764834828079474895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 95880011718728336981193406761905456167489972305326240549729124273914518138605879257764834828079474895 + (373047242996266017627680764924503507482742717066195619249384217825138616683205783333854845584619936 : Int) * 3) * (95880011718728336981193406761905456167489972305326240549729124273914518138605879257764834828079474895 : Int) = (32333051149239045011358816352226322229979400152174942469159092309129977996218498869255466454944444901 : Int) * 3 * 95880011718728336981193406761905456167489972305326240549729124273914518138605879257764834828079474895 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G033082E2LogY ^ 2) * q11EdgeS002G033082E2LogH2)) = N3.frac (32333051149239045011358816352226322229979400152174942469159092309129977996218498869255466454944444901) (95880011718728336981193406761905456167489972305326240549729124273914518138605879257764834828079474895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (95880011718728336981193406761905456167489972305326240549729124273914518138605879257764834828079474895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (95880011718728336981193406761905456167489972305326240549729124273914518138605879257764834828079474895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (32333051149239045011358816352226322229979400152174942469159092309129977996218498869255466454944444901 : Int) * 95880011718728336981193406761905456167489972305326240549729124273914518138605879257764834828079474895 = (32333051149239045011358816352226322229979400152174942469159092309129977996218498869255466454944444901 : Int) * 95880011718728336981193406761905456167489972305326240549729124273914518138605879257764834828079474895 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G033082E2LogY ^ 2) * q11EdgeS002G033082E2LogH2)) = q11EdgeS002G033082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G033082E2LogY ^ 2) 1 4 q11EdgeS002G033082E2LogH2 q11EdgeS002G033082E2LogH1 q11EdgeS002G033082E2LogH2_exact hBridge32
theorem q11EdgeS002G033082E2LogH0_exact : hsum (q11EdgeS002G033082E2LogY ^ 2) 0 6 = q11EdgeS002G033082E2LogH0 := by
  have hBridge1 : q11EdgeS002G033082E2LogY = N3.frac (-267542613139) (1931480642413) := rfl
  have hInt2 : (1931480642413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1931480642413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3730617472016135174462569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-267542613139 : Int) * (-267542613139 : Int) * (3730617472016135174462569 : Int) = (71579049845244615433321 : Int) * 1931480642413 * 1931480642413 := rfl
  have hBridge6 : (q11EdgeS002G033082E2LogY * q11EdgeS002G033082E2LogY) = N3.frac (71579049845244615433321) (3730617472016135174462569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082E2LogY ^ 2) = (q11EdgeS002G033082E2LogY * q11EdgeS002G033082E2LogY) := pow_two q11EdgeS002G033082E2LogY
  have hBridge8 : (q11EdgeS002G033082E2LogY ^ 2) = N3.frac (71579049845244615433321) (3730617472016135174462569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082E2LogH0 = N3.frac (360006016014859949580104413066701152001227763685496939833380718871385866480837658598618380551748707614015769040306791276651476) (357691646934999724280098700593810077245378023146305860455235644900863004040218896578492811196931214671289709734849351352705255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G033082E2LogH1 = N3.frac (32333051149239045011358816352226322229979400152174942469159092309129977996218498869255466454944444901) (95880011718728336981193406761905456167489972305326240549729124273914518138605879257764834828079474895) := rfl
  have hInt19 : (3730617472016135174462569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (95880011718728336981193406761905456167489972305326240549729124273914518138605879257764834828079474895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (357691646934999724280098700593810077245378023146305860455235644900863004040218896578492811196931214671289709734849351352705255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (71579049845244615433321 : Int) * (32333051149239045011358816352226322229979400152174942469159092309129977996218498869255466454944444901 : Int) * (357691646934999724280098700593810077245378023146305860455235644900863004040218896578492811196931214671289709734849351352705255 : Int) = (2314369079860225300005712472891074755849740539191079378145073970522862440618762020125569354817492942726059305457439923946221 : Int) * 3730617472016135174462569 * 95880011718728336981193406761905456167489972305326240549729124273914518138605879257764834828079474895 := rfl
  have hBridge23 : ((q11EdgeS002G033082E2LogY ^ 2) * q11EdgeS002G033082E2LogH1) = N3.frac (2314369079860225300005712472891074755849740539191079378145073970522862440618762020125569354817492942726059305457439923946221) (357691646934999724280098700593810077245378023146305860455235644900863004040218896578492811196931214671289709734849351352705255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (357691646934999724280098700593810077245378023146305860455235644900863004040218896578492811196931214671289709734849351352705255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (357691646934999724280098700593810077245378023146305860455235644900863004040218896578492811196931214671289709734849351352705255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 357691646934999724280098700593810077245378023146305860455235644900863004040218896578492811196931214671289709734849351352705255 + (2314369079860225300005712472891074755849740539191079378145073970522862440618762020125569354817492942726059305457439923946221 : Int) * 1) * (357691646934999724280098700593810077245378023146305860455235644900863004040218896578492811196931214671289709734849351352705255 : Int) = (360006016014859949580104413066701152001227763685496939833380718871385866480837658598618380551748707614015769040306791276651476 : Int) * 1 * 357691646934999724280098700593810077245378023146305860455235644900863004040218896578492811196931214671289709734849351352705255 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G033082E2LogY ^ 2) * q11EdgeS002G033082E2LogH1)) = N3.frac (360006016014859949580104413066701152001227763685496939833380718871385866480837658598618380551748707614015769040306791276651476) (357691646934999724280098700593810077245378023146305860455235644900863004040218896578492811196931214671289709734849351352705255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (357691646934999724280098700593810077245378023146305860455235644900863004040218896578492811196931214671289709734849351352705255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (357691646934999724280098700593810077245378023146305860455235644900863004040218896578492811196931214671289709734849351352705255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (360006016014859949580104413066701152001227763685496939833380718871385866480837658598618380551748707614015769040306791276651476 : Int) * 357691646934999724280098700593810077245378023146305860455235644900863004040218896578492811196931214671289709734849351352705255 = (360006016014859949580104413066701152001227763685496939833380718871385866480837658598618380551748707614015769040306791276651476 : Int) * 357691646934999724280098700593810077245378023146305860455235644900863004040218896578492811196931214671289709734849351352705255 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G033082E2LogY ^ 2) * q11EdgeS002G033082E2LogH1)) = q11EdgeS002G033082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G033082E2LogY ^ 2) 0 5 q11EdgeS002G033082E2LogH1 q11EdgeS002G033082E2LogH0 q11EdgeS002G033082E2LogH1_exact hBridge32
theorem q11EdgeS002G033082E2LogP0_exact : (q11EdgeS002G033082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G033082E2LogP0 := by
  have hBridge1 : q11EdgeS002G033082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G033082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G033082E2LogP1_exact : (q11EdgeS002G033082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G033082E2LogP1 := by
  have hBridge1 : q11EdgeS002G033082E2LogP1 = N3.frac (71579049845244615433321) (3730617472016135174462569) := rfl
  have hBridge2 : q11EdgeS002G033082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G033082E2LogY = N3.frac (-267542613139) (1931480642413) := rfl
  have hInt4 : (1931480642413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1931480642413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3730617472016135174462569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-267542613139 : Int) * (-267542613139 : Int) * (3730617472016135174462569 : Int) = (71579049845244615433321 : Int) * 1931480642413 * 1931480642413 := rfl
  have hBridge8 : (q11EdgeS002G033082E2LogY * q11EdgeS002G033082E2LogY) = N3.frac (71579049845244615433321) (3730617472016135174462569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082E2LogY ^ 2) = (q11EdgeS002G033082E2LogY * q11EdgeS002G033082E2LogY) := pow_two q11EdgeS002G033082E2LogY
  have hBridge10 : (q11EdgeS002G033082E2LogY ^ 2) = N3.frac (71579049845244615433321) (3730617472016135174462569) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3730617472016135174462569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3730617472016135174462569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (71579049845244615433321 : Int) * (3730617472016135174462569 : Int) = (71579049845244615433321 : Int) * 1 * 3730617472016135174462569 := rfl
  have hBridge15 : (q11EdgeS002G033082E2LogP0 * (q11EdgeS002G033082E2LogY ^ 2)) = N3.frac (71579049845244615433321) (3730617472016135174462569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3730617472016135174462569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3730617472016135174462569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (71579049845244615433321 : Int) * 3730617472016135174462569 = (71579049845244615433321 : Int) * 3730617472016135174462569 := rfl
  have hBridge19 : (q11EdgeS002G033082E2LogP0 * (q11EdgeS002G033082E2LogY ^ 2)) = q11EdgeS002G033082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082E2LogY ^ 2) 0 q11EdgeS002G033082E2LogP0 q11EdgeS002G033082E2LogP1 q11EdgeS002G033082E2LogP0_exact hBridge19
theorem q11EdgeS002G033082E2LogP2_exact : (q11EdgeS002G033082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G033082E2LogP2 := by
  have hBridge1 : q11EdgeS002G033082E2LogP2 = N3.frac (5123560376748013204614140102480708820597089041) (13917506722512059111527916586666073538817982079761) := rfl
  have hBridge2 : q11EdgeS002G033082E2LogP1 = N3.frac (71579049845244615433321) (3730617472016135174462569) := rfl
  have hBridge3 : q11EdgeS002G033082E2LogY = N3.frac (-267542613139) (1931480642413) := rfl
  have hInt4 : (1931480642413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1931480642413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3730617472016135174462569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-267542613139 : Int) * (-267542613139 : Int) * (3730617472016135174462569 : Int) = (71579049845244615433321 : Int) * 1931480642413 * 1931480642413 := rfl
  have hBridge8 : (q11EdgeS002G033082E2LogY * q11EdgeS002G033082E2LogY) = N3.frac (71579049845244615433321) (3730617472016135174462569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082E2LogY ^ 2) = (q11EdgeS002G033082E2LogY * q11EdgeS002G033082E2LogY) := pow_two q11EdgeS002G033082E2LogY
  have hBridge10 : (q11EdgeS002G033082E2LogY ^ 2) = N3.frac (71579049845244615433321) (3730617472016135174462569) := hBridge9.trans hBridge8
  have hInt11 : (3730617472016135174462569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3730617472016135174462569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13917506722512059111527916586666073538817982079761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (71579049845244615433321 : Int) * (71579049845244615433321 : Int) * (13917506722512059111527916586666073538817982079761 : Int) = (5123560376748013204614140102480708820597089041 : Int) * 3730617472016135174462569 * 3730617472016135174462569 := rfl
  have hBridge15 : (q11EdgeS002G033082E2LogP1 * (q11EdgeS002G033082E2LogY ^ 2)) = N3.frac (5123560376748013204614140102480708820597089041) (13917506722512059111527916586666073538817982079761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13917506722512059111527916586666073538817982079761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13917506722512059111527916586666073538817982079761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5123560376748013204614140102480708820597089041 : Int) * 13917506722512059111527916586666073538817982079761 = (5123560376748013204614140102480708820597089041 : Int) * 13917506722512059111527916586666073538817982079761 := rfl
  have hBridge19 : (q11EdgeS002G033082E2LogP1 * (q11EdgeS002G033082E2LogY ^ 2)) = q11EdgeS002G033082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082E2LogY ^ 2) 1 q11EdgeS002G033082E2LogP1 q11EdgeS002G033082E2LogP2 q11EdgeS002G033082E2LogP1_exact hBridge19
theorem q11EdgeS002G033082E2LogP3_exact : (q11EdgeS002G033082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G033082E2LogP3 := by
  have hBridge1 : q11EdgeS002G033082E2LogP3 = N3.frac (366739583592366318119498239650152582538222321062835832430715435335161) (51920893745905504851214551191963525184694934198562447050155320766066966009) := rfl
  have hBridge2 : q11EdgeS002G033082E2LogP2 = N3.frac (5123560376748013204614140102480708820597089041) (13917506722512059111527916586666073538817982079761) := rfl
  have hBridge3 : q11EdgeS002G033082E2LogY = N3.frac (-267542613139) (1931480642413) := rfl
  have hInt4 : (1931480642413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1931480642413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3730617472016135174462569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-267542613139 : Int) * (-267542613139 : Int) * (3730617472016135174462569 : Int) = (71579049845244615433321 : Int) * 1931480642413 * 1931480642413 := rfl
  have hBridge8 : (q11EdgeS002G033082E2LogY * q11EdgeS002G033082E2LogY) = N3.frac (71579049845244615433321) (3730617472016135174462569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082E2LogY ^ 2) = (q11EdgeS002G033082E2LogY * q11EdgeS002G033082E2LogY) := pow_two q11EdgeS002G033082E2LogY
  have hBridge10 : (q11EdgeS002G033082E2LogY ^ 2) = N3.frac (71579049845244615433321) (3730617472016135174462569) := hBridge9.trans hBridge8
  have hInt11 : (13917506722512059111527916586666073538817982079761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3730617472016135174462569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (51920893745905504851214551191963525184694934198562447050155320766066966009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5123560376748013204614140102480708820597089041 : Int) * (71579049845244615433321 : Int) * (51920893745905504851214551191963525184694934198562447050155320766066966009 : Int) = (366739583592366318119498239650152582538222321062835832430715435335161 : Int) * 13917506722512059111527916586666073538817982079761 * 3730617472016135174462569 := rfl
  have hBridge15 : (q11EdgeS002G033082E2LogP2 * (q11EdgeS002G033082E2LogY ^ 2)) = N3.frac (366739583592366318119498239650152582538222321062835832430715435335161) (51920893745905504851214551191963525184694934198562447050155320766066966009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (51920893745905504851214551191963525184694934198562447050155320766066966009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (51920893745905504851214551191963525184694934198562447050155320766066966009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (366739583592366318119498239650152582538222321062835832430715435335161 : Int) * 51920893745905504851214551191963525184694934198562447050155320766066966009 = (366739583592366318119498239650152582538222321062835832430715435335161 : Int) * 51920893745905504851214551191963525184694934198562447050155320766066966009 := rfl
  have hBridge19 : (q11EdgeS002G033082E2LogP2 * (q11EdgeS002G033082E2LogY ^ 2)) = q11EdgeS002G033082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082E2LogY ^ 2) 2 q11EdgeS002G033082E2LogP2 q11EdgeS002G033082E2LogP3 q11EdgeS002G033082E2LogP2_exact hBridge19
theorem q11EdgeS002G033082E2LogP4_exact : (q11EdgeS002G033082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G033082E2LogP4 := by
  have hBridge1 : q11EdgeS002G033082E2LogP4 = N3.frac (26250870934182243008331100951042593463110010914469673897722067627285488701024598562882299681) (193696993371168357537764458104859507409070651121871193029755806613968723512335109611646130965817121) := rfl
  have hBridge2 : q11EdgeS002G033082E2LogP3 = N3.frac (366739583592366318119498239650152582538222321062835832430715435335161) (51920893745905504851214551191963525184694934198562447050155320766066966009) := rfl
  have hBridge3 : q11EdgeS002G033082E2LogY = N3.frac (-267542613139) (1931480642413) := rfl
  have hInt4 : (1931480642413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1931480642413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3730617472016135174462569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-267542613139 : Int) * (-267542613139 : Int) * (3730617472016135174462569 : Int) = (71579049845244615433321 : Int) * 1931480642413 * 1931480642413 := rfl
  have hBridge8 : (q11EdgeS002G033082E2LogY * q11EdgeS002G033082E2LogY) = N3.frac (71579049845244615433321) (3730617472016135174462569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082E2LogY ^ 2) = (q11EdgeS002G033082E2LogY * q11EdgeS002G033082E2LogY) := pow_two q11EdgeS002G033082E2LogY
  have hBridge10 : (q11EdgeS002G033082E2LogY ^ 2) = N3.frac (71579049845244615433321) (3730617472016135174462569) := hBridge9.trans hBridge8
  have hInt11 : (51920893745905504851214551191963525184694934198562447050155320766066966009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3730617472016135174462569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (193696993371168357537764458104859507409070651121871193029755806613968723512335109611646130965817121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (366739583592366318119498239650152582538222321062835832430715435335161 : Int) * (71579049845244615433321 : Int) * (193696993371168357537764458104859507409070651121871193029755806613968723512335109611646130965817121 : Int) = (26250870934182243008331100951042593463110010914469673897722067627285488701024598562882299681 : Int) * 51920893745905504851214551191963525184694934198562447050155320766066966009 * 3730617472016135174462569 := rfl
  have hBridge15 : (q11EdgeS002G033082E2LogP3 * (q11EdgeS002G033082E2LogY ^ 2)) = N3.frac (26250870934182243008331100951042593463110010914469673897722067627285488701024598562882299681) (193696993371168357537764458104859507409070651121871193029755806613968723512335109611646130965817121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (193696993371168357537764458104859507409070651121871193029755806613968723512335109611646130965817121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (193696993371168357537764458104859507409070651121871193029755806613968723512335109611646130965817121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (26250870934182243008331100951042593463110010914469673897722067627285488701024598562882299681 : Int) * 193696993371168357537764458104859507409070651121871193029755806613968723512335109611646130965817121 = (26250870934182243008331100951042593463110010914469673897722067627285488701024598562882299681 : Int) * 193696993371168357537764458104859507409070651121871193029755806613968723512335109611646130965817121 := rfl
  have hBridge19 : (q11EdgeS002G033082E2LogP3 * (q11EdgeS002G033082E2LogY ^ 2)) = q11EdgeS002G033082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082E2LogY ^ 2) 3 q11EdgeS002G033082E2LogP3 q11EdgeS002G033082E2LogP4 q11EdgeS002G033082E2LogP3_exact hBridge19
theorem q11EdgeS002G033082E2LogP5_exact : (q11EdgeS002G033082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G033082E2LogP5 := by
  have hBridge1 : q11EdgeS002G033082E2LogP5 = N3.frac (1879012399078913854775853258682671337086202919172025117014079349399333724383296549245243877328666127048188795070601) (722609387747474190464845859785474903526016208376375475667142716971440412202462417330288507468547908426847898454241113843849) := rfl
  have hBridge2 : q11EdgeS002G033082E2LogP4 = N3.frac (26250870934182243008331100951042593463110010914469673897722067627285488701024598562882299681) (193696993371168357537764458104859507409070651121871193029755806613968723512335109611646130965817121) := rfl
  have hBridge3 : q11EdgeS002G033082E2LogY = N3.frac (-267542613139) (1931480642413) := rfl
  have hInt4 : (1931480642413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1931480642413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3730617472016135174462569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-267542613139 : Int) * (-267542613139 : Int) * (3730617472016135174462569 : Int) = (71579049845244615433321 : Int) * 1931480642413 * 1931480642413 := rfl
  have hBridge8 : (q11EdgeS002G033082E2LogY * q11EdgeS002G033082E2LogY) = N3.frac (71579049845244615433321) (3730617472016135174462569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082E2LogY ^ 2) = (q11EdgeS002G033082E2LogY * q11EdgeS002G033082E2LogY) := pow_two q11EdgeS002G033082E2LogY
  have hBridge10 : (q11EdgeS002G033082E2LogY ^ 2) = N3.frac (71579049845244615433321) (3730617472016135174462569) := hBridge9.trans hBridge8
  have hInt11 : (193696993371168357537764458104859507409070651121871193029755806613968723512335109611646130965817121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3730617472016135174462569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (722609387747474190464845859785474903526016208376375475667142716971440412202462417330288507468547908426847898454241113843849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26250870934182243008331100951042593463110010914469673897722067627285488701024598562882299681 : Int) * (71579049845244615433321 : Int) * (722609387747474190464845859785474903526016208376375475667142716971440412202462417330288507468547908426847898454241113843849 : Int) = (1879012399078913854775853258682671337086202919172025117014079349399333724383296549245243877328666127048188795070601 : Int) * 193696993371168357537764458104859507409070651121871193029755806613968723512335109611646130965817121 * 3730617472016135174462569 := rfl
  have hBridge15 : (q11EdgeS002G033082E2LogP4 * (q11EdgeS002G033082E2LogY ^ 2)) = N3.frac (1879012399078913854775853258682671337086202919172025117014079349399333724383296549245243877328666127048188795070601) (722609387747474190464845859785474903526016208376375475667142716971440412202462417330288507468547908426847898454241113843849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (722609387747474190464845859785474903526016208376375475667142716971440412202462417330288507468547908426847898454241113843849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (722609387747474190464845859785474903526016208376375475667142716971440412202462417330288507468547908426847898454241113843849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1879012399078913854775853258682671337086202919172025117014079349399333724383296549245243877328666127048188795070601 : Int) * 722609387747474190464845859785474903526016208376375475667142716971440412202462417330288507468547908426847898454241113843849 = (1879012399078913854775853258682671337086202919172025117014079349399333724383296549245243877328666127048188795070601 : Int) * 722609387747474190464845859785474903526016208376375475667142716971440412202462417330288507468547908426847898454241113843849 := rfl
  have hBridge19 : (q11EdgeS002G033082E2LogP4 * (q11EdgeS002G033082E2LogY ^ 2)) = q11EdgeS002G033082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082E2LogY ^ 2) 4 q11EdgeS002G033082E2LogP4 q11EdgeS002G033082E2LogP5 q11EdgeS002G033082E2LogP4_exact hBridge19
theorem q11EdgeS002G033082E2LogP6_exact : (q11EdgeS002G033082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G033082E2LogP6 := by
  have hBridge1 : q11EdgeS002G033082E2LogP6 = N3.frac (134497922173502242331678111999512636485246287367954059964946543379979574217132671363900517493377727501896482311931866813861256932402895921) (2695779207373609367356805432307175664551621998280231927254252343532880267994429779044010575127132976106514348500895686372796276079632170234361388081) := rfl
  have hBridge2 : q11EdgeS002G033082E2LogP5 = N3.frac (1879012399078913854775853258682671337086202919172025117014079349399333724383296549245243877328666127048188795070601) (722609387747474190464845859785474903526016208376375475667142716971440412202462417330288507468547908426847898454241113843849) := rfl
  have hBridge3 : q11EdgeS002G033082E2LogY = N3.frac (-267542613139) (1931480642413) := rfl
  have hInt4 : (1931480642413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1931480642413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3730617472016135174462569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-267542613139 : Int) * (-267542613139 : Int) * (3730617472016135174462569 : Int) = (71579049845244615433321 : Int) * 1931480642413 * 1931480642413 := rfl
  have hBridge8 : (q11EdgeS002G033082E2LogY * q11EdgeS002G033082E2LogY) = N3.frac (71579049845244615433321) (3730617472016135174462569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082E2LogY ^ 2) = (q11EdgeS002G033082E2LogY * q11EdgeS002G033082E2LogY) := pow_two q11EdgeS002G033082E2LogY
  have hBridge10 : (q11EdgeS002G033082E2LogY ^ 2) = N3.frac (71579049845244615433321) (3730617472016135174462569) := hBridge9.trans hBridge8
  have hInt11 : (722609387747474190464845859785474903526016208376375475667142716971440412202462417330288507468547908426847898454241113843849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3730617472016135174462569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2695779207373609367356805432307175664551621998280231927254252343532880267994429779044010575127132976106514348500895686372796276079632170234361388081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1879012399078913854775853258682671337086202919172025117014079349399333724383296549245243877328666127048188795070601 : Int) * (71579049845244615433321 : Int) * (2695779207373609367356805432307175664551621998280231927254252343532880267994429779044010575127132976106514348500895686372796276079632170234361388081 : Int) = (134497922173502242331678111999512636485246287367954059964946543379979574217132671363900517493377727501896482311931866813861256932402895921 : Int) * 722609387747474190464845859785474903526016208376375475667142716971440412202462417330288507468547908426847898454241113843849 * 3730617472016135174462569 := rfl
  have hBridge15 : (q11EdgeS002G033082E2LogP5 * (q11EdgeS002G033082E2LogY ^ 2)) = N3.frac (134497922173502242331678111999512636485246287367954059964946543379979574217132671363900517493377727501896482311931866813861256932402895921) (2695779207373609367356805432307175664551621998280231927254252343532880267994429779044010575127132976106514348500895686372796276079632170234361388081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2695779207373609367356805432307175664551621998280231927254252343532880267994429779044010575127132976106514348500895686372796276079632170234361388081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2695779207373609367356805432307175664551621998280231927254252343532880267994429779044010575127132976106514348500895686372796276079632170234361388081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (134497922173502242331678111999512636485246287367954059964946543379979574217132671363900517493377727501896482311931866813861256932402895921 : Int) * 2695779207373609367356805432307175664551621998280231927254252343532880267994429779044010575127132976106514348500895686372796276079632170234361388081 = (134497922173502242331678111999512636485246287367954059964946543379979574217132671363900517493377727501896482311931866813861256932402895921 : Int) * 2695779207373609367356805432307175664551621998280231927254252343532880267994429779044010575127132976106514348500895686372796276079632170234361388081 := rfl
  have hBridge19 : (q11EdgeS002G033082E2LogP5 * (q11EdgeS002G033082E2LogY ^ 2)) = q11EdgeS002G033082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082E2LogY ^ 2) 5 q11EdgeS002G033082E2LogP5 q11EdgeS002G033082E2LogP6 q11EdgeS002G033082E2LogP5_exact hBridge19
def q11EdgeS002G033082E2LogPositive : QI := ⟨((-915409702351 : Rat) / 549755813888), ((-1830819404669 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G033082E2LogPositive_exact : logPos q11EdgeS002G033082E2LogArgument q11EdgeS002G033082E2LogK = q11EdgeS002G033082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G033082E2LogArgument q11EdgeS002G033082E2LogK q11EdgeS002G033082E2LogDown q11EdgeS002G033082E2LogUp q11EdgeS002G033082E2LogY q11EdgeS002G033082E2LogH0 q11EdgeS002G033082E2LogP6 q11EdgeS002G033082E2LogPositive
    q11EdgeS002G033082E2LogDown_exact q11EdgeS002G033082E2LogUp_exact q11EdgeS002G033082E2LogY_exact q11EdgeS002G033082E2LogH0_exact q11EdgeS002G033082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G033082E2LogDown = N3.frac (831969014637) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G033082E2LogUp = N3.frac (415984507319) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G033082E2LogY = N3.frac (-267542613139) (1931480642413) := rfl
  have hBridge7 : q11EdgeS002G033082E2LogH0 = N3.frac (360006016014859949580104413066701152001227763685496939833380718871385866480837658598618380551748707614015769040306791276651476) (357691646934999724280098700593810077245378023146305860455235644900863004040218896578492811196931214671289709734849351352705255) := rfl
  have hBridge8 : q11EdgeS002G033082E2LogP6 = N3.frac (134497922173502242331678111999512636485246287367954059964946543379979574217132671363900517493377727501896482311931866813861256932402895921) (2695779207373609367356805432307175664551621998280231927254252343532880267994429779044010575127132976106514348500895686372796276079632170234361388081) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (831969014637 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 831969014636 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G033082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1931480642413 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1931480642412 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-267542613139 : Int) * 1 < (0 : Int) * 1931480642413 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 267542613138 rfl
  have hBridge16 : q11EdgeS002G033082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G033082E2LogY) = N3.frac (267542613139) (1931480642413) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-267542613139) (1931480642413))
  have hInt18 : (1931480642413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (357691646934999724280098700593810077245378023146305860455235644900863004040218896578492811196931214671289709734849351352705255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (690874492007777249906502912173978832569215897581658826839865276042415222741707008852569302649951021967475059185903125044499496472840980315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-267542613139 : Int) * (360006016014859949580104413066701152001227763685496939833380718871385866480837658598618380551748707614015769040306791276651476 : Int) * (690874492007777249906502912173978832569215897581658826839865276042415222741707008852569302649951021967475059185903125044499496472840980315 : Int) = (-96316950270376313965774920476331082912790115232735020638810536787508905572675057051112714267851185851119844630596373156403585766801343164 : Int) * 1931480642413 * 357691646934999724280098700593810077245378023146305860455235644900863004040218896578492811196931214671289709734849351352705255 := rfl
  have hBridge22 : (q11EdgeS002G033082E2LogY * q11EdgeS002G033082E2LogH0) = N3.frac (-96316950270376313965774920476331082912790115232735020638810536787508905572675057051112714267851185851119844630596373156403585766801343164) (690874492007777249906502912173978832569215897581658826839865276042415222741707008852569302649951021967475059185903125044499496472840980315) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (690874492007777249906502912173978832569215897581658826839865276042415222741707008852569302649951021967475059185903125044499496472840980315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (690874492007777249906502912173978832569215897581658826839865276042415222741707008852569302649951021967475059185903125044499496472840980315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-96316950270376313965774920476331082912790115232735020638810536787508905572675057051112714267851185851119844630596373156403585766801343164 : Int) * (690874492007777249906502912173978832569215897581658826839865276042415222741707008852569302649951021967475059185903125044499496472840980315 : Int) = (-192633900540752627931549840952662165825580230465470041277621073575017811145350114102225428535702371702239689261192746312807171533602686328 : Int) * 1 * 690874492007777249906502912173978832569215897581658826839865276042415222741707008852569302649951021967475059185903125044499496472840980315 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G033082E2LogY * q11EdgeS002G033082E2LogH0)) = N3.frac (-192633900540752627931549840952662165825580230465470041277621073575017811145350114102225428535702371702239689261192746312807171533602686328) (690874492007777249906502912173978832569215897581658826839865276042415222741707008852569302649951021967475059185903125044499496472840980315) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1931480642413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2695779207373609367356805432307175664551621998280231927254252343532880267994429779044010575127132976106514348500895686372796276079632170234361388081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5206845355261586967364837068180111837317807048839445144051676399672898346014092832733543190646520399837086913356712163821229121129462049309005710617492281279453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (267542613139 : Int) * (134497922173502242331678111999512636485246287367954059964946543379979574217132671363900517493377727501896482311931866813861256932402895921 : Int) * (5206845355261586967364837068180111837317807048839445144051676399672898346014092832733543190646520399837086913356712163821229121129462049309005710617492281279453 : Int) = (35983925560064640456893186443359523059714184142420555611126100956325156702496265080549659641812659343438851456006143766706954786286149857075384106019 : Int) * 1931480642413 * 2695779207373609367356805432307175664551621998280231927254252343532880267994429779044010575127132976106514348500895686372796276079632170234361388081 := rfl
  have hBridge32 : ((-q11EdgeS002G033082E2LogY) * q11EdgeS002G033082E2LogP6) = N3.frac (35983925560064640456893186443359523059714184142420555611126100956325156702496265080549659641812659343438851456006143766706954786286149857075384106019) (5206845355261586967364837068180111837317807048839445144051676399672898346014092832733543190646520399837086913356712163821229121129462049309005710617492281279453) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1931480642413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1931480642413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3730617472016135174462569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-267542613139 : Int) * (-267542613139 : Int) * (3730617472016135174462569 : Int) = (71579049845244615433321 : Int) * 1931480642413 * 1931480642413 := rfl
  have hBridge37 : (q11EdgeS002G033082E2LogY * q11EdgeS002G033082E2LogY) = N3.frac (71579049845244615433321) (3730617472016135174462569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G033082E2LogY ^ 2) = (q11EdgeS002G033082E2LogY * q11EdgeS002G033082E2LogY) := pow_two q11EdgeS002G033082E2LogY
  have hBridge39 : (q11EdgeS002G033082E2LogY ^ 2) = N3.frac (71579049845244615433321) (3730617472016135174462569) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3730617472016135174462569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3730617472016135174462569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3730617472016135174462569 - (71579049845244615433321 : Int) * 1) * (3730617472016135174462569 : Int) = (3659038422170890559029248 : Int) * 1 * 3730617472016135174462569 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G033082E2LogY ^ 2)) = N3.frac (3659038422170890559029248) (3730617472016135174462569) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (5206845355261586967364837068180111837317807048839445144051676399672898346014092832733543190646520399837086913356712163821229121129462049309005710617492281279453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3730617472016135174462569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5106942042735864259360902721264098073509637351094326815609924723194445534473907377730047667890303371935691988522206940365729086552624929085847490195911109246976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3659038422170890559029248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (35983925560064640456893186443359523059714184142420555611126100956325156702496265080549659641812659343438851456006143766706954786286149857075384106019 : Int) * 3730617472016135174462569 * (5106942042735864259360902721264098073509637351094326815609924723194445534473907377730047667890303371935691988522206940365729086552624929085847490195911109246976 : Int) = (35983925560064640456893186443359523059714184142420555611126100956325156702496265080549659641812659343438851456006143766706954786286149857075384106019 : Int) * 5206845355261586967364837068180111837317807048839445144051676399672898346014092832733543190646520399837086913356712163821229121129462049309005710617492281279453 * (3659038422170890559029248 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G033082E2LogY) * q11EdgeS002G033082E2LogP6) / ((1 : Rat) - (q11EdgeS002G033082E2LogY ^ 2))) = N3.frac (35983925560064640456893186443359523059714184142420555611126100956325156702496265080549659641812659343438851456006143766706954786286149857075384106019) (5106942042735864259360902721264098073509637351094326815609924723194445534473907377730047667890303371935691988522206940365729086552624929085847490195911109246976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (5106942042735864259360902721264098073509637351094326815609924723194445534473907377730047667890303371935691988522206940365729086552624929085847490195911109246976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2553471021367932129680451360632049036754818675547163407804962361597222767236953688865023833945151685967845994261103470182864543276312464542923745097955554623488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (35983925560064640456893186443359523059714184142420555611126100956325156702496265080549659641812659343438851456006143766706954786286149857075384106019 : Int) * (2553471021367932129680451360632049036754818675547163407804962361597222767236953688865023833945151685967845994261103470182864543276312464542923745097955554623488 : Int) = (35983925560064640456893186443359523059714184142420555611126100956325156702496265080549659641812659343438851456006143766706954786286149857075384106019 : Int) * 1 * 5106942042735864259360902721264098073509637351094326815609924723194445534473907377730047667890303371935691988522206940365729086552624929085847490195911109246976 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G033082E2LogY) * q11EdgeS002G033082E2LogP6) / ((1 : Rat) - (q11EdgeS002G033082E2LogY ^ 2)))) = N3.frac (35983925560064640456893186443359523059714184142420555611126100956325156702496265080549659641812659343438851456006143766706954786286149857075384106019) (2553471021367932129680451360632049036754818675547163407804962361597222767236953688865023833945151685967845994261103470182864543276312464542923745097955554623488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge61 : (q11EdgeS002G033082E2LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS002G033082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge62 : (q11EdgeS002G033082E2LogK : Rat) = N3.frac (-2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (-2 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hBridge66 : (q11EdgeS002G033082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((415984507319 : Int) * 1099511627776 - (831969014637 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G033082E2LogUp - q11EdgeS002G033082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (831969014637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (831969014637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (831969014637 : Int) = (1 : Int) * 1099511627776 * (831969014637 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G033082E2LogUp - q11EdgeS002G033082E2LogDown) / q11EdgeS002G033082E2LogDown) = N3.frac (1) (831969014637) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (690874492007777249906502912173978832569215897581658826839865276042415222741707008852569302649951021967475059185903125044499496472840980315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2553471021367932129680451360632049036754818675547163407804962361597222767236953688865023833945151685967845994261103470182864543276312464542923745097955554623488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (421322718525708801397274474504288091064545081465281962287818789663541756594097358662728932600950028184694589053082072580172649640591556649582417941162666512875520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-192633900540752627931549840952662165825580230465470041277621073575017811145350114102225428535702371702239689261192746312807171533602686328 : Int) * 2553471021367932129680451360632049036754818675547163407804962361597222767236953688865023833945151685967845994261103470182864543276312464542923745097955554623488 - (35983925560064640456893186443359523059714184142420555611126100956325156702496265080549659641812659343438851456006143766706954786286149857075384106019 : Int) * 690874492007777249906502912173978832569215897581658826839865276042415222741707008852569302649951021967475059185903125044499496472840980315) * (421322718525708801397274474504288091064545081465281962287818789663541756594097358662728932600950028184694589053082072580172649640591556649582417941162666512875520 : Int) = (-117475807254480640609144837216176950239827140225025738789232900525872286247106763769850935556219437770692953050280543377514164250548158406955436213002169831113359 : Int) * 690874492007777249906502912173978832569215897581658826839865276042415222741707008852569302649951021967475059185903125044499496472840980315 * 2553471021367932129680451360632049036754818675547163407804962361597222767236953688865023833945151685967845994261103470182864543276312464542923745097955554623488 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G033082E2LogY * q11EdgeS002G033082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G033082E2LogY) * q11EdgeS002G033082E2LogP6) / ((1 : Rat) - (q11EdgeS002G033082E2LogY ^ 2))))) = N3.frac (-117475807254480640609144837216176950239827140225025738789232900525872286247106763769850935556219437770692953050280543377514164250548158406955436213002169831113359) (421322718525708801397274474504288091064545081465281962287818789663541756594097358662728932600950028184694589053082072580172649640591556649582417941162666512875520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G033082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (421322718525708801397274474504288091064545081465281962287818789663541756594097358662728932600950028184694589053082072580172649640591556649582417941162666512875520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (40180465557642822398879477930477913958029277941253849247724417654375243815812812677643674144835474794835528283413131006257309879359393753965608400455729152000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-117475807254480640609144837216176950239827140225025738789232900525872286247106763769850935556219437770692953050280543377514164250548158406955436213002169831113359 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 421322718525708801397274474504288091064545081465281962287818789663541756594097358662728932600950028184694589053082072580172649640591556649582417941162666512875520) * (40180465557642822398879477930477913958029277941253849247724417654375243815812812677643674144835474794835528283413131006257309879359393753965608400455729152000000000000000000000 : Int) = (-66905318847501146981045573402954183524525287367247121068910926412029296850102333011110245865571321699521614292369387269099707583280875805245964996472949131926289310122610116447 : Int) * 421322718525708801397274474504288091064545081465281962287818789663541756594097358662728932600950028184694589053082072580172649640591556649582417941162666512875520 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G033082E2LogY * q11EdgeS002G033082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G033082E2LogY) * q11EdgeS002G033082E2LogP6) / ((1 : Rat) - (q11EdgeS002G033082E2LogY ^ 2))))) + ((q11EdgeS002G033082E2LogK : Rat) * L2.hi)) = N3.frac (-66905318847501146981045573402954183524525287367247121068910926412029296850102333011110245865571321699521614292369387269099707583280875805245964996472949131926289310122610116447) (40180465557642822398879477930477913958029277941253849247724417654375243815812812677643674144835474794835528283413131006257309879359393753965608400455729152000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (690874492007777249906502912173978832569215897581658826839865276042415222741707008852569302649951021967475059185903125044499496472840980315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2553471021367932129680451360632049036754818675547163407804962361597222767236953688865023833945151685967845994261103470182864543276312464542923745097955554623488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (421322718525708801397274474504288091064545081465281962287818789663541756594097358662728932600950028184694589053082072580172649640591556649582417941162666512875520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-192633900540752627931549840952662165825580230465470041277621073575017811145350114102225428535702371702239689261192746312807171533602686328 : Int) * 2553471021367932129680451360632049036754818675547163407804962361597222767236953688865023833945151685967845994261103470182864543276312464542923745097955554623488 + (35983925560064640456893186443359523059714184142420555611126100956325156702496265080549659641812659343438851456006143766706954786286149857075384106019 : Int) * 690874492007777249906502912173978832569215897581658826839865276042415222741707008852569302649951021967475059185903125044499496472840980315) * (421322718525708801397274474504288091064545081465281962287818789663541756594097358662728932600950028184694589053082072580172649640591556649582417941162666512875520 : Int) = (-117475807242605945174323505865402198713518497615320058022234117174200672931519462058027168079638050088894775466945722397032136807534863327481006760167293076127089 : Int) * 690874492007777249906502912173978832569215897581658826839865276042415222741707008852569302649951021967475059185903125044499496472840980315 * 2553471021367932129680451360632049036754818675547163407804962361597222767236953688865023833945151685967845994261103470182864543276312464542923745097955554623488 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G033082E2LogY * q11EdgeS002G033082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G033082E2LogY) * q11EdgeS002G033082E2LogP6) / ((1 : Rat) - (q11EdgeS002G033082E2LogY ^ 2))))) = N3.frac (-117475807242605945174323505865402198713518497615320058022234117174200672931519462058027168079638050088894775466945722397032136807534863327481006760167293076127089) (421322718525708801397274474504288091064545081465281962287818789663541756594097358662728932600950028184694589053082072580172649640591556649582417941162666512875520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (421322718525708801397274474504288091064545081465281962287818789663541756594097358662728932600950028184694589053082072580172649640591556649582417941162666512875520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (831969014637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (421322718525708801397274474504288091064545081465281962287818789663541756594097358662728932600950028184694589053082072580172649640591556649582417941162666512875520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-117475807242605945174323505865402198713518497615320058022234117174200672931519462058027168079638050088894775466945722397032136807534863327481006760167293076127089 : Int) * 831969014637 + (1 : Int) * 421322718525708801397274474504288091064545081465281962287818789663541756594097358662728932600950028184694589053082072580172649640591556649582417941162666512875520) * (421322718525708801397274474504288091064545081465281962287818789663541756594097358662728932600950028184694589053082072580172649640591556649582417941162666512875520 : Int) = (-117475807242099528816125913687737985539670433726580893531742126108480020406352838366843690821699145744923777574618966906062687283261314718279629588939729593974129 : Int) * 421322718525708801397274474504288091064545081465281962287818789663541756594097358662728932600950028184694589053082072580172649640591556649582417941162666512875520 * 831969014637 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G033082E2LogY * q11EdgeS002G033082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G033082E2LogY) * q11EdgeS002G033082E2LogP6) / ((1 : Rat) - (q11EdgeS002G033082E2LogY ^ 2))))) + ((q11EdgeS002G033082E2LogUp - q11EdgeS002G033082E2LogDown) / q11EdgeS002G033082E2LogDown)) = N3.frac (-117475807242099528816125913687737985539670433726580893531742126108480020406352838366843690821699145744923777574618966906062687283261314718279629588939729593974129) (421322718525708801397274474504288091064545081465281962287818789663541756594097358662728932600950028184694589053082072580172649640591556649582417941162666512875520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G033082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (421322718525708801397274474504288091064545081465281962287818789663541756594097358662728932600950028184694589053082072580172649640591556649582417941162666512875520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (40180465557642822398879477930477913958029277941253849247724417654375243815812812677643674144835474794835528283413131006257309879359393753965608400455729152000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-117475807242099528816125913687737985539670433726580893531742126108480020406352838366843690821699145744923777574618966906062687283261314718279629588939729593974129 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 421322718525708801397274474504288091064545081465281962287818789663541756594097358662728932600950028184694589053082072580172649640591556649582417941162666512875520) * (40180465557642822398879477930477913958029277941253849247724417654375243815812812677643674144835474794835528283413131006257309879359393753965608400455729152000000000000000000000 : Int) = (-66905318846320392148409544258143470490567686254170584753029210200679539677963206902718071311918702648246872800969290706921966900164629788377740669066674016871358161986249439393 : Int) * 421322718525708801397274474504288091064545081465281962287818789663541756594097358662728932600950028184694589053082072580172649640591556649582417941162666512875520 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G033082E2LogY * q11EdgeS002G033082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G033082E2LogY) * q11EdgeS002G033082E2LogP6) / ((1 : Rat) - (q11EdgeS002G033082E2LogY ^ 2))))) + ((q11EdgeS002G033082E2LogUp - q11EdgeS002G033082E2LogDown) / q11EdgeS002G033082E2LogDown)) + ((q11EdgeS002G033082E2LogK : Rat) * L2.lo)) = N3.frac (-66905318846320392148409544258143470490567686254170584753029210200679539677963206902718071311918702648246872800969290706921966900164629788377740669066674016871358161986249439393) (40180465557642822398879477930477913958029277941253849247724417654375243815812812677643674144835474794835528283413131006257309879359393753965608400455729152000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (40180465557642822398879477930477913958029277941253849247724417654375243815812812677643674144835474794835528283413131006257309879359393753965608400455729152000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-1830819404702 : Int) * 40180465557642822398879477930477913958029277941253849247724417654375243815812812677643674144835474794835528283413131006257309879359393753965608400455729152000000000000000000000 ≤ (-66905318847501146981045573402954183524525287367247121068910926412029296850102333011110245865571321699521614292369387269099707583280875805245964996472949131926289310122610116447 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4568143503190745800675480798099722657220812656871091290419621535794999526784197277854893547546584739821077486395479425941870510046490175718072774466742883580876723554120368128 rfl
  have hInt115 : (-66905318847501146981045573402954183524525287367247121068910926412029296850102333011110245865571321699521614292369387269099707583280875805245964996472949131926289310122610116447 : Int) * 1099511627776 < ((-1830819404702 : Int)+1) * 40180465557642822398879477930477913958029277941253849247724417654375243815812812677643674144835474794835528283413131006257309879359393753965608400455729152000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35612322054452076598203997132378191300808465284382757957304796118580244289028615399788780597288890055014450797017651580315439369312903578247535625988986268419123276445879631871 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G033082E2LogY * q11EdgeS002G033082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G033082E2LogY) * q11EdgeS002G033082E2LogP6) / ((1 : Rat) - (q11EdgeS002G033082E2LogY ^ 2))))) + ((q11EdgeS002G033082E2LogK : Rat) * L2.hi))) = N3.frac (-1830819404702) 1099511627776 := root129_rdn_cert (-1830819404702 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (40180465557642822398879477930477913958029277941253849247724417654375243815812812677643674144835474794835528283413131006257309879359393753965608400455729152000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-1830819404669 : Int)-1) * 40180465557642822398879477930477913958029277941253849247724417654375243815812812677643674144835474794835528283413131006257309879359393753965608400455729152000000000000000000000 < (-66905318846320392148409544258143470490567686254170584753029210200679539677963206902718071311918702648246872800969290706921966900164629788377740669066674016871358161986249439393 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17046913694639282992336498392748039207175802483831827580897410996808380797194249260174740425531216308010248780804541152869812607803573966014923790812440362595393563835112620031 rfl
  have hInt119 : (-66905318846320392148409544258143470490567686254170584753029210200679539677963206902718071311918702648246872800969290706921966900164629788377740669066674016871358161986249439393 : Int) * 1099511627776 ≤ (-1830819404669 : Int) * 40180465557642822398879477930477913958029277941253849247724417654375243815812812677643674144835474794835528283413131006257309879359393753965608400455729152000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23133551863003539406542979537729874750853475457422021666827006657566863018618563417468933719304258486825279502608589853387497271555819787950684609643288789404606436164887379968 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G033082E2LogY * q11EdgeS002G033082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G033082E2LogY) * q11EdgeS002G033082E2LogP6) / ((1 : Rat) - (q11EdgeS002G033082E2LogY ^ 2))))) + ((q11EdgeS002G033082E2LogUp - q11EdgeS002G033082E2LogDown) / q11EdgeS002G033082E2LogDown)) + ((q11EdgeS002G033082E2LogK : Rat) * L2.lo))) = N3.frac (-1830819404669) 1099511627776 := root129_rup_cert (-1830819404669 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G033082E2LogPositive.lo = N3.frac (-915409702351) (549755813888) := rfl
  have hBridge122 : q11EdgeS002G033082E2LogPositive.hi = N3.frac (-1830819404669) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-1830819404702 : Int) * 549755813888 = (-915409702351 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G033082E2LogY * q11EdgeS002G033082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G033082E2LogY) * q11EdgeS002G033082E2LogP6) / ((1 : Rat) - (q11EdgeS002G033082E2LogY ^ 2))))) + ((q11EdgeS002G033082E2LogK : Rat) * L2.hi))) = q11EdgeS002G033082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-1830819404669 : Int) * 1099511627776 = (-1830819404669 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G033082E2LogY * q11EdgeS002G033082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G033082E2LogY) * q11EdgeS002G033082E2LogP6) / ((1 : Rat) - (q11EdgeS002G033082E2LogY ^ 2))))) + ((q11EdgeS002G033082E2LogUp - q11EdgeS002G033082E2LogDown) / q11EdgeS002G033082E2LogDown)) + ((q11EdgeS002G033082E2LogK : Rat) * L2.lo))) = q11EdgeS002G033082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G033082E2LogValue : QI := ⟨((-915409702351 : Rat) / 549755813888), ((-1830819404669 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G033082E2LogValue_exact : logI q11EdgeS002G033082E2LogArgument = q11EdgeS002G033082E2LogValue := by
  refine q11LogI082_exact q11EdgeS002G033082E2LogArgument q11EdgeS002G033082E2LogK q11EdgeS002G033082E2LogPositive q11EdgeS002G033082E2LogValue q11EdgeS002G033082E2LogK_exact q11EdgeS002G033082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G033082E2LogArgument = N3.frac (69871208358814144249388975991301) (369360900156925575545416900000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (369360900156925575545416900000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 369360900156925575545416899999999 rfl
  have hInt7 : (0 : Int) * 369360900156925575545416900000000 < (69871208358814144249388975991301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 69871208358814144249388975991300 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G033082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G033082E2LogPositive.lo = N3.frac (-915409702351) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G033082E2LogPositive.hi = N3.frac (-1830819404669) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G033082E2LogValue.lo = N3.frac (-915409702351) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G033082E2LogValue.hi = N3.frac (-1830819404669) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-915409702351 : Int) * 549755813888 = (-915409702351 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G033082E2LogPositive.lo = q11EdgeS002G033082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-1830819404669 : Int) * 1099511627776 = (-1830819404669 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G033082E2LogPositive.hi = q11EdgeS002G033082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G033082E2AtanMagnitude : Rat := ((7439088208034401 : Rat) / 3811977832031250)
def q11EdgeS002G033082E2AtanReduced : Rat := ((3811977832031250 : Rat) / 7439088208034401)
def q11EdgeS002G033082E2AtanRatio : Rat := ((184867456028099 : Rat) / 18690154248100052)
def q11EdgeS002G033082E2AtanDown : Rat := ((2718863563 : Rat) / 274877906944)
def q11EdgeS002G033082E2AtanUp : Rat := ((10875454253 : Rat) / 1099511627776)
def q11EdgeS002G033082E2AtanIndex : Nat := 2
theorem q11EdgeS002G033082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G033082E2AtanArgument = q11EdgeS002G033082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS002G033082E2AtanArgument = N3.frac (7439088208034401) (3811977832031250) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3811977832031250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3811977832031249 rfl
  have hInt5 : (0 : Int) * 3811977832031250 ≤ (7439088208034401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7439088208034401 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G033082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G033082E2AtanMagnitude = N3.frac (7439088208034401) (3811977832031250) := rfl
  have hInt8 : (3811977832031250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3811977832031250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7439088208034401 : Int) * 3811977832031250 = (7439088208034401 : Int) * 3811977832031250 := rfl
  have hBridge11 : q11EdgeS002G033082E2AtanArgument = q11EdgeS002G033082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G033082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS002G033082E2AtanMagnitude = q11EdgeS002G033082E2AtanReduced := by
  have hBridge1 : q11EdgeS002G033082E2AtanMagnitude = N3.frac (7439088208034401) (3811977832031250) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3811977832031250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3811977832031249 rfl
  have hInt5 : (1 : Int) * 3811977832031250 < (7439088208034401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3627110376003150 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G033082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (3811977832031250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7439088208034401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7439088208034401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 3811977832031250 * (7439088208034401 : Int) = (3811977832031250 : Int) * 1 * (7439088208034401 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G033082E2AtanMagnitude) = N3.frac (3811977832031250) (7439088208034401) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G033082E2AtanReduced = N3.frac (3811977832031250) (7439088208034401) := rfl
  have hInt14 : (7439088208034401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7439088208034401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3811977832031250 : Int) * 7439088208034401 = (3811977832031250 : Int) * 7439088208034401 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G033082E2AtanMagnitude) = q11EdgeS002G033082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G033082E2AtanIndex_exact : atIdx q11EdgeS002G033082E2AtanReduced = q11EdgeS002G033082E2AtanIndex := by
  have hBridge1 : q11EdgeS002G033082E2AtanReduced = N3.frac (3811977832031250) (7439088208034401) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (7439088208034401 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7439088208034400 rfl
  have hInt12 : (1 : Int) * 7439088208034401 ≤ (3811977832031250 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23056734448215599 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G033082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (7439088208034401 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7439088208034400 rfl
  have hInt24 : (3 : Int) * 7439088208034401 ≤ (3811977832031250 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8178558032146797 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS002G033082E2AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (7439088208034401 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7439088208034400 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (3811977832031250 : Int) * 8 < (5 : Int) * 7439088208034401 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6699618383922004 rfl
  have hBridge37 : q11EdgeS002G033082E2AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS002G033082E2AtanIndex]
theorem q11EdgeS002G033082E2AtanRatio_exact : (q11EdgeS002G033082E2AtanReduced - (q11EdgeS002G033082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS002G033082E2AtanReduced * ((q11EdgeS002G033082E2AtanIndex : Rat) / 4)) = q11EdgeS002G033082E2AtanRatio := by
  have hBridge1 : q11EdgeS002G033082E2AtanReduced = N3.frac (3811977832031250) (7439088208034401) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS002G033082E2AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS002G033082E2AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS002G033082E2AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G033082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (7439088208034401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14878176416068802 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3811977832031250 : Int) * 2 - (1 : Int) * 7439088208034401) * (14878176416068802 : Int) = (184867456028099 : Int) * 7439088208034401 * 2 := rfl
  have hBridge16 : (q11EdgeS002G033082E2AtanReduced - ((q11EdgeS002G033082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (184867456028099) (14878176416068802) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (7439088208034401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7439088208034401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3811977832031250 : Int) * (1 : Int) * (7439088208034401 : Int) = (1905988916015625 : Int) * 7439088208034401 * 2 := rfl
  have hBridge22 : (q11EdgeS002G033082E2AtanReduced * ((q11EdgeS002G033082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (1905988916015625) (7439088208034401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (7439088208034401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7439088208034401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 7439088208034401 + (1905988916015625 : Int) * 1) * (7439088208034401 : Int) = (9345077124050026 : Int) * 1 * 7439088208034401 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G033082E2AtanReduced * ((q11EdgeS002G033082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (9345077124050026) (7439088208034401) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (14878176416068802 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (7439088208034401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18690154248100052 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9345077124050026 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (184867456028099 : Int) * 7439088208034401 * (18690154248100052 : Int) = (184867456028099 : Int) * 14878176416068802 * (9345077124050026 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G033082E2AtanReduced - ((q11EdgeS002G033082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G033082E2AtanReduced * ((q11EdgeS002G033082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (184867456028099) (18690154248100052) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G033082E2AtanRatio = N3.frac (184867456028099) (18690154248100052) := rfl
  have hInt35 : (18690154248100052 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (18690154248100052 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (184867456028099 : Int) * 18690154248100052 = (184867456028099 : Int) * 18690154248100052 := rfl
  have hBridge38 : ((q11EdgeS002G033082E2AtanReduced - ((q11EdgeS002G033082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G033082E2AtanReduced * ((q11EdgeS002G033082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G033082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G033082E2AtanDown_exact : rdn q11EdgeS002G033082E2AtanRatio = q11EdgeS002G033082E2AtanDown := by
  have hBridge1 : q11EdgeS002G033082E2AtanRatio = N3.frac (184867456028099) (18690154248100052) := rfl
  have hInt2 : 0 < (18690154248100052 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (10875454252 : Int) * 18690154248100052 ≤ (184867456028099 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12227661640056720 rfl
  have hInt4 : (184867456028099 : Int) * 1099511627776 < ((10875454252 : Int)+1) * 18690154248100052 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6462492608043331 rfl
  have hBridge5 : (rdn q11EdgeS002G033082E2AtanRatio) = N3.frac (10875454252) 1099511627776 := root129_rdn_cert (10875454252 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G033082E2AtanDown = N3.frac (2718863563) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10875454252 : Int) * 274877906944 = (2718863563 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G033082E2AtanRatio) = q11EdgeS002G033082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G033082E2AtanUp_exact : rup q11EdgeS002G033082E2AtanRatio = q11EdgeS002G033082E2AtanUp := by
  have hBridge1 : q11EdgeS002G033082E2AtanRatio = N3.frac (184867456028099) (18690154248100052) := rfl
  have hInt2 : 0 < (18690154248100052 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((10875454253 : Int)-1) * 18690154248100052 < (184867456028099 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12227661640056719 rfl
  have hInt4 : (184867456028099 : Int) * 1099511627776 ≤ (10875454253 : Int) * 18690154248100052 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6462492608043332 rfl
  have hBridge5 : (rup q11EdgeS002G033082E2AtanRatio) = N3.frac (10875454253) 1099511627776 := root129_rup_cert (10875454253 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G033082E2AtanUp = N3.frac (10875454253) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10875454253 : Int) * 1099511627776 = (10875454253 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G033082E2AtanRatio) = q11EdgeS002G033082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G033082E2AtanH0 : Rat := ((8532718707405282417850681203882502461315911420846169114554479216624778557791829877153948374009916210922155566638825853 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS002G033082E2AtanH1 : Rat := ((37642215227064206236081656642365045965732785212248652927063323614319112866644383537004732831323 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS002G033082E2AtanH2 : Rat := ((298911000190164186865813342922080677879317507943139860628497303180330253 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS002G033082E2AtanH3 : Rat := ((565147082152518020080019810657147750433886411279 : Rat) / (693 * 2 ^ 152))
def q11EdgeS002G033082E2AtanH4 : Rat := ((831069971013389676115775 : Rat) / (99 * 2 ^ 76))
def q11EdgeS002G033082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G033082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G033082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G033082E2AtanP1 : Rat := ((7392219074209054969 : Rat) / (1 * 2 ^ 76))
def q11EdgeS002G033082E2AtanP2 : Rat := ((54644902841100177734756261392063590961 : Rat) / (1 * 2 ^ 152))
def q11EdgeS002G033082E2AtanP3 : Rat := ((403947093090281313465109557785576229770711940968380535209 : Rat) / (1 * 2 ^ 228))
def q11EdgeS002G033082E2AtanP4 : Rat := ((2986065406513278276446184780749969568976530803947877685189372999234320903521 : Rat) / (1 * 2 ^ 304))
def q11EdgeS002G033082E2AtanP5 : Rat := ((22073649654863271320405937858959263662215826352285387935222719034133590509929217939775634645849 : Rat) / (1 * 2 ^ 380))
def q11EdgeS002G033082E2AtanP6 : Rat := ((163173254016088397261056241148983443039347579903203244235629264936216144367380658950224376558094251891669288673681 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS002G033082E2AtanH6_exact : hsum (-q11EdgeS002G033082E2AtanDown ^ 2) 6 0 = q11EdgeS002G033082E2AtanH6 := by
  have hBridge1 : q11EdgeS002G033082E2AtanDown = N3.frac (2718863563) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2718863563 : Int) * (2718863563 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (7392219074209054969 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G033082E2AtanDown * q11EdgeS002G033082E2AtanDown) = N3.frac (7392219074209054969) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082E2AtanDown ^ 2) = (q11EdgeS002G033082E2AtanDown * q11EdgeS002G033082E2AtanDown) := pow_two q11EdgeS002G033082E2AtanDown
  have hBridge8 : (q11EdgeS002G033082E2AtanDown ^ 2) = N3.frac (7392219074209054969) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G033082E2AtanDown ^ 2)) = N3.frac (-7392219074209054969) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7392219074209054969) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G033082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G033082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G033082E2AtanH5_exact : hsum (-q11EdgeS002G033082E2AtanDown ^ 2) 5 1 = q11EdgeS002G033082E2AtanH5 := by
  have hBridge1 : q11EdgeS002G033082E2AtanDown = N3.frac (2718863563) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2718863563 : Int) * (2718863563 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (7392219074209054969 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G033082E2AtanDown * q11EdgeS002G033082E2AtanDown) = N3.frac (7392219074209054969) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082E2AtanDown ^ 2) = (q11EdgeS002G033082E2AtanDown * q11EdgeS002G033082E2AtanDown) := pow_two q11EdgeS002G033082E2AtanDown
  have hBridge8 : (q11EdgeS002G033082E2AtanDown ^ 2) = N3.frac (7392219074209054969) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G033082E2AtanDown ^ 2)) = N3.frac (-7392219074209054969) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7392219074209054969) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G033082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G033082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-7392219074209054969 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G033082E2AtanDown ^ 2)) * q11EdgeS002G033082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G033082E2AtanDown ^ 2)) * q11EdgeS002G033082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G033082E2AtanDown ^ 2)) * q11EdgeS002G033082E2AtanH6)) = q11EdgeS002G033082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G033082E2AtanDown ^ 2) 5 0 q11EdgeS002G033082E2AtanH6 q11EdgeS002G033082E2AtanH5 q11EdgeS002G033082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_8e0f3b018df2aa78 : q11EdgeS002G033082E2AtanH4 = N3.frac (831069971013389676115775) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G033082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082E2AtanH4_exact : hsum (-q11EdgeS002G033082E2AtanDown ^ 2) 4 2 = q11EdgeS002G033082E2AtanH4 := by
  have hBridge1 : q11EdgeS002G033082E2AtanDown = N3.frac (2718863563) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2718863563 : Int) * (2718863563 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (7392219074209054969 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G033082E2AtanDown * q11EdgeS002G033082E2AtanDown) = N3.frac (7392219074209054969) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082E2AtanDown ^ 2) = (q11EdgeS002G033082E2AtanDown * q11EdgeS002G033082E2AtanDown) := pow_two q11EdgeS002G033082E2AtanDown
  have hBridge8 : (q11EdgeS002G033082E2AtanDown ^ 2) = N3.frac (7392219074209054969) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G033082E2AtanDown ^ 2)) = N3.frac (-7392219074209054969) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7392219074209054969) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G033082E2AtanH4 = N3.frac (831069971013389676115775) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_8e0f3b018df2aa78
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G033082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-7392219074209054969 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-7392219074209054969 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G033082E2AtanDown ^ 2)) * q11EdgeS002G033082E2AtanH5) = N3.frac (-7392219074209054969) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-7392219074209054969 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (831069971013389676115775 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G033082E2AtanDown ^ 2)) * q11EdgeS002G033082E2AtanH5)) = N3.frac (831069971013389676115775) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (831069971013389676115775 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (831069971013389676115775 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G033082E2AtanDown ^ 2)) * q11EdgeS002G033082E2AtanH5)) = q11EdgeS002G033082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G033082E2AtanDown ^ 2) 4 1 q11EdgeS002G033082E2AtanH5 q11EdgeS002G033082E2AtanH4 q11EdgeS002G033082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_fede42c98d019861 : q11EdgeS002G033082E2AtanH3 = N3.frac (565147082152518020080019810657147750433886411279) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G033082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082E2AtanH3_exact : hsum (-q11EdgeS002G033082E2AtanDown ^ 2) 3 3 = q11EdgeS002G033082E2AtanH3 := by
  have hBridge1 : q11EdgeS002G033082E2AtanDown = N3.frac (2718863563) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2718863563 : Int) * (2718863563 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (7392219074209054969 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G033082E2AtanDown * q11EdgeS002G033082E2AtanDown) = N3.frac (7392219074209054969) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082E2AtanDown ^ 2) = (q11EdgeS002G033082E2AtanDown * q11EdgeS002G033082E2AtanDown) := pow_two q11EdgeS002G033082E2AtanDown
  have hBridge8 : (q11EdgeS002G033082E2AtanDown ^ 2) = N3.frac (7392219074209054969) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G033082E2AtanDown ^ 2)) = N3.frac (-7392219074209054969) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7392219074209054969) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G033082E2AtanH3 = N3.frac (565147082152518020080019810657147750433886411279) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_fede42c98d019861
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G033082E2AtanH4 = N3.frac (831069971013389676115775) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_8e0f3b018df2aa78
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-7392219074209054969 : Int) * (831069971013389676115775 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-6143451291727545580204749264617653383035975 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G033082E2AtanDown ^ 2)) * q11EdgeS002G033082E2AtanH4) = N3.frac (-6143451291727545580204749264617653383035975) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-6143451291727545580204749264617653383035975 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (565147082152518020080019810657147750433886411279 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G033082E2AtanDown ^ 2)) * q11EdgeS002G033082E2AtanH4)) = N3.frac (565147082152518020080019810657147750433886411279) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (565147082152518020080019810657147750433886411279 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (565147082152518020080019810657147750433886411279 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G033082E2AtanDown ^ 2)) * q11EdgeS002G033082E2AtanH4)) = q11EdgeS002G033082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G033082E2AtanDown ^ 2) 3 2 q11EdgeS002G033082E2AtanH4 q11EdgeS002G033082E2AtanH3 q11EdgeS002G033082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f3b6db4e61cd49d1 : q11EdgeS002G033082E2AtanH2 = N3.frac (298911000190164186865813342922080677879317507943139860628497303180330253) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G033082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082E2AtanH2_exact : hsum (-q11EdgeS002G033082E2AtanDown ^ 2) 2 4 = q11EdgeS002G033082E2AtanH2 := by
  have hBridge1 : q11EdgeS002G033082E2AtanDown = N3.frac (2718863563) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2718863563 : Int) * (2718863563 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (7392219074209054969 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G033082E2AtanDown * q11EdgeS002G033082E2AtanDown) = N3.frac (7392219074209054969) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082E2AtanDown ^ 2) = (q11EdgeS002G033082E2AtanDown * q11EdgeS002G033082E2AtanDown) := pow_two q11EdgeS002G033082E2AtanDown
  have hBridge8 : (q11EdgeS002G033082E2AtanDown ^ 2) = N3.frac (7392219074209054969) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G033082E2AtanDown ^ 2)) = N3.frac (-7392219074209054969) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7392219074209054969) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G033082E2AtanH2 = N3.frac (298911000190164186865813342922080677879317507943139860628497303180330253) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_f3b6db4e61cd49d1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G033082E2AtanH3 = N3.frac (565147082152518020080019810657147750433886411279) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_fede42c98d019861
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-7392219074209054969 : Int) * (565147082152518020080019810657147750433886411279 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-4177691040421435490904072558597405994229882798001408395905452595351 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G033082E2AtanDown ^ 2)) * q11EdgeS002G033082E2AtanH3) = N3.frac (-4177691040421435490904072558597405994229882798001408395905452595351) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-4177691040421435490904072558597405994229882798001408395905452595351 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298911000190164186865813342922080677879317507943139860628497303180330253 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G033082E2AtanDown ^ 2)) * q11EdgeS002G033082E2AtanH3)) = N3.frac (298911000190164186865813342922080677879317507943139860628497303180330253) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298911000190164186865813342922080677879317507943139860628497303180330253 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298911000190164186865813342922080677879317507943139860628497303180330253 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G033082E2AtanDown ^ 2)) * q11EdgeS002G033082E2AtanH3)) = q11EdgeS002G033082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G033082E2AtanDown ^ 2) 2 3 q11EdgeS002G033082E2AtanH3 q11EdgeS002G033082E2AtanH2 q11EdgeS002G033082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_4bb0d951ae900f52 : q11EdgeS002G033082E2AtanH1 = N3.frac (37642215227064206236081656642365045965732785212248652927063323614319112866644383537004732831323) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G033082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082E2AtanH1_exact : hsum (-q11EdgeS002G033082E2AtanDown ^ 2) 1 5 = q11EdgeS002G033082E2AtanH1 := by
  have hBridge1 : q11EdgeS002G033082E2AtanDown = N3.frac (2718863563) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2718863563 : Int) * (2718863563 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (7392219074209054969 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G033082E2AtanDown * q11EdgeS002G033082E2AtanDown) = N3.frac (7392219074209054969) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082E2AtanDown ^ 2) = (q11EdgeS002G033082E2AtanDown * q11EdgeS002G033082E2AtanDown) := pow_two q11EdgeS002G033082E2AtanDown
  have hBridge8 : (q11EdgeS002G033082E2AtanDown ^ 2) = N3.frac (7392219074209054969) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G033082E2AtanDown ^ 2)) = N3.frac (-7392219074209054969) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7392219074209054969) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G033082E2AtanH1 = N3.frac (37642215227064206236081656642365045965732785212248652927063323614319112866644383537004732831323) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_4bb0d951ae900f52
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G033082E2AtanH2 = N3.frac (298911000190164186865813342922080677879317507943139860628497303180330253) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_f3b6db4e61cd49d1
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-7392219074209054969 : Int) * (298911000190164186865813342922080677879317507943139860628497303180330253 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-2209615597096638159219679440262450498350702697848984692551889749853552982078793264450677157 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G033082E2AtanDown ^ 2)) * q11EdgeS002G033082E2AtanH2) = N3.frac (-2209615597096638159219679440262450498350702697848984692551889749853552982078793264450677157) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-2209615597096638159219679440262450498350702697848984692551889749853552982078793264450677157 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37642215227064206236081656642365045965732785212248652927063323614319112866644383537004732831323 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G033082E2AtanDown ^ 2)) * q11EdgeS002G033082E2AtanH2)) = N3.frac (37642215227064206236081656642365045965732785212248652927063323614319112866644383537004732831323) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37642215227064206236081656642365045965732785212248652927063323614319112866644383537004732831323 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37642215227064206236081656642365045965732785212248652927063323614319112866644383537004732831323 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G033082E2AtanDown ^ 2)) * q11EdgeS002G033082E2AtanH2)) = q11EdgeS002G033082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G033082E2AtanDown ^ 2) 1 4 q11EdgeS002G033082E2AtanH2 q11EdgeS002G033082E2AtanH1 q11EdgeS002G033082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_22b06a80e5f104cd : q11EdgeS002G033082E2AtanH0 = N3.frac (8532718707405282417850681203882502461315911420846169114554479216624778557791829877153948374009916210922155566638825853) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G033082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082E2AtanH0_exact : hsum (-q11EdgeS002G033082E2AtanDown ^ 2) 0 6 = q11EdgeS002G033082E2AtanH0 := by
  have hBridge1 : q11EdgeS002G033082E2AtanDown = N3.frac (2718863563) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2718863563 : Int) * (2718863563 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (7392219074209054969 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G033082E2AtanDown * q11EdgeS002G033082E2AtanDown) = N3.frac (7392219074209054969) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082E2AtanDown ^ 2) = (q11EdgeS002G033082E2AtanDown * q11EdgeS002G033082E2AtanDown) := pow_two q11EdgeS002G033082E2AtanDown
  have hBridge8 : (q11EdgeS002G033082E2AtanDown ^ 2) = N3.frac (7392219074209054969) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G033082E2AtanDown ^ 2)) = N3.frac (-7392219074209054969) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7392219074209054969) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G033082E2AtanH0 = N3.frac (8532718707405282417850681203882502461315911420846169114554479216624778557791829877153948374009916210922155566638825853) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_22b06a80e5f104cd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G033082E2AtanH1 = N3.frac (37642215227064206236081656642365045965732785212248652927063323614319112866644383537004732831323) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_4bb0d951ae900f52
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-7392219074209054969 : Int) * (37642215227064206236081656642365045965732785212248652927063323614319112866644383537004732831323 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-278259501396986558498417804848903346669614914004179473073073732185563348034795880453661813598332540029807511993987 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G033082E2AtanDown ^ 2)) * q11EdgeS002G033082E2AtanH1) = N3.frac (-278259501396986558498417804848903346669614914004179473073073732185563348034795880453661813598332540029807511993987) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-278259501396986558498417804848903346669614914004179473073073732185563348034795880453661813598332540029807511993987 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8532718707405282417850681203882502461315911420846169114554479216624778557791829877153948374009916210922155566638825853 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G033082E2AtanDown ^ 2)) * q11EdgeS002G033082E2AtanH1)) = N3.frac (8532718707405282417850681203882502461315911420846169114554479216624778557791829877153948374009916210922155566638825853) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8532718707405282417850681203882502461315911420846169114554479216624778557791829877153948374009916210922155566638825853 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8532718707405282417850681203882502461315911420846169114554479216624778557791829877153948374009916210922155566638825853 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G033082E2AtanDown ^ 2)) * q11EdgeS002G033082E2AtanH1)) = q11EdgeS002G033082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G033082E2AtanDown ^ 2) 0 5 q11EdgeS002G033082E2AtanH1 q11EdgeS002G033082E2AtanH0 q11EdgeS002G033082E2AtanH1_exact hBridge33
theorem q11EdgeS002G033082E2AtanP0_exact : (q11EdgeS002G033082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G033082E2AtanP0 := by
  have hBridge1 : q11EdgeS002G033082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G033082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_4014e362e26767eb : q11EdgeS002G033082E2AtanP1 = N3.frac (7392219074209054969) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G033082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082E2AtanP1_exact : (q11EdgeS002G033082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G033082E2AtanP1 := by
  have hBridge1 : q11EdgeS002G033082E2AtanP1 = N3.frac (7392219074209054969) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_4014e362e26767eb
  have hBridge2 : q11EdgeS002G033082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G033082E2AtanDown = N3.frac (2718863563) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2718863563 : Int) * (2718863563 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (7392219074209054969 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G033082E2AtanDown * q11EdgeS002G033082E2AtanDown) = N3.frac (7392219074209054969) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082E2AtanDown ^ 2) = (q11EdgeS002G033082E2AtanDown * q11EdgeS002G033082E2AtanDown) := pow_two q11EdgeS002G033082E2AtanDown
  have hBridge10 : (q11EdgeS002G033082E2AtanDown ^ 2) = N3.frac (7392219074209054969) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (7392219074209054969 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (7392219074209054969 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G033082E2AtanP0 * (q11EdgeS002G033082E2AtanDown ^ 2)) = N3.frac (7392219074209054969) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7392219074209054969 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (7392219074209054969 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G033082E2AtanP0 * (q11EdgeS002G033082E2AtanDown ^ 2)) = q11EdgeS002G033082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082E2AtanDown ^ 2) 0 q11EdgeS002G033082E2AtanP0 q11EdgeS002G033082E2AtanP1 q11EdgeS002G033082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_bb911a25f8ec7d54 : q11EdgeS002G033082E2AtanP2 = N3.frac (54644902841100177734756261392063590961) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G033082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082E2AtanP2_exact : (q11EdgeS002G033082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G033082E2AtanP2 := by
  have hBridge1 : q11EdgeS002G033082E2AtanP2 = N3.frac (54644902841100177734756261392063590961) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_bb911a25f8ec7d54
  have hBridge2 : q11EdgeS002G033082E2AtanP1 = N3.frac (7392219074209054969) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_4014e362e26767eb
  have hBridge3 : q11EdgeS002G033082E2AtanDown = N3.frac (2718863563) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2718863563 : Int) * (2718863563 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (7392219074209054969 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G033082E2AtanDown * q11EdgeS002G033082E2AtanDown) = N3.frac (7392219074209054969) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082E2AtanDown ^ 2) = (q11EdgeS002G033082E2AtanDown * q11EdgeS002G033082E2AtanDown) := pow_two q11EdgeS002G033082E2AtanDown
  have hBridge10 : (q11EdgeS002G033082E2AtanDown ^ 2) = N3.frac (7392219074209054969) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7392219074209054969 : Int) * (7392219074209054969 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (54644902841100177734756261392063590961 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G033082E2AtanP1 * (q11EdgeS002G033082E2AtanDown ^ 2)) = N3.frac (54644902841100177734756261392063590961) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (54644902841100177734756261392063590961 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (54644902841100177734756261392063590961 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G033082E2AtanP1 * (q11EdgeS002G033082E2AtanDown ^ 2)) = q11EdgeS002G033082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082E2AtanDown ^ 2) 1 q11EdgeS002G033082E2AtanP1 q11EdgeS002G033082E2AtanP2 q11EdgeS002G033082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0f2a90c0c2072417 : q11EdgeS002G033082E2AtanP3 = N3.frac (403947093090281313465109557785576229770711940968380535209) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G033082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082E2AtanP3_exact : (q11EdgeS002G033082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G033082E2AtanP3 := by
  have hBridge1 : q11EdgeS002G033082E2AtanP3 = N3.frac (403947093090281313465109557785576229770711940968380535209) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_0f2a90c0c2072417
  have hBridge2 : q11EdgeS002G033082E2AtanP2 = N3.frac (54644902841100177734756261392063590961) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_bb911a25f8ec7d54
  have hBridge3 : q11EdgeS002G033082E2AtanDown = N3.frac (2718863563) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2718863563 : Int) * (2718863563 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (7392219074209054969 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G033082E2AtanDown * q11EdgeS002G033082E2AtanDown) = N3.frac (7392219074209054969) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082E2AtanDown ^ 2) = (q11EdgeS002G033082E2AtanDown * q11EdgeS002G033082E2AtanDown) := pow_two q11EdgeS002G033082E2AtanDown
  have hBridge10 : (q11EdgeS002G033082E2AtanDown ^ 2) = N3.frac (7392219074209054969) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (54644902841100177734756261392063590961 : Int) * (7392219074209054969 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (403947093090281313465109557785576229770711940968380535209 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G033082E2AtanP2 * (q11EdgeS002G033082E2AtanDown ^ 2)) = N3.frac (403947093090281313465109557785576229770711940968380535209) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (403947093090281313465109557785576229770711940968380535209 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (403947093090281313465109557785576229770711940968380535209 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G033082E2AtanP2 * (q11EdgeS002G033082E2AtanDown ^ 2)) = q11EdgeS002G033082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082E2AtanDown ^ 2) 2 q11EdgeS002G033082E2AtanP2 q11EdgeS002G033082E2AtanP3 q11EdgeS002G033082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c555a8a345dc1866 : q11EdgeS002G033082E2AtanP4 = N3.frac (2986065406513278276446184780749969568976530803947877685189372999234320903521) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G033082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082E2AtanP4_exact : (q11EdgeS002G033082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G033082E2AtanP4 := by
  have hBridge1 : q11EdgeS002G033082E2AtanP4 = N3.frac (2986065406513278276446184780749969568976530803947877685189372999234320903521) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_c555a8a345dc1866
  have hBridge2 : q11EdgeS002G033082E2AtanP3 = N3.frac (403947093090281313465109557785576229770711940968380535209) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_0f2a90c0c2072417
  have hBridge3 : q11EdgeS002G033082E2AtanDown = N3.frac (2718863563) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2718863563 : Int) * (2718863563 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (7392219074209054969 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G033082E2AtanDown * q11EdgeS002G033082E2AtanDown) = N3.frac (7392219074209054969) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082E2AtanDown ^ 2) = (q11EdgeS002G033082E2AtanDown * q11EdgeS002G033082E2AtanDown) := pow_two q11EdgeS002G033082E2AtanDown
  have hBridge10 : (q11EdgeS002G033082E2AtanDown ^ 2) = N3.frac (7392219074209054969) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (403947093090281313465109557785576229770711940968380535209 : Int) * (7392219074209054969 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (2986065406513278276446184780749969568976530803947877685189372999234320903521 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G033082E2AtanP3 * (q11EdgeS002G033082E2AtanDown ^ 2)) = N3.frac (2986065406513278276446184780749969568976530803947877685189372999234320903521) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2986065406513278276446184780749969568976530803947877685189372999234320903521 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (2986065406513278276446184780749969568976530803947877685189372999234320903521 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G033082E2AtanP3 * (q11EdgeS002G033082E2AtanDown ^ 2)) = q11EdgeS002G033082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082E2AtanDown ^ 2) 3 q11EdgeS002G033082E2AtanP3 q11EdgeS002G033082E2AtanP4 q11EdgeS002G033082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_4485e2753f2764d7 : q11EdgeS002G033082E2AtanP5 = N3.frac (22073649654863271320405937858959263662215826352285387935222719034133590509929217939775634645849) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G033082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082E2AtanP5_exact : (q11EdgeS002G033082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G033082E2AtanP5 := by
  have hBridge1 : q11EdgeS002G033082E2AtanP5 = N3.frac (22073649654863271320405937858959263662215826352285387935222719034133590509929217939775634645849) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_4485e2753f2764d7
  have hBridge2 : q11EdgeS002G033082E2AtanP4 = N3.frac (2986065406513278276446184780749969568976530803947877685189372999234320903521) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_c555a8a345dc1866
  have hBridge3 : q11EdgeS002G033082E2AtanDown = N3.frac (2718863563) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2718863563 : Int) * (2718863563 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (7392219074209054969 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G033082E2AtanDown * q11EdgeS002G033082E2AtanDown) = N3.frac (7392219074209054969) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082E2AtanDown ^ 2) = (q11EdgeS002G033082E2AtanDown * q11EdgeS002G033082E2AtanDown) := pow_two q11EdgeS002G033082E2AtanDown
  have hBridge10 : (q11EdgeS002G033082E2AtanDown ^ 2) = N3.frac (7392219074209054969) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2986065406513278276446184780749969568976530803947877685189372999234320903521 : Int) * (7392219074209054969 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (22073649654863271320405937858959263662215826352285387935222719034133590509929217939775634645849 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G033082E2AtanP4 * (q11EdgeS002G033082E2AtanDown ^ 2)) = N3.frac (22073649654863271320405937858959263662215826352285387935222719034133590509929217939775634645849) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (22073649654863271320405937858959263662215826352285387935222719034133590509929217939775634645849 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (22073649654863271320405937858959263662215826352285387935222719034133590509929217939775634645849 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G033082E2AtanP4 * (q11EdgeS002G033082E2AtanDown ^ 2)) = q11EdgeS002G033082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082E2AtanDown ^ 2) 4 q11EdgeS002G033082E2AtanP4 q11EdgeS002G033082E2AtanP5 q11EdgeS002G033082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_10e4689771a5a78b : q11EdgeS002G033082E2AtanP6 = N3.frac (163173254016088397261056241148983443039347579903203244235629264936216144367380658950224376558094251891669288673681) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS002G033082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082E2AtanP6_exact : (q11EdgeS002G033082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G033082E2AtanP6 := by
  have hBridge1 : q11EdgeS002G033082E2AtanP6 = N3.frac (163173254016088397261056241148983443039347579903203244235629264936216144367380658950224376558094251891669288673681) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_10e4689771a5a78b
  have hBridge2 : q11EdgeS002G033082E2AtanP5 = N3.frac (22073649654863271320405937858959263662215826352285387935222719034133590509929217939775634645849) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_4485e2753f2764d7
  have hBridge3 : q11EdgeS002G033082E2AtanDown = N3.frac (2718863563) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2718863563 : Int) * (2718863563 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (7392219074209054969 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G033082E2AtanDown * q11EdgeS002G033082E2AtanDown) = N3.frac (7392219074209054969) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082E2AtanDown ^ 2) = (q11EdgeS002G033082E2AtanDown * q11EdgeS002G033082E2AtanDown) := pow_two q11EdgeS002G033082E2AtanDown
  have hBridge10 : (q11EdgeS002G033082E2AtanDown ^ 2) = N3.frac (7392219074209054969) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (22073649654863271320405937858959263662215826352285387935222719034133590509929217939775634645849 : Int) * (7392219074209054969 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (163173254016088397261056241148983443039347579903203244235629264936216144367380658950224376558094251891669288673681 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G033082E2AtanP5 * (q11EdgeS002G033082E2AtanDown ^ 2)) = N3.frac (163173254016088397261056241148983443039347579903203244235629264936216144367380658950224376558094251891669288673681) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (163173254016088397261056241148983443039347579903203244235629264936216144367380658950224376558094251891669288673681 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (163173254016088397261056241148983443039347579903203244235629264936216144367380658950224376558094251891669288673681 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G033082E2AtanP5 * (q11EdgeS002G033082E2AtanDown ^ 2)) = q11EdgeS002G033082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082E2AtanDown ^ 2) 5 q11EdgeS002G033082E2AtanP5 q11EdgeS002G033082E2AtanP6 q11EdgeS002G033082E2AtanP5_exact hBridge19
def q11EdgeS002G033082E2AtanSeries : QI := ⟨((1752889395830515661425190464585366758574188715588534503404902927864636186241027731735261976960245900758692852713828210746118309591607942071239946925089 : Rat) / (3465 * 2 ^ 494)), ((1752889395991699416924984485130930696009054336824709839952961099826429015655868485498089873056488682690776171698396332190072537430450413138331159104479 : Rat) / (3465 * 2 ^ 494))⟩
def q11EdgeS002G033082E2AtanShifted : QI := ⟨((8003435255882236455121415586867129831146010272203993863042213639254298697499171173799290207679013131412048386786459189839269211309507692871687299099357880169574781009 : Rat) / (330448150634765625 * 2 ^ 494)), ((1600687051179521627184504549752694440681526892500528960442200839952144589315831541116071756896772448503308503266465808690094317958878889820915192196152734030250517283 : Rat) / (66089630126953125 * 2 ^ 494))⟩
def q11EdgeS002G033082E2AtanPositive : QI := ⟨((3709026059941513208202910746514255299354518882072083398047152616607544903630733988956792891963436207616688453870076505694950535421152901143299373919679352712472681693 : Rat) / (66089630126953125 * 2 ^ 494)), ((18545130299722937721900167603271094752485290744418703251665638741703009119090898498948641732520549585701349372701838317086492558062023714670734963008933287204871647151 : Rat) / (330448150634765625 * 2 ^ 494))⟩
def q11EdgeS002G033082E2AtanValue : QI := ⟨((1206447789285 : Rat) / 1099511627776), ((1206447789287 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_438ed1d1dd954793 : q11EdgeS002G033082E2AtanSeries.lo = N3.frac (1752889395830515661425190464585366758574188715588534503404902927864636186241027731735261976960245900758692852713828210746118309591607942071239946925089) (((3465 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G033082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f30e25860205894d : q11EdgeS002G033082E2AtanSeries.hi = N3.frac (1752889395991699416924984485130930696009054336824709839952961099826429015655868485498089873056488682690776171698396332190072537430450413138331159104479) (((3465 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G033082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082E2AtanSeries_exact : atser q11EdgeS002G033082E2AtanRatio = q11EdgeS002G033082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G033082E2AtanRatio q11EdgeS002G033082E2AtanDown q11EdgeS002G033082E2AtanUp q11EdgeS002G033082E2AtanH0 q11EdgeS002G033082E2AtanP6 q11EdgeS002G033082E2AtanSeries
    q11EdgeS002G033082E2AtanDown_exact q11EdgeS002G033082E2AtanUp_exact q11EdgeS002G033082E2AtanH0_exact q11EdgeS002G033082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G033082E2AtanDown = N3.frac (2718863563) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G033082E2AtanUp = N3.frac (10875454253) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G033082E2AtanH0 = N3.frac (8532718707405282417850681203882502461315911420846169114554479216624778557791829877153948374009916210922155566638825853) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_22b06a80e5f104cd
  have hBridge7 : q11EdgeS002G033082E2AtanP6 = N3.frac (163173254016088397261056241148983443039347579903203244235629264936216144367380658950224376558094251891669288673681) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_10e4689771a5a78b
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (2718863563 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2718863563 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G033082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (2718863563 : Int) * (8532718707405282417850681203882502461315911420846169114554479216624778557791829877153948374009916210922155566638825853 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (23199297986892680639618757899965110075329648594274207833698146520521894263723895992088636375678657386559271399551921992824094239 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G033082E2AtanDown * q11EdgeS002G033082E2AtanH0) = N3.frac (23199297986892680639618757899965110075329648594274207833698146520521894263723895992088636375678657386559271399551921992824094239) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (2718863563 : Int) * (163173254016088397261056241148983443039347579903203244235629264936216144367380658950224376558094251891669288673681 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (443645814800486159100154812953712337769968110291050367735642194811551594012818959370694888098193814188003452220999867985403 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G033082E2AtanDown * q11EdgeS002G033082E2AtanP6) = N3.frac (443645814800486159100154812953712337769968110291050367735642194811551594012818959370694888098193814188003452220999867985403) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (443645814800486159100154812953712337769968110291050367735642194811551594012818959370694888098193814188003452220999867985403 : Int) * 1 * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (34126601138498935315396524073362487520766777714696182133510938062427045693293766105438068315245678014461804016999989845031 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G033082E2AtanDown * q11EdgeS002G033082E2AtanP6) / (13 : Rat)) = N3.frac (34126601138498935315396524073362487520766777714696182133510938062427045693293766105438068315245678014461804016999989845031) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : ((23199297986892680639618757899965110075329648594274207833698146520521894263723895992088636375678657386559271399551921992824094239 : Int) * ((1 * 2 ^ 494 : Nat) : Int) - (34126601138498935315396524073362487520766777714696182133510938062427045693293766105438068315245678014461804016999989845031 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((3465 * 2 ^ 494 : Nat) : Int) : Int) = (1752889395830515661425190464585366758574188715588534503404902927864636186241027731735261976960245900758692852713828210746118309591607942071239946925089 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((1 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G033082E2AtanDown * q11EdgeS002G033082E2AtanH0) - ((q11EdgeS002G033082E2AtanDown * q11EdgeS002G033082E2AtanP6) / (13 : Rat))) = N3.frac (1752889395830515661425190464585366758574188715588534503404902927864636186241027731735261976960245900758692852713828210746118309591607942071239946925089) (((3465 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt37 : ((23199297986892680639618757899965110075329648594274207833698146520521894263723895992088636375678657386559271399551921992824094239 : Int) * ((1 * 2 ^ 494 : Nat) : Int) + (34126601138498935315396524073362487520766777714696182133510938062427045693293766105438068315245678014461804016999989845031 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((3465 * 2 ^ 494 : Nat) : Int) : Int) = (1752889395830515661425190701082712648371810451286446331806941446778405749085569916966062749579672555284491963399641635398666949811909779881169572989919 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((1 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G033082E2AtanDown * q11EdgeS002G033082E2AtanH0) + ((q11EdgeS002G033082E2AtanDown * q11EdgeS002G033082E2AtanP6) / (13 : Rat))) = N3.frac (1752889395830515661425190701082712648371810451286446331806941446778405749085569916966062749579672555284491963399641635398666949811909779881169572989919) (((3465 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((10875454253 : Int) * 274877906944 - (2718863563 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS002G033082E2AtanUp - q11EdgeS002G033082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt47 : ((1752889395830515661425190701082712648371810451286446331806941446778405749085569916966062749579672555284491963399641635398666949811909779881169572989919 : Int) * 1099511627776 + (1 : Int) * ((3465 * 2 ^ 494 : Nat) : Int)) * (((3465 * 2 ^ 494 : Nat) : Int) : Int) = (1752889395991699416924984485130930696009054336824709839952961099826429015655868485498089873056488682690776171698396332190072537430450413138331159104479 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G033082E2AtanDown * q11EdgeS002G033082E2AtanH0) + ((q11EdgeS002G033082E2AtanDown * q11EdgeS002G033082E2AtanP6) / (13 : Rat))) + (q11EdgeS002G033082E2AtanUp - q11EdgeS002G033082E2AtanDown)) = N3.frac (1752889395991699416924984485130930696009054336824709839952961099826429015655868485498089873056488682690776171698396332190072537430450413138331159104479) (((3465 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G033082E2AtanSeries.lo = N3.frac (1752889395830515661425190464585366758574188715588534503404902927864636186241027731735261976960245900758692852713828210746118309591607942071239946925089) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_438ed1d1dd954793
  have hBridge52 : q11EdgeS002G033082E2AtanSeries.hi = N3.frac (1752889395991699416924984485130930696009054336824709839952961099826429015655868485498089873056488682690776171698396332190072537430450413138331159104479) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f30e25860205894d
  have hInt53 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt54 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt55 : (1752889395830515661425190464585366758574188715588534503404902927864636186241027731735261976960245900758692852713828210746118309591607942071239946925089 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) = (1752889395830515661425190464585366758574188715588534503404902927864636186241027731735261976960245900758692852713828210746118309591607942071239946925089 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G033082E2AtanDown * q11EdgeS002G033082E2AtanH0) - ((q11EdgeS002G033082E2AtanDown * q11EdgeS002G033082E2AtanP6) / (13 : Rat))) = q11EdgeS002G033082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt58 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt59 : (1752889395991699416924984485130930696009054336824709839952961099826429015655868485498089873056488682690776171698396332190072537430450413138331159104479 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) = (1752889395991699416924984485130930696009054336824709839952961099826429015655868485498089873056488682690776171698396332190072537430450413138331159104479 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G033082E2AtanDown * q11EdgeS002G033082E2AtanH0) + ((q11EdgeS002G033082E2AtanDown * q11EdgeS002G033082E2AtanP6) / (13 : Rat))) + (q11EdgeS002G033082E2AtanUp - q11EdgeS002G033082E2AtanDown)) = q11EdgeS002G033082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_58cf9282a92c14f1 : q11EdgeS002G033082E2AtanShifted.lo = N3.frac (8003435255882236455121415586867129831146010272203993863042213639254298697499171173799290207679013131412048386786459189839269211309507692871687299099357880169574781009) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G033082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e81f81a7b66a5b32 : q11EdgeS002G033082E2AtanShifted.hi = N3.frac (1600687051179521627184504549752694440681526892500528960442200839952144589315831541116071756896772448503308503266465808690094317958878889820915192196152734030250517283) (((66089630126953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G033082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082E2AtanShifted_exact : atanS q11EdgeS002G033082E2AtanReduced = q11EdgeS002G033082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G033082E2AtanReduced q11EdgeS002G033082E2AtanRatio q11EdgeS002G033082E2AtanIndex q11EdgeS002G033082E2AtanSeries q11EdgeS002G033082E2AtanShifted
    q11EdgeS002G033082E2AtanIndex_exact q11EdgeS002G033082E2AtanRatio_exact q11EdgeS002G033082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G033082E2AtanSeries.lo = N3.frac (1752889395830515661425190464585366758574188715588534503404902927864636186241027731735261976960245900758692852713828210746118309591607942071239946925089) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_438ed1d1dd954793
  have hBridge9 : q11EdgeS002G033082E2AtanSeries.hi = N3.frac (1752889395991699416924984485130930696009054336824709839952961099826429015655868485498089873056488682690776171698396332190072537430450413138331159104479) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f30e25860205894d
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt12 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt13 : ((463647609000806116214 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) + (1752889395830515661425190464585366758574188715588534503404902927864636186241027731735261976960245900758692852713828210746118309591607942071239946925089 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) = (8003435255882236455121415586867129831146010272203993863042213639254298697499171173799290207679013131412048386786459189839269211309507692871687299099357880169574781009 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS002G033082E2AtanSeries.lo) = N3.frac (8003435255882236455121415586867129831146010272203993863042213639254298697499171173799290207679013131412048386786459189839269211309507692871687299099357880169574781009) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt17 : (((66089630126953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt18 : ((463647609000806116215 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) + (1752889395991699416924984485130930696009054336824709839952961099826429015655868485498089873056488682690776171698396332190072537430450413138331159104479 : Int) * 1000000000000000000000) * (((66089630126953125 * 2 ^ 494 : Nat) : Int) : Int) = (1600687051179521627184504549752694440681526892500528960442200839952144589315831541116071756896772448503308503266465808690094317958878889820915192196152734030250517283 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS002G033082E2AtanSeries.hi) = N3.frac (1600687051179521627184504549752694440681526892500528960442200839952144589315831541116071756896772448503308503266465808690094317958878889820915192196152734030250517283) (((66089630126953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G033082E2AtanShifted.lo = N3.frac (8003435255882236455121415586867129831146010272203993863042213639254298697499171173799290207679013131412048386786459189839269211309507692871687299099357880169574781009) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_58cf9282a92c14f1
  have hBridge21 : q11EdgeS002G033082E2AtanShifted.hi = N3.frac (1600687051179521627184504549752694440681526892500528960442200839952144589315831541116071756896772448503308503266465808690094317958878889820915192196152734030250517283) (((66089630126953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e81f81a7b66a5b32
  have hInt22 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt23 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt24 : (8003435255882236455121415586867129831146010272203993863042213639254298697499171173799290207679013131412048386786459189839269211309507692871687299099357880169574781009 : Int) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) = (8003435255882236455121415586867129831146010272203993863042213639254298697499171173799290207679013131412048386786459189839269211309507692871687299099357880169574781009 : Int) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS002G033082E2AtanSeries.lo) = q11EdgeS002G033082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((66089630126953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt27 : (((66089630126953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt28 : (1600687051179521627184504549752694440681526892500528960442200839952144589315831541116071756896772448503308503266465808690094317958878889820915192196152734030250517283 : Int) * ((66089630126953125 * 2 ^ 494 : Nat) : Int) = (1600687051179521627184504549752694440681526892500528960442200839952144589315831541116071756896772448503308503266465808690094317958878889820915192196152734030250517283 : Int) * ((66089630126953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS002G033082E2AtanSeries.hi) = q11EdgeS002G033082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G033082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_db434661717ab909 : q11EdgeS002G033082E2AtanPositive.lo = N3.frac (3709026059941513208202910746514255299354518882072083398047152616607544903630733988956792891963436207616688453870076505694950535421152901143299373919679352712472681693) (((66089630126953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G033082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e9f982691b8ebd47 : q11EdgeS002G033082E2AtanPositive.hi = N3.frac (18545130299722937721900167603271094752485290744418703251665638741703009119090898498948641732520549585701349372701838317086492558062023714670734963008933287204871647151) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G033082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082E2AtanPositive_exact : atanP q11EdgeS002G033082E2AtanMagnitude = q11EdgeS002G033082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G033082E2AtanMagnitude q11EdgeS002G033082E2AtanReduced q11EdgeS002G033082E2AtanShifted q11EdgeS002G033082E2AtanPositive
    q11EdgeS002G033082E2AtanReduced_exact q11EdgeS002G033082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G033082E2AtanMagnitude = N3.frac (7439088208034401) (3811977832031250) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3811977832031250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3811977832031249 rfl
  have hInt7 : (1 : Int) * 3811977832031250 < (7439088208034401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3627110376003150 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G033082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G033082E2AtanShifted.lo = N3.frac (8003435255882236455121415586867129831146010272203993863042213639254298697499171173799290207679013131412048386786459189839269211309507692871687299099357880169574781009) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_58cf9282a92c14f1
  have hBridge24 : q11EdgeS002G033082E2AtanShifted.hi = N3.frac (1600687051179521627184504549752694440681526892500528960442200839952144589315831541116071756896772448503308503266465808690094317958878889820915192196152734030250517283) (((66089630126953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e81f81a7b66a5b32
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((66089630126953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt32 : (((66089630126953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt33 : ((157079632679489661923 : Int) * ((66089630126953125 * 2 ^ 494 : Nat) : Int) - (1600687051179521627184504549752694440681526892500528960442200839952144589315831541116071756896772448503308503266465808690094317958878889820915192196152734030250517283 : Int) * 100000000000000000000) * (((66089630126953125 * 2 ^ 494 : Nat) : Int) : Int) = (3709026059941513208202910746514255299354518882072083398047152616607544903630733988956792891963436207616688453870076505694950535421152901143299373919679352712472681693 : Int) * 100000000000000000000 * ((66089630126953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G033082E2AtanShifted.hi) = N3.frac (3709026059941513208202910746514255299354518882072083398047152616607544903630733988956792891963436207616688453870076505694950535421152901143299373919679352712472681693) (((66089630126953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt42 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt43 : ((314159265358979323847 : Int) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) - (8003435255882236455121415586867129831146010272203993863042213639254298697499171173799290207679013131412048386786459189839269211309507692871687299099357880169574781009 : Int) * 200000000000000000000) * (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) = (18545130299722937721900167603271094752485290744418703251665638741703009119090898498948641732520549585701349372701838317086492558062023714670734963008933287204871647151 : Int) * 200000000000000000000 * ((330448150634765625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G033082E2AtanShifted.lo) = N3.frac (18545130299722937721900167603271094752485290744418703251665638741703009119090898498948641732520549585701349372701838317086492558062023714670734963008933287204871647151) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G033082E2AtanPositive.lo = N3.frac (3709026059941513208202910746514255299354518882072083398047152616607544903630733988956792891963436207616688453870076505694950535421152901143299373919679352712472681693) (((66089630126953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_db434661717ab909
  have hBridge46 : q11EdgeS002G033082E2AtanPositive.hi = N3.frac (18545130299722937721900167603271094752485290744418703251665638741703009119090898498948641732520549585701349372701838317086492558062023714670734963008933287204871647151) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e9f982691b8ebd47
  have hInt47 : (((66089630126953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt48 : (((66089630126953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt49 : (3709026059941513208202910746514255299354518882072083398047152616607544903630733988956792891963436207616688453870076505694950535421152901143299373919679352712472681693 : Int) * ((66089630126953125 * 2 ^ 494 : Nat) : Int) = (3709026059941513208202910746514255299354518882072083398047152616607544903630733988956792891963436207616688453870076505694950535421152901143299373919679352712472681693 : Int) * ((66089630126953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G033082E2AtanShifted.hi) = q11EdgeS002G033082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt52 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt53 : (18545130299722937721900167603271094752485290744418703251665638741703009119090898498948641732520549585701349372701838317086492558062023714670734963008933287204871647151 : Int) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) = (18545130299722937721900167603271094752485290744418703251665638741703009119090898498948641732520549585701349372701838317086492558062023714670734963008933287204871647151 : Int) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G033082E2AtanShifted.lo) = q11EdgeS002G033082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G033082E2AtanValue_exact : atanI q11EdgeS002G033082E2AtanArgument = q11EdgeS002G033082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G033082E2AtanArgument q11EdgeS002G033082E2AtanMagnitude q11EdgeS002G033082E2AtanPositive q11EdgeS002G033082E2AtanValue
    q11EdgeS002G033082E2AtanMagnitude_exact q11EdgeS002G033082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G033082E2AtanArgument = N3.frac (7439088208034401) (3811977832031250) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3811977832031250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3811977832031249 rfl
  have hInt7 : (0 : Int) * 3811977832031250 ≤ (7439088208034401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7439088208034401 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G033082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G033082E2AtanPositive.lo = N3.frac (3709026059941513208202910746514255299354518882072083398047152616607544903630733988956792891963436207616688453870076505694950535421152901143299373919679352712472681693) (((66089630126953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_db434661717ab909
  have hBridge10 : q11EdgeS002G033082E2AtanPositive.hi = N3.frac (18545130299722937721900167603271094752485290744418703251665638741703009119090898498948641732520549585701349372701838317086492558062023714670734963008933287204871647151) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e9f982691b8ebd47
  have hInt11 : 0 < ((66089630126953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt12 : (1206447789285 : Int) * ((66089630126953125 * 2 ^ 494 : Nat) : Int) ≤ (3709026059941513208202910746514255299354518882072083398047152616607544903630733988956792891963436207616688453870076505694950535421152901143299373919679352712472681693 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1707850373454218526822443794334647767832391426174840211771452463216545171093340855753666691434405644451722173501045692264543924293456937520670388868879146202345504768 rfl
  have hInt13 : (3709026059941513208202910746514255299354518882072083398047152616607544903630733988956792891963436207616688453870076505694950535421152901143299373919679352712472681693 : Int) * 1099511627776 < ((1206447789285 : Int)+1) * ((66089630126953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1672417978684816811220441956050765122611012500179573862518228432127802664847436604782852260789031755569777925353852416589433336871772408912546942331120853797654495231 rfl
  have hBridge14 : (rdn q11EdgeS002G033082E2AtanPositive.lo) = N3.frac (1206447789285) 1099511627776 := root129_rdn_cert (1206447789285 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((330448150634765625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt16 : ((1206447789287 : Int)-1) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) < (18545130299722937721900167603271094752485290744418703251665638741703009119090898498948641732520549585701349372701838317086492558062023714670734963008933287204871647151 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 8539251978770448178058952825773931637359132864842201423756088958159729463514109047878742485860847714463329529022617690765859608705578735123017828018937956146322866175 rfl
  have hInt17 : (18545130299722937721900167603271094752485290744418703251665638741703009119090898498948641732520549585701349372701838317086492558062023714670734963008933287204871647151 : Int) * 1099511627776 ≤ (1206447789287 : Int) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 8362089781924728512155475926153132814857886766929868947692315518562009716189778254803852275256339285644170965251872853504026697120567997043068827981062043853677133824 rfl
  have hBridge18 : (rup q11EdgeS002G033082E2AtanPositive.hi) = N3.frac (1206447789287) 1099511627776 := root129_rup_cert (1206447789287 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G033082E2AtanValue.lo = N3.frac (1206447789285) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G033082E2AtanValue.hi = N3.frac (1206447789287) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1206447789285 : Int) * 1099511627776 = (1206447789285 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G033082E2AtanPositive.lo) = q11EdgeS002G033082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1206447789287 : Int) * 1099511627776 = (1206447789287 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G033082E2AtanPositive.hi) = q11EdgeS002G033082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G033082E2 : EV := ⟨⟨((-540629206517 : Rat) / 1099511627776), ((-270314603255 : Rat) / 549755813888)⟩, ⟨((-915409702351 : Rat) / 1099511627776), ((-1830819404669 : Rat) / 2199023255552)⟩, ⟨((1206447789285 : Rat) / 1099511627776), ((1206447789287 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G033082E2AtU_exact : edge q11EdgeS002G033082E2U q11EdgeS002G033082Y = q11EdgeS002G033082E2 := by
  refine q11Edge082_exact q11EdgeS002G033082E2U q11EdgeS002G033082Y q11EdgeS002G033082E2LogArgument q11EdgeS002G033082E2AtanArgument q11EdgeS002G033082E2LogValue q11EdgeS002G033082E2AtanValue q11EdgeS002G033082E2
    q11EdgeS002G033082E2LogArgument_exact q11EdgeS002G033082E2AtanArgument_exact q11EdgeS002G033082E2LogValue_exact q11EdgeS002G033082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G033082E2U = N3.frac (7439088208034401) (19218764272370000) := rfl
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
  have hInt18 : (0 : Int) * 19218764272370000 ≤ (7439088208034401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7439088208034401 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G033082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15375011417896 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15375011417895 rfl
  have hInt22 : (0 : Int) * 15375011417896 ≤ (3049582265625 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3049582265625 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G033082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G033082E2LogValue.lo = N3.frac (-915409702351) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G033082E2LogValue.hi = N3.frac (-1830819404669) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-915409702351 : Int) * (1099511627776 : Int) = (-915409702351 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082E2LogValue.lo) = N3.frac (-915409702351) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-1830819404669 : Int) * (2199023255552 : Int) = (-1830819404669 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082E2LogValue.hi) = N3.frac (-1830819404669) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G033082E2AtanValue.lo = N3.frac (1206447789285) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G033082E2AtanValue.hi = N3.frac (1206447789287) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-915409702351 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-2014921330127 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082E2LogValue.lo) - (1 : Rat)) = N3.frac (-2014921330127) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (21131254788956770921349120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (7439088208034401 : Int) * (-2014921330127 : Int) * (21131254788956770921349120000 : Int) = (-14989177507064756151093698927 : Int) * 19218764272370000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G033082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082E2LogValue.lo) - (1 : Rat))) = N3.frac (-14989177507064756151093698927) (21131254788956770921349120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15375011417896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (16905003831165416737079296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (3049582265625 : Int) * (1206447789285 : Int) * (16905003831165416737079296 : Int) = (3679161782606022898828125 : Int) * 15375011417896 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G033082Y * q11EdgeS002G033082E2AtanValue.lo) = N3.frac (3679161782606022898828125) (16905003831165416737079296) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (21131254788956770921349120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (16905003831165416737079296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (21131254788956770921349120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-14989177507064756151093698927 : Int) * 16905003831165416737079296 + (3679161782606022898828125 : Int) * 21131254788956770921349120000) * (21131254788956770921349120000 : Int) = (-10390225278807227527558542677 : Int) * 21131254788956770921349120000 * 16905003831165416737079296 := rfl
  have hBridge57 : ((q11EdgeS002G033082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS002G033082Y * q11EdgeS002G033082E2AtanValue.lo)) = N3.frac (-10390225278807227527558542677) (21131254788956770921349120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-1830819404669 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4029842660221 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082E2LogValue.hi) - (1 : Rat)) = N3.frac (-4029842660221) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (42262509577913541842698240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (7439088208034401 : Int) * (-4029842660221 : Int) * (42262509577913541842698240000 : Int) = (-29978355013884022391322262621 : Int) * 19218764272370000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G033082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082E2LogValue.hi) - (1 : Rat))) = N3.frac (-29978355013884022391322262621) (42262509577913541842698240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15375011417896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1300384910089647441313792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (3049582265625 : Int) * (1206447789287 : Int) * (1300384910089647441313792 : Int) = (283012444816317081796875 : Int) * 15375011417896 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G033082Y * q11EdgeS002G033082E2AtanValue.hi) = N3.frac (283012444816317081796875) (1300384910089647441313792) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (42262509577913541842698240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1300384910089647441313792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (42262509577913541842698240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-29978355013884022391322262621 : Int) * 1300384910089647441313792 + (283012444816317081796875 : Int) * 42262509577913541842698240000) * (42262509577913541842698240000 : Int) = (-20780450557353717232923825121 : Int) * 42262509577913541842698240000 * 1300384910089647441313792 := rfl
  have hBridge77 : ((q11EdgeS002G033082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS002G033082Y * q11EdgeS002G033082E2AtanValue.hi)) = N3.frac (-20780450557353717232923825121) (42262509577913541842698240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (21131254788956770921349120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-540629206517 : Int) * 21131254788956770921349120000 ≤ (-10390225278807227527558542677 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1577182884024602813580443648 rfl
  have hInt80 : (-10390225278807227527558542677 : Int) * 1099511627776 < ((-540629206517 : Int)+1) * 21131254788956770921349120000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19554071904932168107768676351 rfl
  have hBridge81 : (rdn ((q11EdgeS002G033082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS002G033082Y * q11EdgeS002G033082E2AtanValue.lo))) = N3.frac (-540629206517) 1099511627776 := root129_rdn_cert (-540629206517 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (42262509577913541842698240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-540629206510 : Int)-1) * 42262509577913541842698240000 < (-20780450557353717232923825121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36263575603048771813170479103 rfl
  have hInt84 : (-20780450557353717232923825121 : Int) * 1099511627776 ≤ (-540629206510 : Int) * 42262509577913541842698240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5998933974864770029527760896 rfl
  have hBridge85 : (rup ((q11EdgeS002G033082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS002G033082Y * q11EdgeS002G033082E2AtanValue.hi))) = N3.frac (-540629206510) 1099511627776 := root129_rup_cert (-540629206510 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G033082E2.g.lo = N3.frac (-540629206517) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-540629206517 : Int) * 1099511627776 = (-540629206517 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G033082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS002G033082Y * q11EdgeS002G033082E2AtanValue.lo))) = q11EdgeS002G033082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G033082E2.g.hi = N3.frac (-270314603255) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-540629206510 : Int) * 549755813888 = (-270314603255 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G033082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS002G033082Y * q11EdgeS002G033082E2AtanValue.hi))) = q11EdgeS002G033082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G033082E2.l.lo = N3.frac (-915409702351) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-915409702351 : Int) * 1099511627776 = (-915409702351 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082E2LogValue.lo) = q11EdgeS002G033082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G033082E2.l.hi = N3.frac (-1830819404669) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-1830819404669 : Int) * 2199023255552 = (-1830819404669 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082E2LogValue.hi) = q11EdgeS002G033082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G033082E2.a.lo = N3.frac (1206447789285) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1206447789285 : Int) * 1099511627776 = (1206447789285 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G033082E2AtanValue.lo = q11EdgeS002G033082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G033082E2.a.hi = N3.frac (1206447789287) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1206447789287 : Int) * 1099511627776 = (1206447789287 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G033082E2AtanValue.hi = q11EdgeS002G033082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G033082E2_exact : edge (q11EdgeS002G033082X - 2) q11EdgeS002G033082Y = q11EdgeS002G033082E2 := by
  rw [q11EdgeS002G033082E2U_exact]
  exact q11EdgeS002G033082E2AtU_exact

end Li2Lean.P0.Q11Data
end
