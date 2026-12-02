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
def q11EdgeS002G033082P07U : Rat := ((24255506946358151 : Rat) / 19218764272370000)
def q11EdgeS002G033082P07LogArgument : Rat := ((602860792216726183891062940701301 : Rat) / 369360900156925575545416900000000)
def q11EdgeS002G033082P07AtanArgument : Rat := ((24255506946358151 : Rat) / 3811977832031250)
theorem q11EdgeS002G033082P07U_exact : q11EdgeS002G033082X - pinnedEdge 7 = q11EdgeS002G033082P07U := by
  have hBridge1 : q11EdgeS002G033082X = N3.frac (45876616752774401) (19218764272370000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((45876616752774401 : Int) * 32 - (36 : Int) * 19218764272370000) * (19218764272370000 : Int) = (24255506946358151 : Int) * 19218764272370000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G033082X - pinnedEdge 7) = N3.frac (24255506946358151) (19218764272370000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G033082P07U = N3.frac (24255506946358151) (19218764272370000) := rfl
  have hInt9 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (24255506946358151 : Int) * 19218764272370000 = (24255506946358151 : Int) * 19218764272370000 := rfl
  have hBridge12 : (q11EdgeS002G033082X - pinnedEdge 7) = q11EdgeS002G033082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G033082P07LogArgument_exact : q11EdgeS002G033082P07U ^ 2 + q11EdgeS002G033082Y ^ 2 = q11EdgeS002G033082P07LogArgument := by
  have hBridge1 : q11EdgeS002G033082P07U = N3.frac (24255506946358151) (19218764272370000) := rfl
  have hInt2 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (369360900156925575545416900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24255506946358151 : Int) * (24255506946358151 : Int) * (369360900156925575545416900000000 : Int) = (588329617224828515052561964138801 : Int) * 19218764272370000 * 19218764272370000 := rfl
  have hBridge6 : (q11EdgeS002G033082P07U * q11EdgeS002G033082P07U) = N3.frac (588329617224828515052561964138801) (369360900156925575545416900000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P07U ^ 2) = (q11EdgeS002G033082P07U * q11EdgeS002G033082P07U) := pow_two q11EdgeS002G033082P07U
  have hBridge8 : (q11EdgeS002G033082P07U ^ 2) = N3.frac (588329617224828515052561964138801) (369360900156925575545416900000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((588329617224828515052561964138801 : Int) * 236390976100432368349066816 + (9299951994814508056640625 : Int) * 369360900156925575545416900000000) * (369360900156925575545416900000000 : Int) = (602860792216726183891062940701301 : Int) * 369360900156925575545416900000000 * 236390976100432368349066816 := rfl
  have hBridge21 : ((q11EdgeS002G033082P07U ^ 2) + (q11EdgeS002G033082Y ^ 2)) = N3.frac (602860792216726183891062940701301) (369360900156925575545416900000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G033082P07LogArgument = N3.frac (602860792216726183891062940701301) (369360900156925575545416900000000) := rfl
  have hInt23 : (369360900156925575545416900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (369360900156925575545416900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (602860792216726183891062940701301 : Int) * 369360900156925575545416900000000 = (602860792216726183891062940701301 : Int) * 369360900156925575545416900000000 := rfl
  have hBridge26 : ((q11EdgeS002G033082P07U ^ 2) + (q11EdgeS002G033082Y ^ 2)) = q11EdgeS002G033082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G033082P07AtanArgument_exact : q11EdgeS002G033082P07U / q11EdgeS002G033082Y = q11EdgeS002G033082P07AtanArgument := by
  have hBridge1 : q11EdgeS002G033082P07U = N3.frac (24255506946358151) (19218764272370000) := rfl
  have hBridge2 : q11EdgeS002G033082Y = N3.frac (3049582265625) (15375011417896) := rfl
  have hInt3 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15375011417896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3811977832031250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3049582265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24255506946358151 : Int) * 15375011417896 * (3811977832031250 : Int) = (24255506946358151 : Int) * 19218764272370000 * (3049582265625 : Int) := rfl
  have hBridge8 : (q11EdgeS002G033082P07U / q11EdgeS002G033082Y) = N3.frac (24255506946358151) (3811977832031250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G033082P07AtanArgument = N3.frac (24255506946358151) (3811977832031250) := rfl
  have hInt10 : (3811977832031250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3811977832031250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24255506946358151 : Int) * 3811977832031250 = (24255506946358151 : Int) * 3811977832031250 := rfl
  have hBridge13 : (q11EdgeS002G033082P07U / q11EdgeS002G033082Y) = q11EdgeS002G033082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G033082P07LogK : Int := 1
def q11EdgeS002G033082P07LogDown : Rat := ((897296452725 : Rat) / 1099511627776)
def q11EdgeS002G033082P07LogUp : Rat := ((448648226363 : Rat) / 549755813888)
def q11EdgeS002G033082P07LogY : Rat := ((-202215175051 : Rat) / 1996808080501)
theorem q11EdgeS002G033082P07LogK_exact : logRed q11EdgeS002G033082P07LogArgument = q11EdgeS002G033082P07LogK := by
  have hBridge1 : q11EdgeS002G033082P07LogArgument = N3.frac (602860792216726183891062940701301) (369360900156925575545416900000000) := rfl
  have hInt2 : (369360900156925575545416900000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-130534472135106003393650516011299 : Int) * 602860792216726183891062940701301 + (213054806963943465635891963433307 : Int) * 369360900156925575545416900000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G033082P07LogArgument.num = (602860792216726183891062940701301 : Int) ∧ q11EdgeS002G033082P07LogArgument.den = (369360900156925575545416900000000 : Nat) := N3.canonical hInt2 (-130534472135106003393650516011299) (213054806963943465635891963433307) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 108 ≤ 602860792216726183891062940701301 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (602860792216726183891062940701301 : Nat) < 2 ^ (108 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 602860792216726183891062940701301 = 108 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 108 ≤ 369360900156925575545416900000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (369360900156925575545416900000000 : Nat) < 2 ^ (108 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 369360900156925575545416900000000 = 108 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (369360900156925575545416900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (369360900156925575545416900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (602860792216726183891062940701301 : Int) * 1 * (369360900156925575545416900000000 : Int) = (602860792216726183891062940701301 : Int) * 369360900156925575545416900000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS002G033082P07LogArgument / pow2z (0 : Int)) = N3.frac (602860792216726183891062940701301) (369360900156925575545416900000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (369360900156925575545416900000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 369360900156925575545416899999999 rfl
  have hInt41 : (4 : Int) * 369360900156925575545416900000000 < (602860792216726183891062940701301 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 331138776022476249491521222103902 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G033082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (108 : Int) - 108 = 0 := rfl
  have he : (Nat.log2 q11EdgeS002G033082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G033082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 602860792216726183891062940701301 : Int) - (Nat.log2 369360900156925575545416900000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G033082P07LogArgument (0) he hBridge42
theorem q11EdgeS002G033082P07LogDown_exact : rdn (q11EdgeS002G033082P07LogArgument / pow2z q11EdgeS002G033082P07LogK) = q11EdgeS002G033082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G033082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G033082P07LogK]
  have hBridge8 : pow2z q11EdgeS002G033082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082P07LogArgument = N3.frac (602860792216726183891062940701301) (369360900156925575545416900000000) := rfl
  have hInt10 : (369360900156925575545416900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (738721800313851151090833800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (602860792216726183891062940701301 : Int) * 1 * (738721800313851151090833800000000 : Int) = (602860792216726183891062940701301 : Int) * 369360900156925575545416900000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G033082P07LogArgument / pow2z q11EdgeS002G033082P07LogK) = N3.frac (602860792216726183891062940701301) (738721800313851151090833800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (738721800313851151090833800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (897296452725 : Int) * 738721800313851151090833800000000 ≤ (602860792216726183891062940701301 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 297088266280140386824720510936576 rfl
  have hInt18 : (602860792216726183891062940701301 : Int) * 1099511627776 < ((897296452725 : Int)+1) * 738721800313851151090833800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 441633534033710764266113289063423 rfl
  have hBridge19 : (rdn (q11EdgeS002G033082P07LogArgument / pow2z q11EdgeS002G033082P07LogK)) = N3.frac (897296452725) 1099511627776 := root129_rdn_cert (897296452725 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G033082P07LogDown = N3.frac (897296452725) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (897296452725 : Int) * 1099511627776 = (897296452725 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G033082P07LogArgument / pow2z q11EdgeS002G033082P07LogK)) = q11EdgeS002G033082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G033082P07LogUp_exact : rup (q11EdgeS002G033082P07LogArgument / pow2z q11EdgeS002G033082P07LogK) = q11EdgeS002G033082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G033082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G033082P07LogK]
  have hBridge8 : pow2z q11EdgeS002G033082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082P07LogArgument = N3.frac (602860792216726183891062940701301) (369360900156925575545416900000000) := rfl
  have hInt10 : (369360900156925575545416900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (738721800313851151090833800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (602860792216726183891062940701301 : Int) * 1 * (738721800313851151090833800000000 : Int) = (602860792216726183891062940701301 : Int) * 369360900156925575545416900000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G033082P07LogArgument / pow2z q11EdgeS002G033082P07LogK) = N3.frac (602860792216726183891062940701301) (738721800313851151090833800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (738721800313851151090833800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((897296452726 : Int)-1) * 738721800313851151090833800000000 < (602860792216726183891062940701301 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 297088266280140386824720510936575 rfl
  have hInt18 : (602860792216726183891062940701301 : Int) * 1099511627776 ≤ (897296452726 : Int) * 738721800313851151090833800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 441633534033710764266113289063424 rfl
  have hBridge19 : (rup (q11EdgeS002G033082P07LogArgument / pow2z q11EdgeS002G033082P07LogK)) = N3.frac (897296452726) 1099511627776 := root129_rup_cert (897296452726 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G033082P07LogUp = N3.frac (448648226363) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (897296452726 : Int) * 549755813888 = (448648226363 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G033082P07LogArgument / pow2z q11EdgeS002G033082P07LogK)) = q11EdgeS002G033082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G033082P07LogY_exact : logCoordinate q11EdgeS002G033082P07LogDown = q11EdgeS002G033082P07LogY := by
  have hBridge1 : q11EdgeS002G033082P07LogDown = N3.frac (897296452725) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((897296452725 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-202215175051 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G033082P07LogDown - (1 : Rat)) = N3.frac (-202215175051) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((897296452725 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1996808080501 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G033082P07LogDown + (1 : Rat)) = N3.frac (1996808080501) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1996808080501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1996808080501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-202215175051 : Int) * 1099511627776 * (1996808080501 : Int) = (-202215175051 : Int) * 1099511627776 * (1996808080501 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G033082P07LogDown - (1 : Rat)) / (q11EdgeS002G033082P07LogDown + (1 : Rat))) = N3.frac (-202215175051) (1996808080501) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G033082P07LogDown = ((q11EdgeS002G033082P07LogDown - (1 : Rat)) / (q11EdgeS002G033082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G033082P07LogDown = N3.frac (-202215175051) (1996808080501) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G033082P07LogY = N3.frac (-202215175051) (1996808080501) := rfl
  have hInt23 : (1996808080501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1996808080501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-202215175051 : Int) * 1996808080501 = (-202215175051 : Int) * 1996808080501 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G033082P07LogDown = q11EdgeS002G033082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G033082P07LogH0 : Rat := ((3503948883890261061125782451332368343254307626049294422811401910039585536062905052563130322719478255920411288084939717867092108 : Rat) / 3491937754896350725626682359334664669100217558037246485177377459070428092458856575570917361080262410411433587364354332970578465)
def q11EdgeS002G033082P07LogH1 : Rat := ((293735436738753740012882662181363002427649373238644652311427288483519319414348841289578982269987171843 : Rat) / 875777619702958146728502938768162594985433389910307119420133562854992293592155174873281898023846463465)
def q11EdgeS002G033082P07LogH2 : Rat := ((44253369233735146073673263817358796794520341156118857575832308237754028641888 : Rat) / 219644934419899252632476989768097355378425587795523192895043553081850987348465)
def q11EdgeS002G033082P07LogH3 : Rat := ((1586571773961021549017443860263830104442340999183039 : Rat) / 11017385265607715832255648581083415533105179878646693)
def q11EdgeS002G033082P07LogH4 : Rat := ((44227686407083128216194420 : Rat) / 394737008525054721544689099)
def q11EdgeS002G033082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G033082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G033082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G033082P07LogP1 : Rat := ((40890977020906572852601 : Rat) / 3987242510354088096411001)
def q11EdgeS002G033082P07LogP2 : Rat := ((1672072001724309379766148550795113114472465201 : Rat) / 15898102836374770320715221617724986339257113822001)
def q11EdgeS002G033082P07LogP3 : Rat := ((68372657799809990307745504709650531414183651799718449254539274837801 : Rat) / 63389591463174387484120343367416264178477803115591109060618630038052233001)
def q11EdgeS002G033082P07LogP4 : Rat := ((2795824778950338869461929916399692656357934170319940786781171680149320650670715194155970401 : Rat) / 252749673795947517093363041491533216446012522340636975301625847865798641729337712806141961911644001)
def q11EdgeS002G033082P07LogP5 : Rat := ((114324006790539505277606124943754064716476253876379548360115931849566276018017748179107411660589996670949891863001 : Rat) / 1007774243837330656746517275421259644761967549217098552720743855431580979064605072314839065246828978473718207031559692055001)
def q11EdgeS002G033082P07LogP6 : Rat := ((4674820334609917904665636269685598931947792055762526674553066944967507021571669455598290899565045473172811213434127016251593294858515601 : Rat) / 4018240305868151183118328342970215207280912615729747166240508201071114609974059593168387509785255572156424766518111538714224685370789696362393466001)
theorem q11EdgeS002G033082P07LogH6_exact : hsum (q11EdgeS002G033082P07LogY ^ 2) 6 0 = q11EdgeS002G033082P07LogH6 := by
  have hBridge1 : q11EdgeS002G033082P07LogY = N3.frac (-202215175051) (1996808080501) := rfl
  have hInt2 : (1996808080501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1996808080501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3987242510354088096411001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-202215175051 : Int) * (-202215175051 : Int) * (3987242510354088096411001 : Int) = (40890977020906572852601 : Int) * 1996808080501 * 1996808080501 := rfl
  have hBridge6 : (q11EdgeS002G033082P07LogY * q11EdgeS002G033082P07LogY) = N3.frac (40890977020906572852601) (3987242510354088096411001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P07LogY ^ 2) = (q11EdgeS002G033082P07LogY * q11EdgeS002G033082P07LogY) := pow_two q11EdgeS002G033082P07LogY
  have hBridge8 : (q11EdgeS002G033082P07LogY ^ 2) = N3.frac (40890977020906572852601) (3987242510354088096411001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G033082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G033082P07LogH5_exact : hsum (q11EdgeS002G033082P07LogY ^ 2) 5 1 = q11EdgeS002G033082P07LogH5 := by
  have hBridge1 : q11EdgeS002G033082P07LogY = N3.frac (-202215175051) (1996808080501) := rfl
  have hInt2 : (1996808080501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1996808080501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3987242510354088096411001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-202215175051 : Int) * (-202215175051 : Int) * (3987242510354088096411001 : Int) = (40890977020906572852601 : Int) * 1996808080501 * 1996808080501 := rfl
  have hBridge6 : (q11EdgeS002G033082P07LogY * q11EdgeS002G033082P07LogY) = N3.frac (40890977020906572852601) (3987242510354088096411001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P07LogY ^ 2) = (q11EdgeS002G033082P07LogY * q11EdgeS002G033082P07LogY) := pow_two q11EdgeS002G033082P07LogY
  have hBridge8 : (q11EdgeS002G033082P07LogY ^ 2) = N3.frac (40890977020906572852601) (3987242510354088096411001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G033082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3987242510354088096411001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40890977020906572852601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3987242510354088096411001 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G033082P07LogY ^ 2) * q11EdgeS002G033082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G033082P07LogY ^ 2) * q11EdgeS002G033082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G033082P07LogY ^ 2) * q11EdgeS002G033082P07LogH6)) = q11EdgeS002G033082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G033082P07LogY ^ 2) 5 0 q11EdgeS002G033082P07LogH6 q11EdgeS002G033082P07LogH5 q11EdgeS002G033082P07LogH6_exact hBridge32
theorem q11EdgeS002G033082P07LogH4_exact : hsum (q11EdgeS002G033082P07LogY ^ 2) 4 2 = q11EdgeS002G033082P07LogH4 := by
  have hBridge1 : q11EdgeS002G033082P07LogY = N3.frac (-202215175051) (1996808080501) := rfl
  have hInt2 : (1996808080501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1996808080501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3987242510354088096411001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-202215175051 : Int) * (-202215175051 : Int) * (3987242510354088096411001 : Int) = (40890977020906572852601 : Int) * 1996808080501 * 1996808080501 := rfl
  have hBridge6 : (q11EdgeS002G033082P07LogY * q11EdgeS002G033082P07LogY) = N3.frac (40890977020906572852601) (3987242510354088096411001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P07LogY ^ 2) = (q11EdgeS002G033082P07LogY * q11EdgeS002G033082P07LogY) := pow_two q11EdgeS002G033082P07LogY
  have hBridge8 : (q11EdgeS002G033082P07LogY ^ 2) = N3.frac (40890977020906572852601) (3987242510354088096411001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082P07LogH4 = N3.frac (44227686407083128216194420) (394737008525054721544689099) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G033082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3987242510354088096411001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (43859667613894969060521011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40890977020906572852601 : Int) * (1 : Int) * (43859667613894969060521011 : Int) = (40890977020906572852601 : Int) * 3987242510354088096411001 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G033082P07LogY ^ 2) * q11EdgeS002G033082P07LogH5) = N3.frac (40890977020906572852601) (43859667613894969060521011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (43859667613894969060521011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (394737008525054721544689099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 43859667613894969060521011 + (40890977020906572852601 : Int) * 9) * (394737008525054721544689099 : Int) = (44227686407083128216194420 : Int) * 9 * 43859667613894969060521011 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G033082P07LogY ^ 2) * q11EdgeS002G033082P07LogH5)) = N3.frac (44227686407083128216194420) (394737008525054721544689099) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (394737008525054721544689099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (394737008525054721544689099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (44227686407083128216194420 : Int) * 394737008525054721544689099 = (44227686407083128216194420 : Int) * 394737008525054721544689099 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G033082P07LogY ^ 2) * q11EdgeS002G033082P07LogH5)) = q11EdgeS002G033082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G033082P07LogY ^ 2) 4 1 q11EdgeS002G033082P07LogH5 q11EdgeS002G033082P07LogH4 q11EdgeS002G033082P07LogH5_exact hBridge32
theorem q11EdgeS002G033082P07LogH3_exact : hsum (q11EdgeS002G033082P07LogY ^ 2) 3 3 = q11EdgeS002G033082P07LogH3 := by
  have hBridge1 : q11EdgeS002G033082P07LogY = N3.frac (-202215175051) (1996808080501) := rfl
  have hInt2 : (1996808080501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1996808080501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3987242510354088096411001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-202215175051 : Int) * (-202215175051 : Int) * (3987242510354088096411001 : Int) = (40890977020906572852601 : Int) * 1996808080501 * 1996808080501 := rfl
  have hBridge6 : (q11EdgeS002G033082P07LogY * q11EdgeS002G033082P07LogY) = N3.frac (40890977020906572852601) (3987242510354088096411001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P07LogY ^ 2) = (q11EdgeS002G033082P07LogY * q11EdgeS002G033082P07LogY) := pow_two q11EdgeS002G033082P07LogY
  have hBridge8 : (q11EdgeS002G033082P07LogY ^ 2) = N3.frac (40890977020906572852601) (3987242510354088096411001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082P07LogH3 = N3.frac (1586571773961021549017443860263830104442340999183039) (11017385265607715832255648581083415533105179878646693) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G033082P07LogH4 = N3.frac (44227686407083128216194420) (394737008525054721544689099) := rfl
  have hInt19 : (3987242510354088096411001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (394737008525054721544689099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1573912180801102261750806940154773647586454268378099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40890977020906572852601 : Int) * (44227686407083128216194420 : Int) * (1573912180801102261750806940154773647586454268378099 : Int) = (1808513308559898180948131444150922407983818686420 : Int) * 3987242510354088096411001 * 394737008525054721544689099 := rfl
  have hBridge23 : ((q11EdgeS002G033082P07LogY ^ 2) * q11EdgeS002G033082P07LogH4) = N3.frac (1808513308559898180948131444150922407983818686420) (1573912180801102261750806940154773647586454268378099) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1573912180801102261750806940154773647586454268378099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11017385265607715832255648581083415533105179878646693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1573912180801102261750806940154773647586454268378099 + (1808513308559898180948131444150922407983818686420 : Int) * 7) * (11017385265607715832255648581083415533105179878646693 : Int) = (1586571773961021549017443860263830104442340999183039 : Int) * 7 * 1573912180801102261750806940154773647586454268378099 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G033082P07LogY ^ 2) * q11EdgeS002G033082P07LogH4)) = N3.frac (1586571773961021549017443860263830104442340999183039) (11017385265607715832255648581083415533105179878646693) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11017385265607715832255648581083415533105179878646693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11017385265607715832255648581083415533105179878646693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1586571773961021549017443860263830104442340999183039 : Int) * 11017385265607715832255648581083415533105179878646693 = (1586571773961021549017443860263830104442340999183039 : Int) * 11017385265607715832255648581083415533105179878646693 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G033082P07LogY ^ 2) * q11EdgeS002G033082P07LogH4)) = q11EdgeS002G033082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G033082P07LogY ^ 2) 3 2 q11EdgeS002G033082P07LogH4 q11EdgeS002G033082P07LogH3 q11EdgeS002G033082P07LogH4_exact hBridge32
theorem q11EdgeS002G033082P07LogH2_exact : hsum (q11EdgeS002G033082P07LogY ^ 2) 2 4 = q11EdgeS002G033082P07LogH2 := by
  have hBridge1 : q11EdgeS002G033082P07LogY = N3.frac (-202215175051) (1996808080501) := rfl
  have hInt2 : (1996808080501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1996808080501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3987242510354088096411001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-202215175051 : Int) * (-202215175051 : Int) * (3987242510354088096411001 : Int) = (40890977020906572852601 : Int) * 1996808080501 * 1996808080501 := rfl
  have hBridge6 : (q11EdgeS002G033082P07LogY * q11EdgeS002G033082P07LogY) = N3.frac (40890977020906572852601) (3987242510354088096411001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P07LogY ^ 2) = (q11EdgeS002G033082P07LogY * q11EdgeS002G033082P07LogY) := pow_two q11EdgeS002G033082P07LogY
  have hBridge8 : (q11EdgeS002G033082P07LogY ^ 2) = N3.frac (40890977020906572852601) (3987242510354088096411001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082P07LogH2 = N3.frac (44253369233735146073673263817358796794520341156118857575832308237754028641888) (219644934419899252632476989768097355378425587795523192895043553081850987348465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G033082P07LogH3 = N3.frac (1586571773961021549017443860263830104442340999183039) (11017385265607715832255648581083415533105179878646693) := rfl
  have hInt19 : (3987242510354088096411001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11017385265607715832255648581083415533105179878646693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (43928986883979850526495397953619471075685117559104638579008710616370197469693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40890977020906572852601 : Int) * (1586571773961021549017443860263830104442340999183039 : Int) * (43928986883979850526495397953619471075685117559104638579008710616370197469693 : Int) = (64876469951059109435573172747865143767044719402843799364719524276766234439 : Int) * 3987242510354088096411001 * 11017385265607715832255648581083415533105179878646693 := rfl
  have hBridge23 : ((q11EdgeS002G033082P07LogY ^ 2) * q11EdgeS002G033082P07LogH3) = N3.frac (64876469951059109435573172747865143767044719402843799364719524276766234439) (43928986883979850526495397953619471075685117559104638579008710616370197469693) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (43928986883979850526495397953619471075685117559104638579008710616370197469693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (219644934419899252632476989768097355378425587795523192895043553081850987348465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 43928986883979850526495397953619471075685117559104638579008710616370197469693 + (64876469951059109435573172747865143767044719402843799364719524276766234439 : Int) * 5) * (219644934419899252632476989768097355378425587795523192895043553081850987348465 : Int) = (44253369233735146073673263817358796794520341156118857575832308237754028641888 : Int) * 5 * 43928986883979850526495397953619471075685117559104638579008710616370197469693 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G033082P07LogY ^ 2) * q11EdgeS002G033082P07LogH3)) = N3.frac (44253369233735146073673263817358796794520341156118857575832308237754028641888) (219644934419899252632476989768097355378425587795523192895043553081850987348465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (219644934419899252632476989768097355378425587795523192895043553081850987348465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (219644934419899252632476989768097355378425587795523192895043553081850987348465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (44253369233735146073673263817358796794520341156118857575832308237754028641888 : Int) * 219644934419899252632476989768097355378425587795523192895043553081850987348465 = (44253369233735146073673263817358796794520341156118857575832308237754028641888 : Int) * 219644934419899252632476989768097355378425587795523192895043553081850987348465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G033082P07LogY ^ 2) * q11EdgeS002G033082P07LogH3)) = q11EdgeS002G033082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G033082P07LogY ^ 2) 2 3 q11EdgeS002G033082P07LogH3 q11EdgeS002G033082P07LogH2 q11EdgeS002G033082P07LogH3_exact hBridge32
theorem q11EdgeS002G033082P07LogH1_exact : hsum (q11EdgeS002G033082P07LogY ^ 2) 1 5 = q11EdgeS002G033082P07LogH1 := by
  have hBridge1 : q11EdgeS002G033082P07LogY = N3.frac (-202215175051) (1996808080501) := rfl
  have hInt2 : (1996808080501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1996808080501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3987242510354088096411001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-202215175051 : Int) * (-202215175051 : Int) * (3987242510354088096411001 : Int) = (40890977020906572852601 : Int) * 1996808080501 * 1996808080501 := rfl
  have hBridge6 : (q11EdgeS002G033082P07LogY * q11EdgeS002G033082P07LogY) = N3.frac (40890977020906572852601) (3987242510354088096411001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P07LogY ^ 2) = (q11EdgeS002G033082P07LogY * q11EdgeS002G033082P07LogY) := pow_two q11EdgeS002G033082P07LogY
  have hBridge8 : (q11EdgeS002G033082P07LogY ^ 2) = N3.frac (40890977020906572852601) (3987242510354088096411001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082P07LogH1 = N3.frac (293735436738753740012882662181363002427649373238644652311427288483519319414348841289578982269987171843) (875777619702958146728502938768162594985433389910307119420133562854992293592155174873281898023846463465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G033082P07LogH2 = N3.frac (44253369233735146073673263817358796794520341156118857575832308237754028641888) (219644934419899252632476989768097355378425587795523192895043553081850987348465) := rfl
  have hInt19 : (3987242510354088096411001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (219644934419899252632476989768097355378425587795523192895043553081850987348465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (875777619702958146728502938768162594985433389910307119420133562854992293592155174873281898023846463465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40890977020906572852601 : Int) * (44253369233735146073673263817358796794520341156118857575832308237754028641888 : Int) * (875777619702958146728502938768162594985433389910307119420133562854992293592155174873281898023846463465 : Int) = (1809563504434357770048349258642137432504909935208945838049434198521888216963782998485016262038350688 : Int) * 3987242510354088096411001 * 219644934419899252632476989768097355378425587795523192895043553081850987348465 := rfl
  have hBridge23 : ((q11EdgeS002G033082P07LogY ^ 2) * q11EdgeS002G033082P07LogH2) = N3.frac (1809563504434357770048349258642137432504909935208945838049434198521888216963782998485016262038350688) (875777619702958146728502938768162594985433389910307119420133562854992293592155174873281898023846463465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (875777619702958146728502938768162594985433389910307119420133562854992293592155174873281898023846463465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (875777619702958146728502938768162594985433389910307119420133562854992293592155174873281898023846463465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 875777619702958146728502938768162594985433389910307119420133562854992293592155174873281898023846463465 + (1809563504434357770048349258642137432504909935208945838049434198521888216963782998485016262038350688 : Int) * 3) * (875777619702958146728502938768162594985433389910307119420133562854992293592155174873281898023846463465 : Int) = (293735436738753740012882662181363002427649373238644652311427288483519319414348841289578982269987171843 : Int) * 3 * 875777619702958146728502938768162594985433389910307119420133562854992293592155174873281898023846463465 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G033082P07LogY ^ 2) * q11EdgeS002G033082P07LogH2)) = N3.frac (293735436738753740012882662181363002427649373238644652311427288483519319414348841289578982269987171843) (875777619702958146728502938768162594985433389910307119420133562854992293592155174873281898023846463465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (875777619702958146728502938768162594985433389910307119420133562854992293592155174873281898023846463465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (875777619702958146728502938768162594985433389910307119420133562854992293592155174873281898023846463465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (293735436738753740012882662181363002427649373238644652311427288483519319414348841289578982269987171843 : Int) * 875777619702958146728502938768162594985433389910307119420133562854992293592155174873281898023846463465 = (293735436738753740012882662181363002427649373238644652311427288483519319414348841289578982269987171843 : Int) * 875777619702958146728502938768162594985433389910307119420133562854992293592155174873281898023846463465 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G033082P07LogY ^ 2) * q11EdgeS002G033082P07LogH2)) = q11EdgeS002G033082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G033082P07LogY ^ 2) 1 4 q11EdgeS002G033082P07LogH2 q11EdgeS002G033082P07LogH1 q11EdgeS002G033082P07LogH2_exact hBridge32
theorem q11EdgeS002G033082P07LogH0_exact : hsum (q11EdgeS002G033082P07LogY ^ 2) 0 6 = q11EdgeS002G033082P07LogH0 := by
  have hBridge1 : q11EdgeS002G033082P07LogY = N3.frac (-202215175051) (1996808080501) := rfl
  have hInt2 : (1996808080501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1996808080501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3987242510354088096411001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-202215175051 : Int) * (-202215175051 : Int) * (3987242510354088096411001 : Int) = (40890977020906572852601 : Int) * 1996808080501 * 1996808080501 := rfl
  have hBridge6 : (q11EdgeS002G033082P07LogY * q11EdgeS002G033082P07LogY) = N3.frac (40890977020906572852601) (3987242510354088096411001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P07LogY ^ 2) = (q11EdgeS002G033082P07LogY * q11EdgeS002G033082P07LogY) := pow_two q11EdgeS002G033082P07LogY
  have hBridge8 : (q11EdgeS002G033082P07LogY ^ 2) = N3.frac (40890977020906572852601) (3987242510354088096411001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082P07LogH0 = N3.frac (3503948883890261061125782451332368343254307626049294422811401910039585536062905052563130322719478255920411288084939717867092108) (3491937754896350725626682359334664669100217558037246485177377459070428092458856575570917361080262410411433587364354332970578465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G033082P07LogH1 = N3.frac (293735436738753740012882662181363002427649373238644652311427288483519319414348841289578982269987171843) (875777619702958146728502938768162594985433389910307119420133562854992293592155174873281898023846463465) := rfl
  have hInt19 : (3987242510354088096411001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (875777619702958146728502938768162594985433389910307119420133562854992293592155174873281898023846463465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3491937754896350725626682359334664669100217558037246485177377459070428092458856575570917361080262410411433587364354332970578465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40890977020906572852601 : Int) * (293735436738753740012882662181363002427649373238644652311427288483519319414348841289578982269987171843 : Int) * (3491937754896350725626682359334664669100217558037246485177377459070428092458856575570917361080262410411433587364354332970578465 : Int) = (12011128993910335499100091997703674154090068012047937634024450969157443604048476992212961639215845508977700720585384896513643 : Int) * 3987242510354088096411001 * 875777619702958146728502938768162594985433389910307119420133562854992293592155174873281898023846463465 := rfl
  have hBridge23 : ((q11EdgeS002G033082P07LogY ^ 2) * q11EdgeS002G033082P07LogH1) = N3.frac (12011128993910335499100091997703674154090068012047937634024450969157443604048476992212961639215845508977700720585384896513643) (3491937754896350725626682359334664669100217558037246485177377459070428092458856575570917361080262410411433587364354332970578465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3491937754896350725626682359334664669100217558037246485177377459070428092458856575570917361080262410411433587364354332970578465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3491937754896350725626682359334664669100217558037246485177377459070428092458856575570917361080262410411433587364354332970578465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3491937754896350725626682359334664669100217558037246485177377459070428092458856575570917361080262410411433587364354332970578465 + (12011128993910335499100091997703674154090068012047937634024450969157443604048476992212961639215845508977700720585384896513643 : Int) * 1) * (3491937754896350725626682359334664669100217558037246485177377459070428092458856575570917361080262410411433587364354332970578465 : Int) = (3503948883890261061125782451332368343254307626049294422811401910039585536062905052563130322719478255920411288084939717867092108 : Int) * 1 * 3491937754896350725626682359334664669100217558037246485177377459070428092458856575570917361080262410411433587364354332970578465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G033082P07LogY ^ 2) * q11EdgeS002G033082P07LogH1)) = N3.frac (3503948883890261061125782451332368343254307626049294422811401910039585536062905052563130322719478255920411288084939717867092108) (3491937754896350725626682359334664669100217558037246485177377459070428092458856575570917361080262410411433587364354332970578465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3491937754896350725626682359334664669100217558037246485177377459070428092458856575570917361080262410411433587364354332970578465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3491937754896350725626682359334664669100217558037246485177377459070428092458856575570917361080262410411433587364354332970578465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3503948883890261061125782451332368343254307626049294422811401910039585536062905052563130322719478255920411288084939717867092108 : Int) * 3491937754896350725626682359334664669100217558037246485177377459070428092458856575570917361080262410411433587364354332970578465 = (3503948883890261061125782451332368343254307626049294422811401910039585536062905052563130322719478255920411288084939717867092108 : Int) * 3491937754896350725626682359334664669100217558037246485177377459070428092458856575570917361080262410411433587364354332970578465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G033082P07LogY ^ 2) * q11EdgeS002G033082P07LogH1)) = q11EdgeS002G033082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G033082P07LogY ^ 2) 0 5 q11EdgeS002G033082P07LogH1 q11EdgeS002G033082P07LogH0 q11EdgeS002G033082P07LogH1_exact hBridge32
theorem q11EdgeS002G033082P07LogP0_exact : (q11EdgeS002G033082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G033082P07LogP0 := by
  have hBridge1 : q11EdgeS002G033082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G033082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G033082P07LogP1_exact : (q11EdgeS002G033082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G033082P07LogP1 := by
  have hBridge1 : q11EdgeS002G033082P07LogP1 = N3.frac (40890977020906572852601) (3987242510354088096411001) := rfl
  have hBridge2 : q11EdgeS002G033082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G033082P07LogY = N3.frac (-202215175051) (1996808080501) := rfl
  have hInt4 : (1996808080501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1996808080501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3987242510354088096411001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-202215175051 : Int) * (-202215175051 : Int) * (3987242510354088096411001 : Int) = (40890977020906572852601 : Int) * 1996808080501 * 1996808080501 := rfl
  have hBridge8 : (q11EdgeS002G033082P07LogY * q11EdgeS002G033082P07LogY) = N3.frac (40890977020906572852601) (3987242510354088096411001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082P07LogY ^ 2) = (q11EdgeS002G033082P07LogY * q11EdgeS002G033082P07LogY) := pow_two q11EdgeS002G033082P07LogY
  have hBridge10 : (q11EdgeS002G033082P07LogY ^ 2) = N3.frac (40890977020906572852601) (3987242510354088096411001) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3987242510354088096411001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3987242510354088096411001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (40890977020906572852601 : Int) * (3987242510354088096411001 : Int) = (40890977020906572852601 : Int) * 1 * 3987242510354088096411001 := rfl
  have hBridge15 : (q11EdgeS002G033082P07LogP0 * (q11EdgeS002G033082P07LogY ^ 2)) = N3.frac (40890977020906572852601) (3987242510354088096411001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3987242510354088096411001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3987242510354088096411001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (40890977020906572852601 : Int) * 3987242510354088096411001 = (40890977020906572852601 : Int) * 3987242510354088096411001 := rfl
  have hBridge19 : (q11EdgeS002G033082P07LogP0 * (q11EdgeS002G033082P07LogY ^ 2)) = q11EdgeS002G033082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082P07LogY ^ 2) 0 q11EdgeS002G033082P07LogP0 q11EdgeS002G033082P07LogP1 q11EdgeS002G033082P07LogP0_exact hBridge19
theorem q11EdgeS002G033082P07LogP2_exact : (q11EdgeS002G033082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G033082P07LogP2 := by
  have hBridge1 : q11EdgeS002G033082P07LogP2 = N3.frac (1672072001724309379766148550795113114472465201) (15898102836374770320715221617724986339257113822001) := rfl
  have hBridge2 : q11EdgeS002G033082P07LogP1 = N3.frac (40890977020906572852601) (3987242510354088096411001) := rfl
  have hBridge3 : q11EdgeS002G033082P07LogY = N3.frac (-202215175051) (1996808080501) := rfl
  have hInt4 : (1996808080501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1996808080501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3987242510354088096411001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-202215175051 : Int) * (-202215175051 : Int) * (3987242510354088096411001 : Int) = (40890977020906572852601 : Int) * 1996808080501 * 1996808080501 := rfl
  have hBridge8 : (q11EdgeS002G033082P07LogY * q11EdgeS002G033082P07LogY) = N3.frac (40890977020906572852601) (3987242510354088096411001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082P07LogY ^ 2) = (q11EdgeS002G033082P07LogY * q11EdgeS002G033082P07LogY) := pow_two q11EdgeS002G033082P07LogY
  have hBridge10 : (q11EdgeS002G033082P07LogY ^ 2) = N3.frac (40890977020906572852601) (3987242510354088096411001) := hBridge9.trans hBridge8
  have hInt11 : (3987242510354088096411001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3987242510354088096411001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15898102836374770320715221617724986339257113822001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40890977020906572852601 : Int) * (40890977020906572852601 : Int) * (15898102836374770320715221617724986339257113822001 : Int) = (1672072001724309379766148550795113114472465201 : Int) * 3987242510354088096411001 * 3987242510354088096411001 := rfl
  have hBridge15 : (q11EdgeS002G033082P07LogP1 * (q11EdgeS002G033082P07LogY ^ 2)) = N3.frac (1672072001724309379766148550795113114472465201) (15898102836374770320715221617724986339257113822001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15898102836374770320715221617724986339257113822001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15898102836374770320715221617724986339257113822001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1672072001724309379766148550795113114472465201 : Int) * 15898102836374770320715221617724986339257113822001 = (1672072001724309379766148550795113114472465201 : Int) * 15898102836374770320715221617724986339257113822001 := rfl
  have hBridge19 : (q11EdgeS002G033082P07LogP1 * (q11EdgeS002G033082P07LogY ^ 2)) = q11EdgeS002G033082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082P07LogY ^ 2) 1 q11EdgeS002G033082P07LogP1 q11EdgeS002G033082P07LogP2 q11EdgeS002G033082P07LogP1_exact hBridge19
theorem q11EdgeS002G033082P07LogP3_exact : (q11EdgeS002G033082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G033082P07LogP3 := by
  have hBridge1 : q11EdgeS002G033082P07LogP3 = N3.frac (68372657799809990307745504709650531414183651799718449254539274837801) (63389591463174387484120343367416264178477803115591109060618630038052233001) := rfl
  have hBridge2 : q11EdgeS002G033082P07LogP2 = N3.frac (1672072001724309379766148550795113114472465201) (15898102836374770320715221617724986339257113822001) := rfl
  have hBridge3 : q11EdgeS002G033082P07LogY = N3.frac (-202215175051) (1996808080501) := rfl
  have hInt4 : (1996808080501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1996808080501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3987242510354088096411001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-202215175051 : Int) * (-202215175051 : Int) * (3987242510354088096411001 : Int) = (40890977020906572852601 : Int) * 1996808080501 * 1996808080501 := rfl
  have hBridge8 : (q11EdgeS002G033082P07LogY * q11EdgeS002G033082P07LogY) = N3.frac (40890977020906572852601) (3987242510354088096411001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082P07LogY ^ 2) = (q11EdgeS002G033082P07LogY * q11EdgeS002G033082P07LogY) := pow_two q11EdgeS002G033082P07LogY
  have hBridge10 : (q11EdgeS002G033082P07LogY ^ 2) = N3.frac (40890977020906572852601) (3987242510354088096411001) := hBridge9.trans hBridge8
  have hInt11 : (15898102836374770320715221617724986339257113822001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3987242510354088096411001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (63389591463174387484120343367416264178477803115591109060618630038052233001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1672072001724309379766148550795113114472465201 : Int) * (40890977020906572852601 : Int) * (63389591463174387484120343367416264178477803115591109060618630038052233001 : Int) = (68372657799809990307745504709650531414183651799718449254539274837801 : Int) * 15898102836374770320715221617724986339257113822001 * 3987242510354088096411001 := rfl
  have hBridge15 : (q11EdgeS002G033082P07LogP2 * (q11EdgeS002G033082P07LogY ^ 2)) = N3.frac (68372657799809990307745504709650531414183651799718449254539274837801) (63389591463174387484120343367416264178477803115591109060618630038052233001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (63389591463174387484120343367416264178477803115591109060618630038052233001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (63389591463174387484120343367416264178477803115591109060618630038052233001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68372657799809990307745504709650531414183651799718449254539274837801 : Int) * 63389591463174387484120343367416264178477803115591109060618630038052233001 = (68372657799809990307745504709650531414183651799718449254539274837801 : Int) * 63389591463174387484120343367416264178477803115591109060618630038052233001 := rfl
  have hBridge19 : (q11EdgeS002G033082P07LogP2 * (q11EdgeS002G033082P07LogY ^ 2)) = q11EdgeS002G033082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082P07LogY ^ 2) 2 q11EdgeS002G033082P07LogP2 q11EdgeS002G033082P07LogP3 q11EdgeS002G033082P07LogP2_exact hBridge19
theorem q11EdgeS002G033082P07LogP4_exact : (q11EdgeS002G033082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G033082P07LogP4 := by
  have hBridge1 : q11EdgeS002G033082P07LogP4 = N3.frac (2795824778950338869461929916399692656357934170319940786781171680149320650670715194155970401) (252749673795947517093363041491533216446012522340636975301625847865798641729337712806141961911644001) := rfl
  have hBridge2 : q11EdgeS002G033082P07LogP3 = N3.frac (68372657799809990307745504709650531414183651799718449254539274837801) (63389591463174387484120343367416264178477803115591109060618630038052233001) := rfl
  have hBridge3 : q11EdgeS002G033082P07LogY = N3.frac (-202215175051) (1996808080501) := rfl
  have hInt4 : (1996808080501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1996808080501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3987242510354088096411001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-202215175051 : Int) * (-202215175051 : Int) * (3987242510354088096411001 : Int) = (40890977020906572852601 : Int) * 1996808080501 * 1996808080501 := rfl
  have hBridge8 : (q11EdgeS002G033082P07LogY * q11EdgeS002G033082P07LogY) = N3.frac (40890977020906572852601) (3987242510354088096411001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082P07LogY ^ 2) = (q11EdgeS002G033082P07LogY * q11EdgeS002G033082P07LogY) := pow_two q11EdgeS002G033082P07LogY
  have hBridge10 : (q11EdgeS002G033082P07LogY ^ 2) = N3.frac (40890977020906572852601) (3987242510354088096411001) := hBridge9.trans hBridge8
  have hInt11 : (63389591463174387484120343367416264178477803115591109060618630038052233001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3987242510354088096411001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (252749673795947517093363041491533216446012522340636975301625847865798641729337712806141961911644001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68372657799809990307745504709650531414183651799718449254539274837801 : Int) * (40890977020906572852601 : Int) * (252749673795947517093363041491533216446012522340636975301625847865798641729337712806141961911644001 : Int) = (2795824778950338869461929916399692656357934170319940786781171680149320650670715194155970401 : Int) * 63389591463174387484120343367416264178477803115591109060618630038052233001 * 3987242510354088096411001 := rfl
  have hBridge15 : (q11EdgeS002G033082P07LogP3 * (q11EdgeS002G033082P07LogY ^ 2)) = N3.frac (2795824778950338869461929916399692656357934170319940786781171680149320650670715194155970401) (252749673795947517093363041491533216446012522340636975301625847865798641729337712806141961911644001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (252749673795947517093363041491533216446012522340636975301625847865798641729337712806141961911644001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (252749673795947517093363041491533216446012522340636975301625847865798641729337712806141961911644001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2795824778950338869461929916399692656357934170319940786781171680149320650670715194155970401 : Int) * 252749673795947517093363041491533216446012522340636975301625847865798641729337712806141961911644001 = (2795824778950338869461929916399692656357934170319940786781171680149320650670715194155970401 : Int) * 252749673795947517093363041491533216446012522340636975301625847865798641729337712806141961911644001 := rfl
  have hBridge19 : (q11EdgeS002G033082P07LogP3 * (q11EdgeS002G033082P07LogY ^ 2)) = q11EdgeS002G033082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082P07LogY ^ 2) 3 q11EdgeS002G033082P07LogP3 q11EdgeS002G033082P07LogP4 q11EdgeS002G033082P07LogP3_exact hBridge19
theorem q11EdgeS002G033082P07LogP5_exact : (q11EdgeS002G033082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G033082P07LogP5 := by
  have hBridge1 : q11EdgeS002G033082P07LogP5 = N3.frac (114324006790539505277606124943754064716476253876379548360115931849566276018017748179107411660589996670949891863001) (1007774243837330656746517275421259644761967549217098552720743855431580979064605072314839065246828978473718207031559692055001) := rfl
  have hBridge2 : q11EdgeS002G033082P07LogP4 = N3.frac (2795824778950338869461929916399692656357934170319940786781171680149320650670715194155970401) (252749673795947517093363041491533216446012522340636975301625847865798641729337712806141961911644001) := rfl
  have hBridge3 : q11EdgeS002G033082P07LogY = N3.frac (-202215175051) (1996808080501) := rfl
  have hInt4 : (1996808080501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1996808080501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3987242510354088096411001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-202215175051 : Int) * (-202215175051 : Int) * (3987242510354088096411001 : Int) = (40890977020906572852601 : Int) * 1996808080501 * 1996808080501 := rfl
  have hBridge8 : (q11EdgeS002G033082P07LogY * q11EdgeS002G033082P07LogY) = N3.frac (40890977020906572852601) (3987242510354088096411001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082P07LogY ^ 2) = (q11EdgeS002G033082P07LogY * q11EdgeS002G033082P07LogY) := pow_two q11EdgeS002G033082P07LogY
  have hBridge10 : (q11EdgeS002G033082P07LogY ^ 2) = N3.frac (40890977020906572852601) (3987242510354088096411001) := hBridge9.trans hBridge8
  have hInt11 : (252749673795947517093363041491533216446012522340636975301625847865798641729337712806141961911644001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3987242510354088096411001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1007774243837330656746517275421259644761967549217098552720743855431580979064605072314839065246828978473718207031559692055001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2795824778950338869461929916399692656357934170319940786781171680149320650670715194155970401 : Int) * (40890977020906572852601 : Int) * (1007774243837330656746517275421259644761967549217098552720743855431580979064605072314839065246828978473718207031559692055001 : Int) = (114324006790539505277606124943754064716476253876379548360115931849566276018017748179107411660589996670949891863001 : Int) * 252749673795947517093363041491533216446012522340636975301625847865798641729337712806141961911644001 * 3987242510354088096411001 := rfl
  have hBridge15 : (q11EdgeS002G033082P07LogP4 * (q11EdgeS002G033082P07LogY ^ 2)) = N3.frac (114324006790539505277606124943754064716476253876379548360115931849566276018017748179107411660589996670949891863001) (1007774243837330656746517275421259644761967549217098552720743855431580979064605072314839065246828978473718207031559692055001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1007774243837330656746517275421259644761967549217098552720743855431580979064605072314839065246828978473718207031559692055001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1007774243837330656746517275421259644761967549217098552720743855431580979064605072314839065246828978473718207031559692055001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (114324006790539505277606124943754064716476253876379548360115931849566276018017748179107411660589996670949891863001 : Int) * 1007774243837330656746517275421259644761967549217098552720743855431580979064605072314839065246828978473718207031559692055001 = (114324006790539505277606124943754064716476253876379548360115931849566276018017748179107411660589996670949891863001 : Int) * 1007774243837330656746517275421259644761967549217098552720743855431580979064605072314839065246828978473718207031559692055001 := rfl
  have hBridge19 : (q11EdgeS002G033082P07LogP4 * (q11EdgeS002G033082P07LogY ^ 2)) = q11EdgeS002G033082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082P07LogY ^ 2) 4 q11EdgeS002G033082P07LogP4 q11EdgeS002G033082P07LogP5 q11EdgeS002G033082P07LogP4_exact hBridge19
theorem q11EdgeS002G033082P07LogP6_exact : (q11EdgeS002G033082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G033082P07LogP6 := by
  have hBridge1 : q11EdgeS002G033082P07LogP6 = N3.frac (4674820334609917904665636269685598931947792055762526674553066944967507021571669455598290899565045473172811213434127016251593294858515601) (4018240305868151183118328342970215207280912615729747166240508201071114609974059593168387509785255572156424766518111538714224685370789696362393466001) := rfl
  have hBridge2 : q11EdgeS002G033082P07LogP5 = N3.frac (114324006790539505277606124943754064716476253876379548360115931849566276018017748179107411660589996670949891863001) (1007774243837330656746517275421259644761967549217098552720743855431580979064605072314839065246828978473718207031559692055001) := rfl
  have hBridge3 : q11EdgeS002G033082P07LogY = N3.frac (-202215175051) (1996808080501) := rfl
  have hInt4 : (1996808080501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1996808080501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3987242510354088096411001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-202215175051 : Int) * (-202215175051 : Int) * (3987242510354088096411001 : Int) = (40890977020906572852601 : Int) * 1996808080501 * 1996808080501 := rfl
  have hBridge8 : (q11EdgeS002G033082P07LogY * q11EdgeS002G033082P07LogY) = N3.frac (40890977020906572852601) (3987242510354088096411001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082P07LogY ^ 2) = (q11EdgeS002G033082P07LogY * q11EdgeS002G033082P07LogY) := pow_two q11EdgeS002G033082P07LogY
  have hBridge10 : (q11EdgeS002G033082P07LogY ^ 2) = N3.frac (40890977020906572852601) (3987242510354088096411001) := hBridge9.trans hBridge8
  have hInt11 : (1007774243837330656746517275421259644761967549217098552720743855431580979064605072314839065246828978473718207031559692055001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3987242510354088096411001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4018240305868151183118328342970215207280912615729747166240508201071114609974059593168387509785255572156424766518111538714224685370789696362393466001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (114324006790539505277606124943754064716476253876379548360115931849566276018017748179107411660589996670949891863001 : Int) * (40890977020906572852601 : Int) * (4018240305868151183118328342970215207280912615729747166240508201071114609974059593168387509785255572156424766518111538714224685370789696362393466001 : Int) = (4674820334609917904665636269685598931947792055762526674553066944967507021571669455598290899565045473172811213434127016251593294858515601 : Int) * 1007774243837330656746517275421259644761967549217098552720743855431580979064605072314839065246828978473718207031559692055001 * 3987242510354088096411001 := rfl
  have hBridge15 : (q11EdgeS002G033082P07LogP5 * (q11EdgeS002G033082P07LogY ^ 2)) = N3.frac (4674820334609917904665636269685598931947792055762526674553066944967507021571669455598290899565045473172811213434127016251593294858515601) (4018240305868151183118328342970215207280912615729747166240508201071114609974059593168387509785255572156424766518111538714224685370789696362393466001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4018240305868151183118328342970215207280912615729747166240508201071114609974059593168387509785255572156424766518111538714224685370789696362393466001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4018240305868151183118328342970215207280912615729747166240508201071114609974059593168387509785255572156424766518111538714224685370789696362393466001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4674820334609917904665636269685598931947792055762526674553066944967507021571669455598290899565045473172811213434127016251593294858515601 : Int) * 4018240305868151183118328342970215207280912615729747166240508201071114609974059593168387509785255572156424766518111538714224685370789696362393466001 = (4674820334609917904665636269685598931947792055762526674553066944967507021571669455598290899565045473172811213434127016251593294858515601 : Int) * 4018240305868151183118328342970215207280912615729747166240508201071114609974059593168387509785255572156424766518111538714224685370789696362393466001 := rfl
  have hBridge19 : (q11EdgeS002G033082P07LogP5 * (q11EdgeS002G033082P07LogY ^ 2)) = q11EdgeS002G033082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082P07LogY ^ 2) 5 q11EdgeS002G033082P07LogP5 q11EdgeS002G033082P07LogP6 q11EdgeS002G033082P07LogP5_exact hBridge19
def q11EdgeS002G033082P07LogPositive : QI := ⟨((67333005785 : Rat) / 137438953472), ((538664046283 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G033082P07LogPositive_exact : logPos q11EdgeS002G033082P07LogArgument q11EdgeS002G033082P07LogK = q11EdgeS002G033082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G033082P07LogArgument q11EdgeS002G033082P07LogK q11EdgeS002G033082P07LogDown q11EdgeS002G033082P07LogUp q11EdgeS002G033082P07LogY q11EdgeS002G033082P07LogH0 q11EdgeS002G033082P07LogP6 q11EdgeS002G033082P07LogPositive
    q11EdgeS002G033082P07LogDown_exact q11EdgeS002G033082P07LogUp_exact q11EdgeS002G033082P07LogY_exact q11EdgeS002G033082P07LogH0_exact q11EdgeS002G033082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G033082P07LogDown = N3.frac (897296452725) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G033082P07LogUp = N3.frac (448648226363) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G033082P07LogY = N3.frac (-202215175051) (1996808080501) := rfl
  have hBridge7 : q11EdgeS002G033082P07LogH0 = N3.frac (3503948883890261061125782451332368343254307626049294422811401910039585536062905052563130322719478255920411288084939717867092108) (3491937754896350725626682359334664669100217558037246485177377459070428092458856575570917361080262410411433587364354332970578465) := rfl
  have hBridge8 : q11EdgeS002G033082P07LogP6 = N3.frac (4674820334609917904665636269685598931947792055762526674553066944967507021571669455598290899565045473172811213434127016251593294858515601) (4018240305868151183118328342970215207280912615729747166240508201071114609974059593168387509785255572156424766518111538714224685370789696362393466001) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (897296452725 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 897296452724 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G033082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1996808080501 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1996808080500 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-202215175051 : Int) * 1 < (0 : Int) * 1996808080501 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 202215175050 rfl
  have hBridge16 : q11EdgeS002G033082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G033082P07LogY) = N3.frac (202215175051) (1996808080501) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-202215175051) (1996808080501))
  have hInt18 : (1996808080501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3491937754896350725626682359334664669100217558037246485177377459070428092458856575570917361080262410411433587364354332970578465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6972729525583553506648294112251889697376507748865851719130448032555566211075116351983025543978375107531038179248656863328203002004257010965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-202215175051 : Int) * (3503948883890261061125782451332368343254307626049294422811401910039585536062905052563130322719478255920411288084939717867092108 : Int) * (6972729525583553506648294112251889697376507748865851719130448032555566211075116351983025543978375107531038179248656863328203002004257010965 : Int) = (-708551636925625214349639109525518752713580671611362319263845644797370543514448018551645754437245417888334145744012475605276582971560597508 : Int) * 1996808080501 * 3491937754896350725626682359334664669100217558037246485177377459070428092458856575570917361080262410411433587364354332970578465 := rfl
  have hBridge22 : (q11EdgeS002G033082P07LogY * q11EdgeS002G033082P07LogH0) = N3.frac (-708551636925625214349639109525518752713580671611362319263845644797370543514448018551645754437245417888334145744012475605276582971560597508) (6972729525583553506648294112251889697376507748865851719130448032555566211075116351983025543978375107531038179248656863328203002004257010965) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6972729525583553506648294112251889697376507748865851719130448032555566211075116351983025543978375107531038179248656863328203002004257010965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6972729525583553506648294112251889697376507748865851719130448032555566211075116351983025543978375107531038179248656863328203002004257010965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-708551636925625214349639109525518752713580671611362319263845644797370543514448018551645754437245417888334145744012475605276582971560597508 : Int) * (6972729525583553506648294112251889697376507748865851719130448032555566211075116351983025543978375107531038179248656863328203002004257010965 : Int) = (-1417103273851250428699278219051037505427161343222724638527691289594741087028896037103291508874490835776668291488024951210553165943121195016 : Int) * 1 * 6972729525583553506648294112251889697376507748865851719130448032555566211075116351983025543978375107531038179248656863328203002004257010965 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G033082P07LogY * q11EdgeS002G033082P07LogH0)) = N3.frac (-1417103273851250428699278219051037505427161343222724638527691289594741087028896037103291508874490835776668291488024951210553165943121195016) (6972729525583553506648294112251889697376507748865851719130448032555566211075116351983025543978375107531038179248656863328203002004257010965) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1996808080501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4018240305868151183118328342970215207280912615729747166240508201071114609974059593168387509785255572156424766518111538714224685370789696362393466001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8023654712152334090352181374078219425065478959710831458386753329491560916538879205637152836287639533749385039345847394871370543579677229047939518927561214546501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (202215175051 : Int) * (4674820334609917904665636269685598931947792055762526674553066944967507021571669455598290899565045473172811213434127016251593294858515601 : Int) * (8023654712152334090352181374078219425065478959710831458386753329491560916538879205637152836287639533749385039345847394871370543579677229047939518927561214546501 : Int) = (945319612295118942892700767898768032757601406948966484780805339465526215874186772106118266191965930118415143898357717448684259977472590534229470651 : Int) * 1996808080501 * 4018240305868151183118328342970215207280912615729747166240508201071114609974059593168387509785255572156424766518111538714224685370789696362393466001 := rfl
  have hBridge32 : ((-q11EdgeS002G033082P07LogY) * q11EdgeS002G033082P07LogP6) = N3.frac (945319612295118942892700767898768032757601406948966484780805339465526215874186772106118266191965930118415143898357717448684259977472590534229470651) (8023654712152334090352181374078219425065478959710831458386753329491560916538879205637152836287639533749385039345847394871370543579677229047939518927561214546501) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1996808080501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1996808080501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3987242510354088096411001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-202215175051 : Int) * (-202215175051 : Int) * (3987242510354088096411001 : Int) = (40890977020906572852601 : Int) * 1996808080501 * 1996808080501 := rfl
  have hBridge37 : (q11EdgeS002G033082P07LogY * q11EdgeS002G033082P07LogY) = N3.frac (40890977020906572852601) (3987242510354088096411001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G033082P07LogY ^ 2) = (q11EdgeS002G033082P07LogY * q11EdgeS002G033082P07LogY) := pow_two q11EdgeS002G033082P07LogY
  have hBridge39 : (q11EdgeS002G033082P07LogY ^ 2) = N3.frac (40890977020906572852601) (3987242510354088096411001) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3987242510354088096411001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3987242510354088096411001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3987242510354088096411001 - (40890977020906572852601 : Int) * 1) * (3987242510354088096411001 : Int) = (3946351533333181523558400 : Int) * 1 * 3987242510354088096411001 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G033082P07LogY ^ 2)) = N3.frac (3946351533333181523558400) (3987242510354088096411001) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (8023654712152334090352181374078219425065478959710831458386753329491560916538879205637152836287639533749385039345847394871370543579677229047939518927561214546501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3987242510354088096411001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (7941368500664993866448366277028295678260638509149928457819508498034988495203736308084835599214277926779824624793497988792141878157357935148959457160439686758400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3946351533333181523558400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (945319612295118942892700767898768032757601406948966484780805339465526215874186772106118266191965930118415143898357717448684259977472590534229470651 : Int) * 3987242510354088096411001 * (7941368500664993866448366277028295678260638509149928457819508498034988495203736308084835599214277926779824624793497988792141878157357935148959457160439686758400 : Int) = (945319612295118942892700767898768032757601406948966484780805339465526215874186772106118266191965930118415143898357717448684259977472590534229470651 : Int) * 8023654712152334090352181374078219425065478959710831458386753329491560916538879205637152836287639533749385039345847394871370543579677229047939518927561214546501 * (3946351533333181523558400 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G033082P07LogY) * q11EdgeS002G033082P07LogP6) / ((1 : Rat) - (q11EdgeS002G033082P07LogY ^ 2))) = N3.frac (945319612295118942892700767898768032757601406948966484780805339465526215874186772106118266191965930118415143898357717448684259977472590534229470651) (7941368500664993866448366277028295678260638509149928457819508498034988495203736308084835599214277926779824624793497988792141878157357935148959457160439686758400) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (7941368500664993866448366277028295678260638509149928457819508498034988495203736308084835599214277926779824624793497988792141878157357935148959457160439686758400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (3970684250332496933224183138514147839130319254574964228909754249017494247601868154042417799607138963389912312396748994396070939078678967574479728580219843379200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (945319612295118942892700767898768032757601406948966484780805339465526215874186772106118266191965930118415143898357717448684259977472590534229470651 : Int) * (3970684250332496933224183138514147839130319254574964228909754249017494247601868154042417799607138963389912312396748994396070939078678967574479728580219843379200 : Int) = (945319612295118942892700767898768032757601406948966484780805339465526215874186772106118266191965930118415143898357717448684259977472590534229470651 : Int) * 1 * 7941368500664993866448366277028295678260638509149928457819508498034988495203736308084835599214277926779824624793497988792141878157357935148959457160439686758400 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G033082P07LogY) * q11EdgeS002G033082P07LogP6) / ((1 : Rat) - (q11EdgeS002G033082P07LogY ^ 2)))) = N3.frac (945319612295118942892700767898768032757601406948966484780805339465526215874186772106118266191965930118415143898357717448684259977472590534229470651) (3970684250332496933224183138514147839130319254574964228909754249017494247601868154042417799607138963389912312396748994396070939078678967574479728580219843379200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS002G033082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G033082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS002G033082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G033082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((448648226363 : Int) * 1099511627776 - (897296452725 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G033082P07LogUp - q11EdgeS002G033082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (897296452725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (897296452725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (897296452725 : Int) = (1 : Int) * 1099511627776 * (897296452725 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G033082P07LogUp - q11EdgeS002G033082P07LogDown) / q11EdgeS002G033082P07LogDown) = N3.frac (1) (897296452725) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (6972729525583553506648294112251889697376507748865851719130448032555566211075116351983025543978375107531038179248656863328203002004257010965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3970684250332496933224183138514147839130319254574964228909754249017494247601868154042417799607138963389912312396748994396070939078678967574479728580219843379200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (917228061826806791574786304996768150839103747806816736878153231523041171196031543583798511709249100543069744163649017705492386927174841509704817302030783820595200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1417103273851250428699278219051037505427161343222724638527691289594741087028896037103291508874490835776668291488024951210553165943121195016 : Int) * 3970684250332496933224183138514147839130319254574964228909754249017494247601868154042417799607138963389912312396748994396070939078678967574479728580219843379200 - (945319612295118942892700767898768032757601406948966484780805339465526215874186772106118266191965930118415143898357717448684259977472590534229470651 : Int) * 6972729525583553506648294112251889697376507748865851719130448032555566211075116351983025543978375107531038179248656863328203002004257010965) * (917228061826806791574786304996768150839103747806816736878153231523041171196031543583798511709249100543069744163649017705492386927174841509704817302030783820595200 : Int) = (-186412922588696821199962171047559491550478056581293014679099391290411150607731303075762466312370004476822177757036921540690399155093501031173372785735065829884861 : Int) * 6972729525583553506648294112251889697376507748865851719130448032555566211075116351983025543978375107531038179248656863328203002004257010965 * 3970684250332496933224183138514147839130319254574964228909754249017494247601868154042417799607138963389912312396748994396070939078678967574479728580219843379200 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G033082P07LogY * q11EdgeS002G033082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G033082P07LogY) * q11EdgeS002G033082P07LogP6) / ((1 : Rat) - (q11EdgeS002G033082P07LogY ^ 2))))) = N3.frac (-186412922588696821199962171047559491550478056581293014679099391290411150607731303075762466312370004476822177757036921540690399155093501031173372785735065829884861) (917228061826806791574786304996768150839103747806816736878153231523041171196031543583798511709249100543069744163649017705492386927174841509704817302030783820595200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G033082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (917228061826806791574786304996768150839103747806816736878153231523041171196031543583798511709249100543069744163649017705492386927174841509704817302030783820595200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (17494736897026191550727583026824343697340083080421766984522881155453513549728995200801820978341085444318194278023701051816795099776741819566818567314735104000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-186412922588696821199962171047559491550478056581293014679099391290411150607731303075762466312370004476822177757036921540690399155093501031173372785735065829884861 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 917228061826806791574786304996768150839103747806816736878153231523041171196031543583798511709249100543069744163649017705492386927174841509704817302030783820595200) * (17494736897026191550727583026824343697340083080421766984522881155453513549728995200801820978341085444318194278023701051816795099776741819566818567314735104000000000000000000000 : Int) = (8570883224430418122682862292041607047358146960163995123166024353422617494266565615092974021942427982127431280091018375823348969609005960588460282028052894231250957306255658743 : Int) * 917228061826806791574786304996768150839103747806816736878153231523041171196031543583798511709249100543069744163649017705492386927174841509704817302030783820595200 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G033082P07LogY * q11EdgeS002G033082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G033082P07LogY) * q11EdgeS002G033082P07LogP6) / ((1 : Rat) - (q11EdgeS002G033082P07LogY ^ 2))))) + ((q11EdgeS002G033082P07LogK : Rat) * L2.lo)) = N3.frac (8570883224430418122682862292041607047358146960163995123166024353422617494266565615092974021942427982127431280091018375823348969609005960588460282028052894231250957306255658743) (17494736897026191550727583026824343697340083080421766984522881155453513549728995200801820978341085444318194278023701051816795099776741819566818567314735104000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (6972729525583553506648294112251889697376507748865851719130448032555566211075116351983025543978375107531038179248656863328203002004257010965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3970684250332496933224183138514147839130319254574964228909754249017494247601868154042417799607138963389912312396748994396070939078678967574479728580219843379200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (917228061826806791574786304996768150839103747806816736878153231523041171196031543583798511709249100543069744163649017705492386927174841509704817302030783820595200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1417103273851250428699278219051037505427161343222724638527691289594741087028896037103291508874490835776668291488024951210553165943121195016 : Int) * 3970684250332496933224183138514147839130319254574964228909754249017494247601868154042417799607138963389912312396748994396070939078678967574479728580219843379200 + (945319612295118942892700767898768032757601406948966484780805339465526215874186772106118266191965930118415143898357717448684259977472590534229470651 : Int) * 6972729525583553506648294112251889697376507748865851719130448032555566211075116351983025543978375107531038179248656863328203002004257010965) * (917228061826806791574786304996768150839103747806816736878153231523041171196031543583798511709249100543069744163649017705492386927174841509704817302030783820595200 : Int) = (-186412922588260083539081826095943063795708825750159002829088968774442418540898229964028592023656977837841489497322213744209357889632208903063780448908251814444099 : Int) * 6972729525583553506648294112251889697376507748865851719130448032555566211075116351983025543978375107531038179248656863328203002004257010965 * 3970684250332496933224183138514147839130319254574964228909754249017494247601868154042417799607138963389912312396748994396070939078678967574479728580219843379200 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G033082P07LogY * q11EdgeS002G033082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G033082P07LogY) * q11EdgeS002G033082P07LogP6) / ((1 : Rat) - (q11EdgeS002G033082P07LogY ^ 2))))) = N3.frac (-186412922588260083539081826095943063795708825750159002829088968774442418540898229964028592023656977837841489497322213744209357889632208903063780448908251814444099) (917228061826806791574786304996768150839103747806816736878153231523041171196031543583798511709249100543069744163649017705492386927174841509704817302030783820595200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (917228061826806791574786304996768150839103747806816736878153231523041171196031543583798511709249100543069744163649017705492386927174841509704817302030783820595200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (897296452725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (917228061826806791574786304996768150839103747806816736878153231523041171196031543583798511709249100543069744163649017705492386927174841509704817302030783820595200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-186412922588260083539081826095943063795708825750159002829088968774442418540898229964028592023656977837841489497322213744209357889632208903063780448908251814444099 : Int) * 897296452725 + (1 : Int) * 917228061826806791574786304996768150839103747806816736878153231523041171196031543583798511709249100543069744163649017705492386927174841509704817302030783820595200) * (917228061826806791574786304996768150839103747806816736878153231523041171196031543583798511709249100543069744163649017705492386927174841509704817302030783820595200 : Int) = (-186412922587237870580319672875624495969402736136013076419529266102234182957490316997907452559766650986990682685398884300888172026637586657242091060027240157035587 : Int) * 917228061826806791574786304996768150839103747806816736878153231523041171196031543583798511709249100543069744163649017705492386927174841509704817302030783820595200 * 897296452725 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G033082P07LogY * q11EdgeS002G033082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G033082P07LogY) * q11EdgeS002G033082P07LogP6) / ((1 : Rat) - (q11EdgeS002G033082P07LogY ^ 2))))) + ((q11EdgeS002G033082P07LogUp - q11EdgeS002G033082P07LogDown) / q11EdgeS002G033082P07LogDown)) = N3.frac (-186412922587237870580319672875624495969402736136013076419529266102234182957490316997907452559766650986990682685398884300888172026637586657242091060027240157035587) (917228061826806791574786304996768150839103747806816736878153231523041171196031543583798511709249100543069744163649017705492386927174841509704817302030783820595200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G033082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (917228061826806791574786304996768150839103747806816736878153231523041171196031543583798511709249100543069744163649017705492386927174841509704817302030783820595200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (17494736897026191550727583026824343697340083080421766984522881155453513549728995200801820978341085444318194278023701051816795099776741819566818567314735104000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-186412922587237870580319672875624495969402736136013076419529266102234182957490316997907452559766650986990682685398884300888172026637586657242091060027240157035587 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 917228061826806791574786304996768150839103747806816736878153231523041171196031543583798511709249100543069744163649017705492386927174841509704817302030783820595200) * (17494736897026191550727583026824343697340083080421766984522881155453513549728995200801820978341085444318194278023701051816795099776741819566818567314735104000000000000000000000 : Int) = (8570883224458245397397517714896255682700746957689719656445619326719427346620980351065913607128420891242560628528275882009744555100559522593251048031375505360229282526402425097 : Int) * 917228061826806791574786304996768150839103747806816736878153231523041171196031543583798511709249100543069744163649017705492386927174841509704817302030783820595200 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G033082P07LogY * q11EdgeS002G033082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G033082P07LogY) * q11EdgeS002G033082P07LogP6) / ((1 : Rat) - (q11EdgeS002G033082P07LogY ^ 2))))) + ((q11EdgeS002G033082P07LogUp - q11EdgeS002G033082P07LogDown) / q11EdgeS002G033082P07LogDown)) + ((q11EdgeS002G033082P07LogK : Rat) * L2.hi)) = N3.frac (8570883224458245397397517714896255682700746957689719656445619326719427346620980351065913607128420891242560628528275882009744555100559522593251048031375505360229282526402425097) (17494736897026191550727583026824343697340083080421766984522881155453513549728995200801820978341085444318194278023701051816795099776741819566818567314735104000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (17494736897026191550727583026824343697340083080421766984522881155453513549728995200801820978341085444318194278023701051816795099776741819566818567314735104000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (538664046280 : Int) * 17494736897026191550727583026824343697340083080421766984522881155453513549728995200801820978341085444318194278023701051816795099776741819566818567314735104000000000000000000000 ≤ (8570883224430418122682862292041607047358146960163995123166024353422617494266565615092974021942427982127431280091018375823348969609005960588460282028052894231250957306255658743 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15360520666056235707666900145084459293584852909191745090008780835819354401376551861403204582932836611064905526331356095074424833152301237800710845034087116559439492127096045568 rfl
  have hInt115 : (8570883224430418122682862292041607047358146960163995123166024353422617494266565615092974021942427982127431280091018375823348969609005960588460282028052894231250957306255658743 : Int) * 1099511627776 < ((538664046280 : Int)+1) * 17494736897026191550727583026824343697340083080421766984522881155453513549728995200801820978341085444318194278023701051816795099776741819566818567314735104000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2134216230969955843060682881739884403755230171230021894514100319634159148352443339398616395408248833253288751692344956742370266624440581766107722280647987440560507872903954431 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G033082P07LogY * q11EdgeS002G033082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G033082P07LogY) * q11EdgeS002G033082P07LogP6) / ((1 : Rat) - (q11EdgeS002G033082P07LogY ^ 2))))) + ((q11EdgeS002G033082P07LogK : Rat) * L2.lo))) = N3.frac (538664046280) 1099511627776 := root129_rdn_cert (538664046280 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (17494736897026191550727583026824343697340083080421766984522881155453513549728995200801820978341085444318194278023701051816795099776741819566818567314735104000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((538664046283 : Int)-1) * 17494736897026191550727583026824343697340083080421766984522881155453513549728995200801820978341085444318194278023701051816795099776741819566818567314735104000000000000000000000 < (8570883224458245397397517714896255682700746957689719656445619326719427346620980351065913607128420891242560628528275882009744555100559522593251048031375505360229282526402425097 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10967458990084562512072047785514938614467640768373563936525672475069099711326627855356841842220163411467799402562154261519460692577258637274239697294228355185324115636384694271 rfl
  have hInt119 : (8570883224458245397397517714896255682700746957689719656445619326719427346620980351065913607128420891242560628528275882009744555100559522593251048031375505360229282526402425097 : Int) * 1099511627776 ≤ (538664046283 : Int) * 17494736897026191550727583026824343697340083080421766984522881155453513549728995200801820978341085444318194278023701051816795099776741819566818567314735104000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6527277906941629038655535241309405082872442312048203047997208680384413838402367345444979136120922032850394875461546790297334407199483182292578870020506748814675884363615305728 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G033082P07LogY * q11EdgeS002G033082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G033082P07LogY) * q11EdgeS002G033082P07LogP6) / ((1 : Rat) - (q11EdgeS002G033082P07LogY ^ 2))))) + ((q11EdgeS002G033082P07LogUp - q11EdgeS002G033082P07LogDown) / q11EdgeS002G033082P07LogDown)) + ((q11EdgeS002G033082P07LogK : Rat) * L2.hi))) = N3.frac (538664046283) 1099511627776 := root129_rup_cert (538664046283 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G033082P07LogPositive.lo = N3.frac (67333005785) (137438953472) := rfl
  have hBridge122 : q11EdgeS002G033082P07LogPositive.hi = N3.frac (538664046283) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (538664046280 : Int) * 137438953472 = (67333005785 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G033082P07LogY * q11EdgeS002G033082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G033082P07LogY) * q11EdgeS002G033082P07LogP6) / ((1 : Rat) - (q11EdgeS002G033082P07LogY ^ 2))))) + ((q11EdgeS002G033082P07LogK : Rat) * L2.lo))) = q11EdgeS002G033082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (538664046283 : Int) * 1099511627776 = (538664046283 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G033082P07LogY * q11EdgeS002G033082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G033082P07LogY) * q11EdgeS002G033082P07LogP6) / ((1 : Rat) - (q11EdgeS002G033082P07LogY ^ 2))))) + ((q11EdgeS002G033082P07LogUp - q11EdgeS002G033082P07LogDown) / q11EdgeS002G033082P07LogDown)) + ((q11EdgeS002G033082P07LogK : Rat) * L2.hi))) = q11EdgeS002G033082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G033082P07LogValue : QI := ⟨((67333005785 : Rat) / 137438953472), ((538664046283 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G033082P07LogValue_exact : logI q11EdgeS002G033082P07LogArgument = q11EdgeS002G033082P07LogValue := by
  refine q11LogI082_exact q11EdgeS002G033082P07LogArgument q11EdgeS002G033082P07LogK q11EdgeS002G033082P07LogPositive q11EdgeS002G033082P07LogValue q11EdgeS002G033082P07LogK_exact q11EdgeS002G033082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G033082P07LogArgument = N3.frac (602860792216726183891062940701301) (369360900156925575545416900000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (369360900156925575545416900000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 369360900156925575545416899999999 rfl
  have hInt7 : (0 : Int) * 369360900156925575545416900000000 < (602860792216726183891062940701301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 602860792216726183891062940701300 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G033082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G033082P07LogPositive.lo = N3.frac (67333005785) (137438953472) := rfl
  have hBridge10 : q11EdgeS002G033082P07LogPositive.hi = N3.frac (538664046283) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G033082P07LogValue.lo = N3.frac (67333005785) (137438953472) := rfl
  have hBridge12 : q11EdgeS002G033082P07LogValue.hi = N3.frac (538664046283) (1099511627776) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (67333005785 : Int) * 137438953472 = (67333005785 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS002G033082P07LogPositive.lo = q11EdgeS002G033082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (538664046283 : Int) * 1099511627776 = (538664046283 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G033082P07LogPositive.hi = q11EdgeS002G033082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G033082P07AtanMagnitude : Rat := ((24255506946358151 : Rat) / 3811977832031250)
def q11EdgeS002G033082P07AtanReduced : Rat := ((3811977832031250 : Rat) / 24255506946358151)
def q11EdgeS002G033082P07AtanRatio : Rat := ((-9007595618233151 : Rat) / 100834005617463854)
def q11EdgeS002G033082P07AtanDown : Rat := ((-98220397573 : Rat) / 1099511627776)
def q11EdgeS002G033082P07AtanUp : Rat := ((-24555099393 : Rat) / 274877906944)
def q11EdgeS002G033082P07AtanIndex : Nat := 1
theorem q11EdgeS002G033082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G033082P07AtanArgument = q11EdgeS002G033082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS002G033082P07AtanArgument = N3.frac (24255506946358151) (3811977832031250) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3811977832031250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3811977832031249 rfl
  have hInt5 : (0 : Int) * 3811977832031250 ≤ (24255506946358151 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24255506946358151 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G033082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G033082P07AtanMagnitude = N3.frac (24255506946358151) (3811977832031250) := rfl
  have hInt8 : (3811977832031250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3811977832031250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24255506946358151 : Int) * 3811977832031250 = (24255506946358151 : Int) * 3811977832031250 := rfl
  have hBridge11 : q11EdgeS002G033082P07AtanArgument = q11EdgeS002G033082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G033082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS002G033082P07AtanMagnitude = q11EdgeS002G033082P07AtanReduced := by
  have hBridge1 : q11EdgeS002G033082P07AtanMagnitude = N3.frac (24255506946358151) (3811977832031250) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3811977832031250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3811977832031249 rfl
  have hInt5 : (1 : Int) * 3811977832031250 < (24255506946358151 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20443529114326900 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G033082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (3811977832031250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24255506946358151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24255506946358151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 3811977832031250 * (24255506946358151 : Int) = (3811977832031250 : Int) * 1 * (24255506946358151 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G033082P07AtanMagnitude) = N3.frac (3811977832031250) (24255506946358151) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G033082P07AtanReduced = N3.frac (3811977832031250) (24255506946358151) := rfl
  have hInt14 : (24255506946358151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (24255506946358151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3811977832031250 : Int) * 24255506946358151 = (3811977832031250 : Int) * 24255506946358151 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G033082P07AtanMagnitude) = q11EdgeS002G033082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G033082P07AtanIndex_exact : atIdx q11EdgeS002G033082P07AtanReduced = q11EdgeS002G033082P07AtanIndex := by
  have hBridge1 : q11EdgeS002G033082P07AtanReduced = N3.frac (3811977832031250) (24255506946358151) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (24255506946358151 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24255506946358150 rfl
  have hInt12 : (1 : Int) * 24255506946358151 ≤ (3811977832031250 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6240315709891849 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G033082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (24255506946358151 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24255506946358150 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (3811977832031250 : Int) * 8 < (3 : Int) * 24255506946358151 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42270698182824452 rfl
  have hBridge25 : q11EdgeS002G033082P07AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS002G033082P07AtanIndex]
theorem q11EdgeS002G033082P07AtanRatio_exact : (q11EdgeS002G033082P07AtanReduced - (q11EdgeS002G033082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS002G033082P07AtanReduced * ((q11EdgeS002G033082P07AtanIndex : Rat) / 4)) = q11EdgeS002G033082P07AtanRatio := by
  have hBridge1 : q11EdgeS002G033082P07AtanReduced = N3.frac (3811977832031250) (24255506946358151) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS002G033082P07AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS002G033082P07AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS002G033082P07AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G033082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (24255506946358151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (97022027785432604 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3811977832031250 : Int) * 4 - (1 : Int) * 24255506946358151) * (97022027785432604 : Int) = (-9007595618233151 : Int) * 24255506946358151 * 4 := rfl
  have hBridge16 : (q11EdgeS002G033082P07AtanReduced - ((q11EdgeS002G033082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (-9007595618233151) (97022027785432604) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (24255506946358151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (48511013892716302 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3811977832031250 : Int) * (1 : Int) * (48511013892716302 : Int) = (1905988916015625 : Int) * 24255506946358151 * 4 := rfl
  have hBridge22 : (q11EdgeS002G033082P07AtanReduced * ((q11EdgeS002G033082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (1905988916015625) (48511013892716302) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (48511013892716302 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48511013892716302 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 48511013892716302 + (1905988916015625 : Int) * 1) * (48511013892716302 : Int) = (50417002808731927 : Int) * 1 * 48511013892716302 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G033082P07AtanReduced * ((q11EdgeS002G033082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (50417002808731927) (48511013892716302) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (97022027785432604 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (48511013892716302 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (100834005617463854 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (50417002808731927 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-9007595618233151 : Int) * 48511013892716302 * (100834005617463854 : Int) = (-9007595618233151 : Int) * 97022027785432604 * (50417002808731927 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G033082P07AtanReduced - ((q11EdgeS002G033082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G033082P07AtanReduced * ((q11EdgeS002G033082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-9007595618233151) (100834005617463854) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G033082P07AtanRatio = N3.frac (-9007595618233151) (100834005617463854) := rfl
  have hInt35 : (100834005617463854 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100834005617463854 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-9007595618233151 : Int) * 100834005617463854 = (-9007595618233151 : Int) * 100834005617463854 := rfl
  have hBridge38 : ((q11EdgeS002G033082P07AtanReduced - ((q11EdgeS002G033082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G033082P07AtanReduced * ((q11EdgeS002G033082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G033082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G033082P07AtanDown_exact : rdn q11EdgeS002G033082P07AtanRatio = q11EdgeS002G033082P07AtanDown := by
  have hBridge1 : q11EdgeS002G033082P07AtanRatio = N3.frac (-9007595618233151) (100834005617463854) := rfl
  have hInt2 : 0 < (100834005617463854 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-98220397573 : Int) * 100834005617463854 ≤ (-9007595618233151 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 73918170741224166 rfl
  have hInt4 : (-9007595618233151 : Int) * 1099511627776 < ((-98220397573 : Int)+1) * 100834005617463854 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26915834876239687 rfl
  have hBridge5 : (rdn q11EdgeS002G033082P07AtanRatio) = N3.frac (-98220397573) 1099511627776 := root129_rdn_cert (-98220397573 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G033082P07AtanDown = N3.frac (-98220397573) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-98220397573 : Int) * 1099511627776 = (-98220397573 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G033082P07AtanRatio) = q11EdgeS002G033082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G033082P07AtanUp_exact : rup q11EdgeS002G033082P07AtanRatio = q11EdgeS002G033082P07AtanUp := by
  have hBridge1 : q11EdgeS002G033082P07AtanRatio = N3.frac (-9007595618233151) (100834005617463854) := rfl
  have hInt2 : 0 < (100834005617463854 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-98220397572 : Int)-1) * 100834005617463854 < (-9007595618233151 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73918170741224165 rfl
  have hInt4 : (-9007595618233151 : Int) * 1099511627776 ≤ (-98220397572 : Int) * 100834005617463854 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26915834876239688 rfl
  have hBridge5 : (rup q11EdgeS002G033082P07AtanRatio) = N3.frac (-98220397572) 1099511627776 := root129_rup_cert (-98220397572 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G033082P07AtanUp = N3.frac (-24555099393) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-98220397572 : Int) * 274877906944 = (-24555099393 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G033082P07AtanRatio) = q11EdgeS002G033082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G033082P07AtanH0 : Rat := ((8923808754041488560923067425895721686472520354511646055910650205293182199685029357966452092656266628155957851838924633956253 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS002G033082P07AtanH1 : Rat := ((2455319611780143914569312250525318361905493578311363545779560166340604596529993836856242796778941403 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS002G033082P07AtanH2 : Rat := ((1217488814993991756316160686361944250179481672895940436617816220789764562413 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G033082P07AtanH3 : Rat := ((143796489451394841352948323906651427548057876597199 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G033082P07AtanH4 : Rat := ((13211358797266337263154975 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G033082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G033082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G033082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G033082P07AtanP1 : Rat := ((9647246499398184290329 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G033082P07AtanP2 : Rat := ((93069365020150521002825040345406809362928241 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G033082P07AtanP3 : Rat := ((897863105891858937259449131572029090451356496796460033243937281289 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G033082P07AtanP4 : Rat := ((8661906705254017388710222918778077897787487045048470508278279550187532371302846115354081 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G033082P07AtanP5 : Rat := ((83563549140375479333247397668291179206920654196924903124581289391035639124837046171216346378192578213538982649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G033082P07AtanP6 : Rat := ((806158156921775495054950739695185163052081450310711689971345962883342886922752920160038438036044067627672485958239842276668709501521 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G033082P07AtanH6_exact : hsum (-q11EdgeS002G033082P07AtanDown ^ 2) 6 0 = q11EdgeS002G033082P07AtanH6 := by
  have hBridge1 : q11EdgeS002G033082P07AtanDown = N3.frac (-98220397573) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-98220397573 : Int) * (-98220397573 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9647246499398184290329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G033082P07AtanDown * q11EdgeS002G033082P07AtanDown) = N3.frac (9647246499398184290329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P07AtanDown ^ 2) = (q11EdgeS002G033082P07AtanDown * q11EdgeS002G033082P07AtanDown) := pow_two q11EdgeS002G033082P07AtanDown
  have hBridge8 : (q11EdgeS002G033082P07AtanDown ^ 2) = N3.frac (9647246499398184290329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G033082P07AtanDown ^ 2)) = N3.frac (-9647246499398184290329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9647246499398184290329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G033082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G033082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G033082P07AtanH5_exact : hsum (-q11EdgeS002G033082P07AtanDown ^ 2) 5 1 = q11EdgeS002G033082P07AtanH5 := by
  have hBridge1 : q11EdgeS002G033082P07AtanDown = N3.frac (-98220397573) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-98220397573 : Int) * (-98220397573 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9647246499398184290329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G033082P07AtanDown * q11EdgeS002G033082P07AtanDown) = N3.frac (9647246499398184290329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P07AtanDown ^ 2) = (q11EdgeS002G033082P07AtanDown * q11EdgeS002G033082P07AtanDown) := pow_two q11EdgeS002G033082P07AtanDown
  have hBridge8 : (q11EdgeS002G033082P07AtanDown ^ 2) = N3.frac (9647246499398184290329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G033082P07AtanDown ^ 2)) = N3.frac (-9647246499398184290329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9647246499398184290329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G033082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G033082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-9647246499398184290329 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G033082P07AtanDown ^ 2)) * q11EdgeS002G033082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G033082P07AtanDown ^ 2)) * q11EdgeS002G033082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G033082P07AtanDown ^ 2)) * q11EdgeS002G033082P07AtanH6)) = q11EdgeS002G033082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G033082P07AtanDown ^ 2) 5 0 q11EdgeS002G033082P07AtanH6 q11EdgeS002G033082P07AtanH5 q11EdgeS002G033082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_9ca50b2ccbbd12f8 : q11EdgeS002G033082P07AtanH4 = N3.frac (13211358797266337263154975) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G033082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082P07AtanH4_exact : hsum (-q11EdgeS002G033082P07AtanDown ^ 2) 4 2 = q11EdgeS002G033082P07AtanH4 := by
  have hBridge1 : q11EdgeS002G033082P07AtanDown = N3.frac (-98220397573) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-98220397573 : Int) * (-98220397573 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9647246499398184290329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G033082P07AtanDown * q11EdgeS002G033082P07AtanDown) = N3.frac (9647246499398184290329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P07AtanDown ^ 2) = (q11EdgeS002G033082P07AtanDown * q11EdgeS002G033082P07AtanDown) := pow_two q11EdgeS002G033082P07AtanDown
  have hBridge8 : (q11EdgeS002G033082P07AtanDown ^ 2) = N3.frac (9647246499398184290329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G033082P07AtanDown ^ 2)) = N3.frac (-9647246499398184290329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9647246499398184290329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G033082P07AtanH4 = N3.frac (13211358797266337263154975) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9ca50b2ccbbd12f8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G033082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-9647246499398184290329 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-9647246499398184290329 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G033082P07AtanDown ^ 2)) * q11EdgeS002G033082P07AtanH5) = N3.frac (-9647246499398184290329) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-9647246499398184290329 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13211358797266337263154975 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G033082P07AtanDown ^ 2)) * q11EdgeS002G033082P07AtanH5)) = N3.frac (13211358797266337263154975) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13211358797266337263154975 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13211358797266337263154975 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G033082P07AtanDown ^ 2)) * q11EdgeS002G033082P07AtanH5)) = q11EdgeS002G033082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G033082P07AtanDown ^ 2) 4 1 q11EdgeS002G033082P07AtanH5 q11EdgeS002G033082P07AtanH4 q11EdgeS002G033082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_78b7144779a52334 : q11EdgeS002G033082P07AtanH3 = N3.frac (143796489451394841352948323906651427548057876597199) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G033082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082P07AtanH3_exact : hsum (-q11EdgeS002G033082P07AtanDown ^ 2) 3 3 = q11EdgeS002G033082P07AtanH3 := by
  have hBridge1 : q11EdgeS002G033082P07AtanDown = N3.frac (-98220397573) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-98220397573 : Int) * (-98220397573 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9647246499398184290329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G033082P07AtanDown * q11EdgeS002G033082P07AtanDown) = N3.frac (9647246499398184290329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P07AtanDown ^ 2) = (q11EdgeS002G033082P07AtanDown * q11EdgeS002G033082P07AtanDown) := pow_two q11EdgeS002G033082P07AtanDown
  have hBridge8 : (q11EdgeS002G033082P07AtanDown ^ 2) = N3.frac (9647246499398184290329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G033082P07AtanDown ^ 2)) = N3.frac (-9647246499398184290329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9647246499398184290329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G033082P07AtanH3 = N3.frac (143796489451394841352948323906651427548057876597199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_78b7144779a52334
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G033082P07AtanH4 = N3.frac (13211358797266337263154975) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9ca50b2ccbbd12f8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-9647246499398184290329 : Int) * (13211358797266337263154975 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-127453234909221078459496361751513056839920736775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G033082P07AtanDown ^ 2)) * q11EdgeS002G033082P07AtanH4) = N3.frac (-127453234909221078459496361751513056839920736775) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-127453234909221078459496361751513056839920736775 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143796489451394841352948323906651427548057876597199 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G033082P07AtanDown ^ 2)) * q11EdgeS002G033082P07AtanH4)) = N3.frac (143796489451394841352948323906651427548057876597199) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143796489451394841352948323906651427548057876597199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143796489451394841352948323906651427548057876597199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G033082P07AtanDown ^ 2)) * q11EdgeS002G033082P07AtanH4)) = q11EdgeS002G033082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G033082P07AtanDown ^ 2) 3 2 q11EdgeS002G033082P07AtanH4 q11EdgeS002G033082P07AtanH3 q11EdgeS002G033082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_1d22d40ab323745c : q11EdgeS002G033082P07AtanH2 = N3.frac (1217488814993991756316160686361944250179481672895940436617816220789764562413) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G033082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082P07AtanH2_exact : hsum (-q11EdgeS002G033082P07AtanDown ^ 2) 2 4 = q11EdgeS002G033082P07AtanH2 := by
  have hBridge1 : q11EdgeS002G033082P07AtanDown = N3.frac (-98220397573) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-98220397573 : Int) * (-98220397573 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9647246499398184290329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G033082P07AtanDown * q11EdgeS002G033082P07AtanDown) = N3.frac (9647246499398184290329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P07AtanDown ^ 2) = (q11EdgeS002G033082P07AtanDown * q11EdgeS002G033082P07AtanDown) := pow_two q11EdgeS002G033082P07AtanDown
  have hBridge8 : (q11EdgeS002G033082P07AtanDown ^ 2) = N3.frac (9647246499398184290329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G033082P07AtanDown ^ 2)) = N3.frac (-9647246499398184290329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9647246499398184290329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G033082P07AtanH2 = N3.frac (1217488814993991756316160686361944250179481672895940436617816220789764562413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1d22d40ab323745c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G033082P07AtanH3 = N3.frac (143796489451394841352948323906651427548057876597199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_78b7144779a52334
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-9647246499398184290329 : Int) * (143796489451394841352948323906651427548057876597199 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1387240179485716817012896330579656257792933527772700272091375341204188471 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G033082P07AtanDown ^ 2)) * q11EdgeS002G033082P07AtanH3) = N3.frac (-1387240179485716817012896330579656257792933527772700272091375341204188471) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1387240179485716817012896330579656257792933527772700272091375341204188471 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1217488814993991756316160686361944250179481672895940436617816220789764562413 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G033082P07AtanDown ^ 2)) * q11EdgeS002G033082P07AtanH3)) = N3.frac (1217488814993991756316160686361944250179481672895940436617816220789764562413) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1217488814993991756316160686361944250179481672895940436617816220789764562413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1217488814993991756316160686361944250179481672895940436617816220789764562413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G033082P07AtanDown ^ 2)) * q11EdgeS002G033082P07AtanH3)) = q11EdgeS002G033082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G033082P07AtanDown ^ 2) 2 3 q11EdgeS002G033082P07AtanH3 q11EdgeS002G033082P07AtanH2 q11EdgeS002G033082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_9db055c38f9cefba : q11EdgeS002G033082P07AtanH1 = N3.frac (2455319611780143914569312250525318361905493578311363545779560166340604596529993836856242796778941403) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G033082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082P07AtanH1_exact : hsum (-q11EdgeS002G033082P07AtanDown ^ 2) 1 5 = q11EdgeS002G033082P07AtanH1 := by
  have hBridge1 : q11EdgeS002G033082P07AtanDown = N3.frac (-98220397573) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-98220397573 : Int) * (-98220397573 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9647246499398184290329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G033082P07AtanDown * q11EdgeS002G033082P07AtanDown) = N3.frac (9647246499398184290329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P07AtanDown ^ 2) = (q11EdgeS002G033082P07AtanDown * q11EdgeS002G033082P07AtanDown) := pow_two q11EdgeS002G033082P07AtanDown
  have hBridge8 : (q11EdgeS002G033082P07AtanDown ^ 2) = N3.frac (9647246499398184290329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G033082P07AtanDown ^ 2)) = N3.frac (-9647246499398184290329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9647246499398184290329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G033082P07AtanH1 = N3.frac (2455319611780143914569312250525318361905493578311363545779560166340604596529993836856242796778941403) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9db055c38f9cefba
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G033082P07AtanH2 = N3.frac (1217488814993991756316160686361944250179481672895940436617816220789764562413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1d22d40ab323745c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-9647246499398184290329 : Int) * (1217488814993991756316160686361944250179481672895940436617816220789764562413 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-11745414708507230596937820100514330460630145010570403509272890694059186746645998420278413632803877 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G033082P07AtanDown ^ 2)) * q11EdgeS002G033082P07AtanH2) = N3.frac (-11745414708507230596937820100514330460630145010570403509272890694059186746645998420278413632803877) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-11745414708507230596937820100514330460630145010570403509272890694059186746645998420278413632803877 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2455319611780143914569312250525318361905493578311363545779560166340604596529993836856242796778941403 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G033082P07AtanDown ^ 2)) * q11EdgeS002G033082P07AtanH2)) = N3.frac (2455319611780143914569312250525318361905493578311363545779560166340604596529993836856242796778941403) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2455319611780143914569312250525318361905493578311363545779560166340604596529993836856242796778941403 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2455319611780143914569312250525318361905493578311363545779560166340604596529993836856242796778941403 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G033082P07AtanDown ^ 2)) * q11EdgeS002G033082P07AtanH2)) = q11EdgeS002G033082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G033082P07AtanDown ^ 2) 1 4 q11EdgeS002G033082P07AtanH2 q11EdgeS002G033082P07AtanH1 q11EdgeS002G033082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_cf1b517f06b9359d : q11EdgeS002G033082P07AtanH0 = N3.frac (8923808754041488560923067425895721686472520354511646055910650205293182199685029357966452092656266628155957851838924633956253) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G033082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082P07AtanH0_exact : hsum (-q11EdgeS002G033082P07AtanDown ^ 2) 0 6 = q11EdgeS002G033082P07AtanH0 := by
  have hBridge1 : q11EdgeS002G033082P07AtanDown = N3.frac (-98220397573) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-98220397573 : Int) * (-98220397573 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9647246499398184290329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G033082P07AtanDown * q11EdgeS002G033082P07AtanDown) = N3.frac (9647246499398184290329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P07AtanDown ^ 2) = (q11EdgeS002G033082P07AtanDown * q11EdgeS002G033082P07AtanDown) := pow_two q11EdgeS002G033082P07AtanDown
  have hBridge8 : (q11EdgeS002G033082P07AtanDown ^ 2) = N3.frac (9647246499398184290329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G033082P07AtanDown ^ 2)) = N3.frac (-9647246499398184290329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9647246499398184290329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G033082P07AtanH0 = N3.frac (8923808754041488560923067425895721686472520354511646055910650205293182199685029357966452092656266628155957851838924633956253) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cf1b517f06b9359d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G033082P07AtanH1 = N3.frac (2455319611780143914569312250525318361905493578311363545779560166340604596529993836856242796778941403) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9db055c38f9cefba
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-9647246499398184290329 : Int) * (2455319611780143914569312250525318361905493578311363545779560166340604596529993836856242796778941403 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-23687073529649702234692505094714458079910217641613416047584465120161810603325381425269056459410957769446639046645430591587 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G033082P07AtanDown ^ 2)) * q11EdgeS002G033082P07AtanH1) = N3.frac (-23687073529649702234692505094714458079910217641613416047584465120161810603325381425269056459410957769446639046645430591587) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-23687073529649702234692505094714458079910217641613416047584465120161810603325381425269056459410957769446639046645430591587 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8923808754041488560923067425895721686472520354511646055910650205293182199685029357966452092656266628155957851838924633956253 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G033082P07AtanDown ^ 2)) * q11EdgeS002G033082P07AtanH1)) = N3.frac (8923808754041488560923067425895721686472520354511646055910650205293182199685029357966452092656266628155957851838924633956253) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8923808754041488560923067425895721686472520354511646055910650205293182199685029357966452092656266628155957851838924633956253 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8923808754041488560923067425895721686472520354511646055910650205293182199685029357966452092656266628155957851838924633956253 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G033082P07AtanDown ^ 2)) * q11EdgeS002G033082P07AtanH1)) = q11EdgeS002G033082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G033082P07AtanDown ^ 2) 0 5 q11EdgeS002G033082P07AtanH1 q11EdgeS002G033082P07AtanH0 q11EdgeS002G033082P07AtanH1_exact hBridge33
theorem q11EdgeS002G033082P07AtanP0_exact : (q11EdgeS002G033082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G033082P07AtanP0 := by
  have hBridge1 : q11EdgeS002G033082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G033082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_284ae4511c63b4f6 : q11EdgeS002G033082P07AtanP1 = N3.frac (9647246499398184290329) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G033082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082P07AtanP1_exact : (q11EdgeS002G033082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G033082P07AtanP1 := by
  have hBridge1 : q11EdgeS002G033082P07AtanP1 = N3.frac (9647246499398184290329) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_284ae4511c63b4f6
  have hBridge2 : q11EdgeS002G033082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G033082P07AtanDown = N3.frac (-98220397573) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-98220397573 : Int) * (-98220397573 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9647246499398184290329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G033082P07AtanDown * q11EdgeS002G033082P07AtanDown) = N3.frac (9647246499398184290329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082P07AtanDown ^ 2) = (q11EdgeS002G033082P07AtanDown * q11EdgeS002G033082P07AtanDown) := pow_two q11EdgeS002G033082P07AtanDown
  have hBridge10 : (q11EdgeS002G033082P07AtanDown ^ 2) = N3.frac (9647246499398184290329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (9647246499398184290329 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9647246499398184290329 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G033082P07AtanP0 * (q11EdgeS002G033082P07AtanDown ^ 2)) = N3.frac (9647246499398184290329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9647246499398184290329 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (9647246499398184290329 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G033082P07AtanP0 * (q11EdgeS002G033082P07AtanDown ^ 2)) = q11EdgeS002G033082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082P07AtanDown ^ 2) 0 q11EdgeS002G033082P07AtanP0 q11EdgeS002G033082P07AtanP1 q11EdgeS002G033082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_1419bc3f19ebcdaf : q11EdgeS002G033082P07AtanP2 = N3.frac (93069365020150521002825040345406809362928241) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G033082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082P07AtanP2_exact : (q11EdgeS002G033082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G033082P07AtanP2 := by
  have hBridge1 : q11EdgeS002G033082P07AtanP2 = N3.frac (93069365020150521002825040345406809362928241) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1419bc3f19ebcdaf
  have hBridge2 : q11EdgeS002G033082P07AtanP1 = N3.frac (9647246499398184290329) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_284ae4511c63b4f6
  have hBridge3 : q11EdgeS002G033082P07AtanDown = N3.frac (-98220397573) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-98220397573 : Int) * (-98220397573 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9647246499398184290329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G033082P07AtanDown * q11EdgeS002G033082P07AtanDown) = N3.frac (9647246499398184290329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082P07AtanDown ^ 2) = (q11EdgeS002G033082P07AtanDown * q11EdgeS002G033082P07AtanDown) := pow_two q11EdgeS002G033082P07AtanDown
  have hBridge10 : (q11EdgeS002G033082P07AtanDown ^ 2) = N3.frac (9647246499398184290329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9647246499398184290329 : Int) * (9647246499398184290329 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (93069365020150521002825040345406809362928241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G033082P07AtanP1 * (q11EdgeS002G033082P07AtanDown ^ 2)) = N3.frac (93069365020150521002825040345406809362928241) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (93069365020150521002825040345406809362928241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (93069365020150521002825040345406809362928241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G033082P07AtanP1 * (q11EdgeS002G033082P07AtanDown ^ 2)) = q11EdgeS002G033082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082P07AtanDown ^ 2) 1 q11EdgeS002G033082P07AtanP1 q11EdgeS002G033082P07AtanP2 q11EdgeS002G033082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_19c7ebefb906b1ac : q11EdgeS002G033082P07AtanP3 = N3.frac (897863105891858937259449131572029090451356496796460033243937281289) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G033082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082P07AtanP3_exact : (q11EdgeS002G033082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G033082P07AtanP3 := by
  have hBridge1 : q11EdgeS002G033082P07AtanP3 = N3.frac (897863105891858937259449131572029090451356496796460033243937281289) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_19c7ebefb906b1ac
  have hBridge2 : q11EdgeS002G033082P07AtanP2 = N3.frac (93069365020150521002825040345406809362928241) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1419bc3f19ebcdaf
  have hBridge3 : q11EdgeS002G033082P07AtanDown = N3.frac (-98220397573) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-98220397573 : Int) * (-98220397573 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9647246499398184290329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G033082P07AtanDown * q11EdgeS002G033082P07AtanDown) = N3.frac (9647246499398184290329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082P07AtanDown ^ 2) = (q11EdgeS002G033082P07AtanDown * q11EdgeS002G033082P07AtanDown) := pow_two q11EdgeS002G033082P07AtanDown
  have hBridge10 : (q11EdgeS002G033082P07AtanDown ^ 2) = N3.frac (9647246499398184290329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (93069365020150521002825040345406809362928241 : Int) * (9647246499398184290329 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (897863105891858937259449131572029090451356496796460033243937281289 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G033082P07AtanP2 * (q11EdgeS002G033082P07AtanDown ^ 2)) = N3.frac (897863105891858937259449131572029090451356496796460033243937281289) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (897863105891858937259449131572029090451356496796460033243937281289 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (897863105891858937259449131572029090451356496796460033243937281289 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G033082P07AtanP2 * (q11EdgeS002G033082P07AtanDown ^ 2)) = q11EdgeS002G033082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082P07AtanDown ^ 2) 2 q11EdgeS002G033082P07AtanP2 q11EdgeS002G033082P07AtanP3 q11EdgeS002G033082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_2623621139c05c96 : q11EdgeS002G033082P07AtanP4 = N3.frac (8661906705254017388710222918778077897787487045048470508278279550187532371302846115354081) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G033082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082P07AtanP4_exact : (q11EdgeS002G033082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G033082P07AtanP4 := by
  have hBridge1 : q11EdgeS002G033082P07AtanP4 = N3.frac (8661906705254017388710222918778077897787487045048470508278279550187532371302846115354081) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2623621139c05c96
  have hBridge2 : q11EdgeS002G033082P07AtanP3 = N3.frac (897863105891858937259449131572029090451356496796460033243937281289) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_19c7ebefb906b1ac
  have hBridge3 : q11EdgeS002G033082P07AtanDown = N3.frac (-98220397573) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-98220397573 : Int) * (-98220397573 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9647246499398184290329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G033082P07AtanDown * q11EdgeS002G033082P07AtanDown) = N3.frac (9647246499398184290329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082P07AtanDown ^ 2) = (q11EdgeS002G033082P07AtanDown * q11EdgeS002G033082P07AtanDown) := pow_two q11EdgeS002G033082P07AtanDown
  have hBridge10 : (q11EdgeS002G033082P07AtanDown ^ 2) = N3.frac (9647246499398184290329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (897863105891858937259449131572029090451356496796460033243937281289 : Int) * (9647246499398184290329 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (8661906705254017388710222918778077897787487045048470508278279550187532371302846115354081 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G033082P07AtanP3 * (q11EdgeS002G033082P07AtanDown ^ 2)) = N3.frac (8661906705254017388710222918778077897787487045048470508278279550187532371302846115354081) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8661906705254017388710222918778077897787487045048470508278279550187532371302846115354081 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (8661906705254017388710222918778077897787487045048470508278279550187532371302846115354081 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G033082P07AtanP3 * (q11EdgeS002G033082P07AtanDown ^ 2)) = q11EdgeS002G033082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082P07AtanDown ^ 2) 3 q11EdgeS002G033082P07AtanP3 q11EdgeS002G033082P07AtanP4 q11EdgeS002G033082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_0f8e158580fa0ed3 : q11EdgeS002G033082P07AtanP5 = N3.frac (83563549140375479333247397668291179206920654196924903124581289391035639124837046171216346378192578213538982649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G033082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082P07AtanP5_exact : (q11EdgeS002G033082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G033082P07AtanP5 := by
  have hBridge1 : q11EdgeS002G033082P07AtanP5 = N3.frac (83563549140375479333247397668291179206920654196924903124581289391035639124837046171216346378192578213538982649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0f8e158580fa0ed3
  have hBridge2 : q11EdgeS002G033082P07AtanP4 = N3.frac (8661906705254017388710222918778077897787487045048470508278279550187532371302846115354081) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2623621139c05c96
  have hBridge3 : q11EdgeS002G033082P07AtanDown = N3.frac (-98220397573) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-98220397573 : Int) * (-98220397573 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9647246499398184290329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G033082P07AtanDown * q11EdgeS002G033082P07AtanDown) = N3.frac (9647246499398184290329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082P07AtanDown ^ 2) = (q11EdgeS002G033082P07AtanDown * q11EdgeS002G033082P07AtanDown) := pow_two q11EdgeS002G033082P07AtanDown
  have hBridge10 : (q11EdgeS002G033082P07AtanDown ^ 2) = N3.frac (9647246499398184290329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8661906705254017388710222918778077897787487045048470508278279550187532371302846115354081 : Int) * (9647246499398184290329 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (83563549140375479333247397668291179206920654196924903124581289391035639124837046171216346378192578213538982649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G033082P07AtanP4 * (q11EdgeS002G033082P07AtanDown ^ 2)) = N3.frac (83563549140375479333247397668291179206920654196924903124581289391035639124837046171216346378192578213538982649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (83563549140375479333247397668291179206920654196924903124581289391035639124837046171216346378192578213538982649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (83563549140375479333247397668291179206920654196924903124581289391035639124837046171216346378192578213538982649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G033082P07AtanP4 * (q11EdgeS002G033082P07AtanDown ^ 2)) = q11EdgeS002G033082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082P07AtanDown ^ 2) 4 q11EdgeS002G033082P07AtanP4 q11EdgeS002G033082P07AtanP5 q11EdgeS002G033082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_62f914bc73321314 : q11EdgeS002G033082P07AtanP6 = N3.frac (806158156921775495054950739695185163052081450310711689971345962883342886922752920160038438036044067627672485958239842276668709501521) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G033082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082P07AtanP6_exact : (q11EdgeS002G033082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G033082P07AtanP6 := by
  have hBridge1 : q11EdgeS002G033082P07AtanP6 = N3.frac (806158156921775495054950739695185163052081450310711689971345962883342886922752920160038438036044067627672485958239842276668709501521) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_62f914bc73321314
  have hBridge2 : q11EdgeS002G033082P07AtanP5 = N3.frac (83563549140375479333247397668291179206920654196924903124581289391035639124837046171216346378192578213538982649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0f8e158580fa0ed3
  have hBridge3 : q11EdgeS002G033082P07AtanDown = N3.frac (-98220397573) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-98220397573 : Int) * (-98220397573 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9647246499398184290329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G033082P07AtanDown * q11EdgeS002G033082P07AtanDown) = N3.frac (9647246499398184290329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082P07AtanDown ^ 2) = (q11EdgeS002G033082P07AtanDown * q11EdgeS002G033082P07AtanDown) := pow_two q11EdgeS002G033082P07AtanDown
  have hBridge10 : (q11EdgeS002G033082P07AtanDown ^ 2) = N3.frac (9647246499398184290329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (83563549140375479333247397668291179206920654196924903124581289391035639124837046171216346378192578213538982649 : Int) * (9647246499398184290329 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (806158156921775495054950739695185163052081450310711689971345962883342886922752920160038438036044067627672485958239842276668709501521 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G033082P07AtanP5 * (q11EdgeS002G033082P07AtanDown ^ 2)) = N3.frac (806158156921775495054950739695185163052081450310711689971345962883342886922752920160038438036044067627672485958239842276668709501521) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (806158156921775495054950739695185163052081450310711689971345962883342886922752920160038438036044067627672485958239842276668709501521 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (806158156921775495054950739695185163052081450310711689971345962883342886922752920160038438036044067627672485958239842276668709501521 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G033082P07AtanP5 * (q11EdgeS002G033082P07AtanDown ^ 2)) = q11EdgeS002G033082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082P07AtanDown ^ 2) 5 q11EdgeS002G033082P07AtanP5 q11EdgeS002G033082P07AtanP6 q11EdgeS002G033082P07AtanP5_exact hBridge19
def q11EdgeS002G033082P07AtanSeries : QI := ⟨((-13775105938191474729991304875406185069291225586611255764896192861395976979842106489632702145643797744247441678499003090170199806531038588788603944464566475689917 : Rat) / (45045 * 2 ^ 520)), ((-13775105938050306841001791559526472573206248305138336795507677188837799173875836969709940061071179239518902607794876777090619405772830071450353313382535949578307 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G033082P07AtanShifted : QI := ⟨((2298510972509657002423122452305729469126401745379851655010900735975514370711300355804971640933619189589527749106338093449503290496015106539871916640370513131119035883344690899 : Rat) / (4295825958251953125 * 2 ^ 520)), ((2298510972523119821455671178051912464989013230190446244898559559527944809528557581455928259935843722822826982516002393749007829328187287916189207044831206712904943352557535533 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS002G033082P07AtanPositive : QI := ⟨((20862862005937377108517297449813485991940419583741480312989222767144672344656144071152677687764043628663849843481850700661221386131544807490914564933783737430579976379588476627 : Rat) / (4295825958251953125 * 2 ^ 520)), ((20862862005950839927623571115526009843070403133498874504782680911179107710194538726641579480195792444559507527545925177340156770306979960566536950998799134777409475611433042221 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS002G033082P07AtanValue : QI := ⟨((1555712312189 : Rat) / 1099511627776), ((1555712312191 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_82fd0196767264b1 : q11EdgeS002G033082P07AtanSeries.lo = N3.frac (-13775105938191474729991304875406185069291225586611255764896192861395976979842106489632702145643797744247441678499003090170199806531038588788603944464566475689917) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G033082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4b41a73ed17f34eb : q11EdgeS002G033082P07AtanSeries.hi = N3.frac (-13775105938050306841001791559526472573206248305138336795507677188837799173875836969709940061071179239518902607794876777090619405772830071450353313382535949578307) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G033082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082P07AtanSeries_exact : atser q11EdgeS002G033082P07AtanRatio = q11EdgeS002G033082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G033082P07AtanRatio q11EdgeS002G033082P07AtanDown q11EdgeS002G033082P07AtanUp q11EdgeS002G033082P07AtanH0 q11EdgeS002G033082P07AtanP6 q11EdgeS002G033082P07AtanSeries
    q11EdgeS002G033082P07AtanDown_exact q11EdgeS002G033082P07AtanUp_exact q11EdgeS002G033082P07AtanH0_exact q11EdgeS002G033082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G033082P07AtanDown = N3.frac (-98220397573) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G033082P07AtanUp = N3.frac (-24555099393) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G033082P07AtanH0 = N3.frac (8923808754041488560923067425895721686472520354511646055910650205293182199685029357966452092656266628155957851838924633956253) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cf1b517f06b9359d
  have hBridge7 : q11EdgeS002G033082P07AtanP6 = N3.frac (806158156921775495054950739695185163052081450310711689971345962883342886922752920160038438036044067627672485958239842276668709501521) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_62f914bc73321314
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-98220397573 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98220397572 rfl
  have hBridge11 : q11EdgeS002G033082P07AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-98220397573 : Int) * (8923808754041488560923067425895721686472520354511646055910650205293182199685029357966452092656266628155957851838924633956253 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-876500043687372776990595314438163499685089005159468779870201449728830424679390258915641859336956341847370336056250206703966665549373969 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G033082P07AtanDown * q11EdgeS002G033082P07AtanH0) = N3.frac (-876500043687372776990595314438163499685089005159468779870201449728830424679390258915641859336956341847370336056250206703966665549373969) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS002G033082P07AtanDown) = N3.frac (98220397573) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-98220397573) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (98220397573 : Int) * (806158156921775495054950739695185163052081450310711689971345962883342886922752920160038438036044067627672485958239842276668709501521 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (79181174679573710985346157134791519548826270154696546569564317452330439772834374357765702170862173626538090507451577183703214109248235268208533 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS002G033082P07AtanDown) * q11EdgeS002G033082P07AtanP6) = N3.frac (79181174679573710985346157134791519548826270154696546569564317452330439772834374357765702170862173626538090507451577183703214109248235268208533) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (79181174679573710985346157134791519548826270154696546569564317452330439772834374357765702170862173626538090507451577183703214109248235268208533 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (79181174679573710985346157134791519548826270154696546569564317452330439772834374357765702170862173626538090507451577183703214109248235268208533 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS002G033082P07AtanDown) * q11EdgeS002G033082P07AtanP6) / (13 : Rat)) = N3.frac (79181174679573710985346157134791519548826270154696546569564317452330439772834374357765702170862173626538090507451577183703214109248235268208533) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-876500043687372776990595314438163499685089005159468779870201449728830424679390258915641859336956341847370336056250206703966665549373969 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (79181174679573710985346157134791519548826270154696546569564317452330439772834374357765702170862173626538090507451577183703214109248235268208533 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-13775105938191474729991304875406185069291225586611255764896192861395976979842106489632702145643797744247441678499003090170199806531038588788603944464566475689917 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS002G033082P07AtanDown * q11EdgeS002G033082P07AtanH0) - (((-q11EdgeS002G033082P07AtanDown) * q11EdgeS002G033082P07AtanP6) / (13 : Rat))) = N3.frac (-13775105938191474729991304875406185069291225586611255764896192861395976979842106489632702145643797744247441678499003090170199806531038588788603944464566475689917) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-876500043687372776990595314438163499685089005159468779870201449728830424679390258915641859336956341847370336056250206703966665549373969 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (79181174679573710985346157134791519548826270154696546569564317452330439772834374357765702170862173626538090507451577183703214109248235268208533 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-13775105938190926004450775429589056620422281481380782398844020814328249899122161839685076403429498427931397603635771181202983167101155525514826854194157790556227 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS002G033082P07AtanDown * q11EdgeS002G033082P07AtanH0) + (((-q11EdgeS002G033082P07AtanDown) * q11EdgeS002G033082P07AtanP6) / (13 : Rat))) = N3.frac (-13775105938190926004450775429589056620422281481380782398844020814328249899122161839685076403429498427931397603635771181202983167101155525514826854194157790556227) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-24555099393 : Int) * 1099511627776 - (-98220397573 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS002G033082P07AtanUp - q11EdgeS002G033082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-13775105938190926004450775429589056620422281481380782398844020814328249899122161839685076403429498427931397603635771181202983167101155525514826854194157790556227 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-13775105938050306841001791559526472573206248305138336795507677188837799173875836969709940061071179239518902607794876777090619405772830071450353313382535949578307 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS002G033082P07AtanDown * q11EdgeS002G033082P07AtanH0) + (((-q11EdgeS002G033082P07AtanDown) * q11EdgeS002G033082P07AtanP6) / (13 : Rat))) + (q11EdgeS002G033082P07AtanUp - q11EdgeS002G033082P07AtanDown)) = N3.frac (-13775105938050306841001791559526472573206248305138336795507677188837799173875836969709940061071179239518902607794876777090619405772830071450353313382535949578307) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS002G033082P07AtanSeries.lo = N3.frac (-13775105938191474729991304875406185069291225586611255764896192861395976979842106489632702145643797744247441678499003090170199806531038588788603944464566475689917) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_82fd0196767264b1
  have hBridge53 : q11EdgeS002G033082P07AtanSeries.hi = N3.frac (-13775105938050306841001791559526472573206248305138336795507677188837799173875836969709940061071179239518902607794876777090619405772830071450353313382535949578307) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4b41a73ed17f34eb
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-13775105938191474729991304875406185069291225586611255764896192861395976979842106489632702145643797744247441678499003090170199806531038588788603944464566475689917 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-13775105938191474729991304875406185069291225586611255764896192861395976979842106489632702145643797744247441678499003090170199806531038588788603944464566475689917 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS002G033082P07AtanDown * q11EdgeS002G033082P07AtanH0) - (((-q11EdgeS002G033082P07AtanDown) * q11EdgeS002G033082P07AtanP6) / (13 : Rat))) = q11EdgeS002G033082P07AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-13775105938050306841001791559526472573206248305138336795507677188837799173875836969709940061071179239518902607794876777090619405772830071450353313382535949578307 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-13775105938050306841001791559526472573206248305138336795507677188837799173875836969709940061071179239518902607794876777090619405772830071450353313382535949578307 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS002G033082P07AtanDown * q11EdgeS002G033082P07AtanH0) + (((-q11EdgeS002G033082P07AtanDown) * q11EdgeS002G033082P07AtanP6) / (13 : Rat))) + (q11EdgeS002G033082P07AtanUp - q11EdgeS002G033082P07AtanDown)) = q11EdgeS002G033082P07AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_5f54d86490ecf8ee : q11EdgeS002G033082P07AtanShifted.lo = N3.frac (2298510972509657002423122452305729469126401745379851655010900735975514370711300355804971640933619189589527749106338093449503290496015106539871916640370513131119035883344690899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G033082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e9561ad84c6b5318 : q11EdgeS002G033082P07AtanShifted.hi = N3.frac (2298510972523119821455671178051912464989013230190446244898559559527944809528557581455928259935843722822826982516002393749007829328187287916189207044831206712904943352557535533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G033082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082P07AtanShifted_exact : atanS q11EdgeS002G033082P07AtanReduced = q11EdgeS002G033082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G033082P07AtanReduced q11EdgeS002G033082P07AtanRatio q11EdgeS002G033082P07AtanIndex q11EdgeS002G033082P07AtanSeries q11EdgeS002G033082P07AtanShifted
    q11EdgeS002G033082P07AtanIndex_exact q11EdgeS002G033082P07AtanRatio_exact q11EdgeS002G033082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G033082P07AtanSeries.lo = N3.frac (-13775105938191474729991304875406185069291225586611255764896192861395976979842106489632702145643797744247441678499003090170199806531038588788603944464566475689917) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_82fd0196767264b1
  have hBridge9 : q11EdgeS002G033082P07AtanSeries.hi = N3.frac (-13775105938050306841001791559526472573206248305138336795507677188837799173875836969709940061071179239518902607794876777090619405772830071450353313382535949578307) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4b41a73ed17f34eb
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-13775105938191474729991304875406185069291225586611255764896192861395976979842106489632702145643797744247441678499003090170199806531038588788603944464566475689917 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2298510972509657002423122452305729469126401745379851655010900735975514370711300355804971640933619189589527749106338093449503290496015106539871916640370513131119035883344690899 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS002G033082P07AtanSeries.lo) = N3.frac (2298510972509657002423122452305729469126401745379851655010900735975514370711300355804971640933619189589527749106338093449503290496015106539871916640370513131119035883344690899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-13775105938050306841001791559526472573206248305138336795507677188837799173875836969709940061071179239518902607794876777090619405772830071450353313382535949578307 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2298510972523119821455671178051912464989013230190446244898559559527944809528557581455928259935843722822826982516002393749007829328187287916189207044831206712904943352557535533 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS002G033082P07AtanSeries.hi) = N3.frac (2298510972523119821455671178051912464989013230190446244898559559527944809528557581455928259935843722822826982516002393749007829328187287916189207044831206712904943352557535533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G033082P07AtanShifted.lo = N3.frac (2298510972509657002423122452305729469126401745379851655010900735975514370711300355804971640933619189589527749106338093449503290496015106539871916640370513131119035883344690899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5f54d86490ecf8ee
  have hBridge21 : q11EdgeS002G033082P07AtanShifted.hi = N3.frac (2298510972523119821455671178051912464989013230190446244898559559527944809528557581455928259935843722822826982516002393749007829328187287916189207044831206712904943352557535533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e9561ad84c6b5318
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (2298510972509657002423122452305729469126401745379851655010900735975514370711300355804971640933619189589527749106338093449503290496015106539871916640370513131119035883344690899 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2298510972509657002423122452305729469126401745379851655010900735975514370711300355804971640933619189589527749106338093449503290496015106539871916640370513131119035883344690899 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS002G033082P07AtanSeries.lo) = q11EdgeS002G033082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (2298510972523119821455671178051912464989013230190446244898559559527944809528557581455928259935843722822826982516002393749007829328187287916189207044831206712904943352557535533 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2298510972523119821455671178051912464989013230190446244898559559527944809528557581455928259935843722822826982516002393749007829328187287916189207044831206712904943352557535533 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS002G033082P07AtanSeries.hi) = q11EdgeS002G033082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G033082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_0facabd29d504518 : q11EdgeS002G033082P07AtanPositive.lo = N3.frac (20862862005937377108517297449813485991940419583741480312989222767144672344656144071152677687764043628663849843481850700661221386131544807490914564933783737430579976379588476627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G033082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_731706cb616dbd6c : q11EdgeS002G033082P07AtanPositive.hi = N3.frac (20862862005950839927623571115526009843070403133498874504782680911179107710194538726641579480195792444559507527545925177340156770306979960566536950998799134777409475611433042221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G033082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082P07AtanPositive_exact : atanP q11EdgeS002G033082P07AtanMagnitude = q11EdgeS002G033082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G033082P07AtanMagnitude q11EdgeS002G033082P07AtanReduced q11EdgeS002G033082P07AtanShifted q11EdgeS002G033082P07AtanPositive
    q11EdgeS002G033082P07AtanReduced_exact q11EdgeS002G033082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G033082P07AtanMagnitude = N3.frac (24255506946358151) (3811977832031250) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3811977832031250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3811977832031249 rfl
  have hInt7 : (1 : Int) * 3811977832031250 < (24255506946358151 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20443529114326900 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G033082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G033082P07AtanShifted.lo = N3.frac (2298510972509657002423122452305729469126401745379851655010900735975514370711300355804971640933619189589527749106338093449503290496015106539871916640370513131119035883344690899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5f54d86490ecf8ee
  have hBridge24 : q11EdgeS002G033082P07AtanShifted.hi = N3.frac (2298510972523119821455671178051912464989013230190446244898559559527944809528557581455928259935843722822826982516002393749007829328187287916189207044831206712904943352557535533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e9561ad84c6b5318
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2298510972523119821455671178051912464989013230190446244898559559527944809528557581455928259935843722822826982516002393749007829328187287916189207044831206712904943352557535533 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (20862862005937377108517297449813485991940419583741480312989222767144672344656144071152677687764043628663849843481850700661221386131544807490914564933783737430579976379588476627 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G033082P07AtanShifted.hi) = N3.frac (20862862005937377108517297449813485991940419583741480312989222767144672344656144071152677687764043628663849843481850700661221386131544807490914564933783737430579976379588476627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2298510972509657002423122452305729469126401745379851655010900735975514370711300355804971640933619189589527749106338093449503290496015106539871916640370513131119035883344690899 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (20862862005950839927623571115526009843070403133498874504782680911179107710194538726641579480195792444559507527545925177340156770306979960566536950998799134777409475611433042221 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G033082P07AtanShifted.lo) = N3.frac (20862862005950839927623571115526009843070403133498874504782680911179107710194538726641579480195792444559507527545925177340156770306979960566536950998799134777409475611433042221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G033082P07AtanPositive.lo = N3.frac (20862862005937377108517297449813485991940419583741480312989222767144672344656144071152677687764043628663849843481850700661221386131544807490914564933783737430579976379588476627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0facabd29d504518
  have hBridge46 : q11EdgeS002G033082P07AtanPositive.hi = N3.frac (20862862005950839927623571115526009843070403133498874504782680911179107710194538726641579480195792444559507527545925177340156770306979960566536950998799134777409475611433042221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_731706cb616dbd6c
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (20862862005937377108517297449813485991940419583741480312989222767144672344656144071152677687764043628663849843481850700661221386131544807490914564933783737430579976379588476627 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (20862862005937377108517297449813485991940419583741480312989222767144672344656144071152677687764043628663849843481850700661221386131544807490914564933783737430579976379588476627 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G033082P07AtanShifted.hi) = q11EdgeS002G033082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (20862862005950839927623571115526009843070403133498874504782680911179107710194538726641579480195792444559507527545925177340156770306979960566536950998799134777409475611433042221 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (20862862005950839927623571115526009843070403133498874504782680911179107710194538726641579480195792444559507527545925177340156770306979960566536950998799134777409475611433042221 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G033082P07AtanShifted.lo) = q11EdgeS002G033082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G033082P07AtanValue_exact : atanI q11EdgeS002G033082P07AtanArgument = q11EdgeS002G033082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G033082P07AtanArgument q11EdgeS002G033082P07AtanMagnitude q11EdgeS002G033082P07AtanPositive q11EdgeS002G033082P07AtanValue
    q11EdgeS002G033082P07AtanMagnitude_exact q11EdgeS002G033082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G033082P07AtanArgument = N3.frac (24255506946358151) (3811977832031250) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3811977832031250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3811977832031249 rfl
  have hInt7 : (0 : Int) * 3811977832031250 ≤ (24255506946358151 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24255506946358151 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G033082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G033082P07AtanPositive.lo = N3.frac (20862862005937377108517297449813485991940419583741480312989222767144672344656144071152677687764043628663849843481850700661221386131544807490914564933783737430579976379588476627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0facabd29d504518
  have hBridge10 : q11EdgeS002G033082P07AtanPositive.hi = N3.frac (20862862005950839927623571115526009843070403133498874504782680911179107710194538726641579480195792444559507527545925177340156770306979960566536950998799134777409475611433042221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_731706cb616dbd6c
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1555712312189 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (20862862005937377108517297449813485991940419583741480312989222767144672344656144071152677687764043628663849843481850700661221386131544807490914564933783737430579976379588476627 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 8000524965974919270182459296226386271041260140594002403828636427481738876798196395296354904936635574672268158385482859520167618634044937053674325483013340872957197164899991552 rfl
  have hInt13 : (20862862005937377108517297449813485991940419583741480312989222767144672344656144071152677687764043628663849843481850700661221386131544807490914564933783737430579976379588476627 : Int) * 1099511627776 < ((1555712312189 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 6744463027293251783291953693133534110118603955806982940398849540107295809106660137175335225945399701213900910267111480340851513476895815955044027043330851127042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS002G033082P07AtanPositive.lo) = N3.frac (1555712312189) 1099511627776 := root129_rdn_cert (1555712312189 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1555712312191 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (20862862005950839927623571115526009843070403133498874504782680911179107710194538726641579480195792444559507527545925177340156770306979960566536950998799134777409475611433042221 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 8058063122699539938007624732018975643736573755106121795027043020074586473394482762060882721849723874158962025884483305115765197832406710695134876272603482013317128443444330495 rfl
  have hInt17 : (20862862005950839927623571115526009843070403133498874504782680911179107710194538726641579480195792444559507527545925177340156770306979960566536950998799134777409475611433042221 : Int) * 1099511627776 ≤ (1555712312191 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 6686924870568631115466788257340944737423290341294863549200442947514448212510373770410807409032311401727207042768111034745253934278534042313583476253740709986682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS002G033082P07AtanPositive.hi) = N3.frac (1555712312191) 1099511627776 := root129_rup_cert (1555712312191 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G033082P07AtanValue.lo = N3.frac (1555712312189) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G033082P07AtanValue.hi = N3.frac (1555712312191) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1555712312189 : Int) * 1099511627776 = (1555712312189 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G033082P07AtanPositive.lo) = q11EdgeS002G033082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1555712312191 : Int) * 1099511627776 = (1555712312191 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G033082P07AtanPositive.hi) = q11EdgeS002G033082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G033082P07 : EV := ⟨⟨((-92397240781 : Rat) / 137438953472), ((-739177926245 : Rat) / 1099511627776)⟩, ⟨((67333005785 : Rat) / 274877906944), ((538664046283 : Rat) / 2199023255552)⟩, ⟨((1555712312189 : Rat) / 1099511627776), ((1555712312191 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G033082P07AtU_exact : edge q11EdgeS002G033082P07U q11EdgeS002G033082Y = q11EdgeS002G033082P07 := by
  refine q11Edge082_exact q11EdgeS002G033082P07U q11EdgeS002G033082Y q11EdgeS002G033082P07LogArgument q11EdgeS002G033082P07AtanArgument q11EdgeS002G033082P07LogValue q11EdgeS002G033082P07AtanValue q11EdgeS002G033082P07
    q11EdgeS002G033082P07LogArgument_exact q11EdgeS002G033082P07AtanArgument_exact q11EdgeS002G033082P07LogValue_exact q11EdgeS002G033082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G033082P07U = N3.frac (24255506946358151) (19218764272370000) := rfl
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
  have hInt18 : (0 : Int) * 19218764272370000 ≤ (24255506946358151 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24255506946358151 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G033082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15375011417896 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15375011417895 rfl
  have hInt22 : (0 : Int) * 15375011417896 ≤ (3049582265625 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3049582265625 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G033082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G033082P07LogValue.lo = N3.frac (67333005785) (137438953472) := rfl
  have hBridge25 : q11EdgeS002G033082P07LogValue.hi = N3.frac (538664046283) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (67333005785 : Int) * (274877906944 : Int) = (67333005785 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082P07LogValue.lo) = N3.frac (67333005785) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (538664046283 : Int) * (2199023255552 : Int) = (538664046283 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082P07LogValue.hi) = N3.frac (538664046283) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G033082P07AtanValue.lo = N3.frac (1555712312189) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G033082P07AtanValue.hi = N3.frac (1555712312191) (1099511627776) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((67333005785 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-207544901159 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082P07LogValue.lo) - (1 : Rat)) = N3.frac (-207544901159) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5282813697239192730337280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (24255506946358151 : Int) * (-207544901159 : Int) * (5282813697239192730337280000 : Int) = (-5034106791743340364308997009 : Int) * 19218764272370000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS002G033082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082P07LogValue.lo) - (1 : Rat))) = N3.frac (-5034106791743340364308997009) (5282813697239192730337280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15375011417896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (16905003831165416737079296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (3049582265625 : Int) * (1555712312189 : Int) * (16905003831165416737079296 : Int) = (4744272677666037923203125 : Int) * 15375011417896 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G033082Y * q11EdgeS002G033082P07AtanValue.lo) = N3.frac (4744272677666037923203125) (16905003831165416737079296) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5282813697239192730337280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (16905003831165416737079296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (10565627394478385460674560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-5034106791743340364308997009 : Int) * 16905003831165416737079296 + (4744272677666037923203125 : Int) * 5282813697239192730337280000) * (10565627394478385460674560000 : Int) = (-7103043159945407026616040893 : Int) * 5282813697239192730337280000 * 16905003831165416737079296 := rfl
  have hBridge57 : ((q11EdgeS002G033082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS002G033082Y * q11EdgeS002G033082P07AtanValue.lo)) = N3.frac (-7103043159945407026616040893) (10565627394478385460674560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((538664046283 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1660359209269 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082P07LogValue.hi) - (1 : Rat)) = N3.frac (-1660359209269) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (42262509577913541842698240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (24255506946358151 : Int) * (-1660359209269 : Int) * (42262509577913541842698240000 : Int) = (-40272854333873956393632901619 : Int) * 19218764272370000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G033082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082P07LogValue.hi) - (1 : Rat))) = N3.frac (-40272854333873956393632901619) (42262509577913541842698240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15375011417896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (16905003831165416737079296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (3049582265625 : Int) * (1555712312191 : Int) * (16905003831165416737079296 : Int) = (4744272677672137087734375 : Int) * 15375011417896 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G033082Y * q11EdgeS002G033082P07AtanValue.hi) = N3.frac (4744272677672137087734375) (16905003831165416737079296) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (42262509577913541842698240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (16905003831165416737079296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (42262509577913541842698240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-40272854333873956393632901619 : Int) * 16905003831165416737079296 + (4744272677672137087734375 : Int) * 42262509577913541842698240000) * (42262509577913541842698240000 : Int) = (-28412172639693613674296964119 : Int) * 42262509577913541842698240000 * 16905003831165416737079296 := rfl
  have hBridge77 : ((q11EdgeS002G033082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS002G033082Y * q11EdgeS002G033082P07AtanValue.hi)) = N3.frac (-28412172639693613674296964119) (42262509577913541842698240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (10565627394478385460674560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-739177926248 : Int) * 10565627394478385460674560000 ≤ (-7103043159945407026616040893 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4835207351144136794840236032 rfl
  have hInt80 : (-7103043159945407026616040893 : Int) * 1099511627776 < ((-739177926248 : Int)+1) * 10565627394478385460674560000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5730420043334248665834323967 rfl
  have hBridge81 : (rdn ((q11EdgeS002G033082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS002G033082Y * q11EdgeS002G033082P07AtanValue.lo))) = N3.frac (-739177926248) 1099511627776 := root129_rdn_cert (-739177926248 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (42262509577913541842698240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-739177926245 : Int)-1) * 42262509577913541842698240000 < (-28412172639693613674296964119 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31588701828687269457251270655 rfl
  have hInt84 : (-28412172639693613674296964119 : Int) * 1099511627776 ≤ (-739177926245 : Int) * 42262509577913541842698240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10673807749226272385446969344 rfl
  have hBridge85 : (rup ((q11EdgeS002G033082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS002G033082Y * q11EdgeS002G033082P07AtanValue.hi))) = N3.frac (-739177926245) 1099511627776 := root129_rup_cert (-739177926245 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G033082P07.g.lo = N3.frac (-92397240781) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-739177926248 : Int) * 137438953472 = (-92397240781 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G033082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS002G033082Y * q11EdgeS002G033082P07AtanValue.lo))) = q11EdgeS002G033082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G033082P07.g.hi = N3.frac (-739177926245) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-739177926245 : Int) * 1099511627776 = (-739177926245 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G033082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS002G033082Y * q11EdgeS002G033082P07AtanValue.hi))) = q11EdgeS002G033082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G033082P07.l.lo = N3.frac (67333005785) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (67333005785 : Int) * 274877906944 = (67333005785 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082P07LogValue.lo) = q11EdgeS002G033082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G033082P07.l.hi = N3.frac (538664046283) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (538664046283 : Int) * 2199023255552 = (538664046283 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082P07LogValue.hi) = q11EdgeS002G033082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G033082P07.a.lo = N3.frac (1555712312189) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1555712312189 : Int) * 1099511627776 = (1555712312189 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G033082P07AtanValue.lo = q11EdgeS002G033082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G033082P07.a.hi = N3.frac (1555712312191) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1555712312191 : Int) * 1099511627776 = (1555712312191 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G033082P07AtanValue.hi = q11EdgeS002G033082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G033082P07_exact : edge (q11EdgeS002G033082X - pinnedEdge 7) q11EdgeS002G033082Y = q11EdgeS002G033082P07 := by
  rw [q11EdgeS002G033082P07U_exact]
  exact q11EdgeS002G033082P07AtU_exact

end Li2Lean.P0.Q11Data
end
