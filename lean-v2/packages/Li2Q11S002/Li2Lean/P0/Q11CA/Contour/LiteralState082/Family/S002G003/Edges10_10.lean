/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G003.Coordinates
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
def q11EdgeS002G003082F01U : Rat := ((4889939383760013835349 : Rat) / 1255141045903107005000)
def q11EdgeS002G003082F01LogArgument : Rat := ((23945207375372868165924151329255896881951801 : Rat) / 1575379045110745365820642712480070025000000)
def q11EdgeS002G003082F01AtanArgument : Rat := ((4889939383760013835349 : Rat) / 183576138225000000000)
theorem q11EdgeS002G003082F01U_exact : q11EdgeS002G003082X + frequencyEdge 1 = q11EdgeS002G003082F01U := by
  have hBridge1 : q11EdgeS002G003082X = N3.frac (3007227814905353327849) (1255141045903107005000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1255141045903107005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1255141045903107005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007227814905353327849 : Int) * 2 + (3 : Int) * 1255141045903107005000) * (1255141045903107005000 : Int) = (4889939383760013835349 : Int) * 1255141045903107005000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G003082X + frequencyEdge 1) = N3.frac (4889939383760013835349) (1255141045903107005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G003082F01U = N3.frac (4889939383760013835349) (1255141045903107005000) := rfl
  have hInt9 : (1255141045903107005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1255141045903107005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4889939383760013835349 : Int) * 1255141045903107005000 = (4889939383760013835349 : Int) * 1255141045903107005000 := rfl
  have hBridge12 : (q11EdgeS002G003082X + frequencyEdge 1) = q11EdgeS002G003082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G003082F01LogArgument_exact : q11EdgeS002G003082F01U ^ 2 + q11EdgeS002G003082Y ^ 2 = q11EdgeS002G003082F01LogArgument := by
  have hBridge1 : q11EdgeS002G003082F01U = N3.frac (4889939383760013835349) (1255141045903107005000) := rfl
  have hInt2 : (1255141045903107005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1255141045903107005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1575379045110745365820642712480070025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4889939383760013835349 : Int) * (4889939383760013835349 : Int) * (1575379045110745365820642712480070025000000 : Int) = (23911507176847263859773526329255896881951801 : Int) * 1255141045903107005000 * 1255141045903107005000 := rfl
  have hBridge6 : (q11EdgeS002G003082F01U * q11EdgeS002G003082F01U) = N3.frac (23911507176847263859773526329255896881951801) (1575379045110745365820642712480070025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082F01U ^ 2) = (q11EdgeS002G003082F01U * q11EdgeS002G003082F01U) := pow_two q11EdgeS002G003082F01U
  have hBridge8 : (q11EdgeS002G003082F01U ^ 2) = N3.frac (23911507176847263859773526329255896881951801) (1575379045110745365820642712480070025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082Y = N3.frac (36715227645000000) (251028209180621401) := rfl
  have hInt10 : (251028209180621401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (251028209180621401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (63015161804429814632825708499202801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (36715227645000000 : Int) * (36715227645000000 : Int) * (63015161804429814632825708499202801 : Int) = (1348007941024172246025000000000000 : Int) * 251028209180621401 * 251028209180621401 := rfl
  have hBridge14 : (q11EdgeS002G003082Y * q11EdgeS002G003082Y) = N3.frac (1348007941024172246025000000000000) (63015161804429814632825708499202801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G003082Y ^ 2) = (q11EdgeS002G003082Y * q11EdgeS002G003082Y) := pow_two q11EdgeS002G003082Y
  have hBridge16 : (q11EdgeS002G003082Y ^ 2) = N3.frac (1348007941024172246025000000000000) (63015161804429814632825708499202801) := hBridge15.trans hBridge14
  have hInt17 : (1575379045110745365820642712480070025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63015161804429814632825708499202801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1575379045110745365820642712480070025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((23911507176847263859773526329255896881951801 : Int) * 63015161804429814632825708499202801 + (1348007941024172246025000000000000 : Int) * 1575379045110745365820642712480070025000000) * (1575379045110745365820642712480070025000000 : Int) = (23945207375372868165924151329255896881951801 : Int) * 1575379045110745365820642712480070025000000 * 63015161804429814632825708499202801 := rfl
  have hBridge21 : ((q11EdgeS002G003082F01U ^ 2) + (q11EdgeS002G003082Y ^ 2)) = N3.frac (23945207375372868165924151329255896881951801) (1575379045110745365820642712480070025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G003082F01LogArgument = N3.frac (23945207375372868165924151329255896881951801) (1575379045110745365820642712480070025000000) := rfl
  have hInt23 : (1575379045110745365820642712480070025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1575379045110745365820642712480070025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (23945207375372868165924151329255896881951801 : Int) * 1575379045110745365820642712480070025000000 = (23945207375372868165924151329255896881951801 : Int) * 1575379045110745365820642712480070025000000 := rfl
  have hBridge26 : ((q11EdgeS002G003082F01U ^ 2) + (q11EdgeS002G003082Y ^ 2)) = q11EdgeS002G003082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G003082F01AtanArgument_exact : q11EdgeS002G003082F01U / q11EdgeS002G003082Y = q11EdgeS002G003082F01AtanArgument := by
  have hBridge1 : q11EdgeS002G003082F01U = N3.frac (4889939383760013835349) (1255141045903107005000) := rfl
  have hBridge2 : q11EdgeS002G003082Y = N3.frac (36715227645000000) (251028209180621401) := rfl
  have hInt3 : (1255141045903107005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (251028209180621401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (183576138225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (36715227645000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (4889939383760013835349 : Int) * 251028209180621401 * (183576138225000000000 : Int) = (4889939383760013835349 : Int) * 1255141045903107005000 * (36715227645000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G003082F01U / q11EdgeS002G003082Y) = N3.frac (4889939383760013835349) (183576138225000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G003082F01AtanArgument = N3.frac (4889939383760013835349) (183576138225000000000) := rfl
  have hInt10 : (183576138225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (183576138225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4889939383760013835349 : Int) * 183576138225000000000 = (4889939383760013835349 : Int) * 183576138225000000000 := rfl
  have hBridge13 : (q11EdgeS002G003082F01U / q11EdgeS002G003082Y) = q11EdgeS002G003082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G003082F01LogK : Int := 4
def q11EdgeS002G003082F01LogDown : Rat := ((1044511875587 : Rat) / 1099511627776)
def q11EdgeS002G003082F01LogUp : Rat := ((261127968897 : Rat) / 274877906944)
def q11EdgeS002G003082F01LogY : Rat := ((-54999752189 : Rat) / 2144023503363)
theorem q11EdgeS002G003082F01LogK_exact : logRed q11EdgeS002G003082F01LogArgument = q11EdgeS002G003082F01LogK := by
  have hBridge1 : q11EdgeS002G003082F01LogArgument = N3.frac (23945207375372868165924151329255896881951801) (1575379045110745365820642712480070025000000) := rfl
  have hInt2 : (1575379045110745365820642712480070025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-528263466144251239180384152984009065711799 : Int) * 23945207375372868165924151329255896881951801 + (8029418878532905257090470058478972039952899 : Int) * 1575379045110745365820642712480070025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G003082F01LogArgument.num = (23945207375372868165924151329255896881951801 : Int) ∧ q11EdgeS002G003082F01LogArgument.den = (1575379045110745365820642712480070025000000 : Nat) := N3.canonical hInt2 (-528263466144251239180384152984009065711799) (8029418878532905257090470058478972039952899) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 23945207375372868165924151329255896881951801 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (23945207375372868165924151329255896881951801 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 23945207375372868165924151329255896881951801 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1575379045110745365820642712480070025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1575379045110745365820642712480070025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1575379045110745365820642712480070025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (1575379045110745365820642712480070025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25206064721771925853130283399681120400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (23945207375372868165924151329255896881951801 : Int) * 1 * (25206064721771925853130283399681120400000000 : Int) = (23945207375372868165924151329255896881951801 : Int) * 1575379045110745365820642712480070025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS002G003082F01LogArgument / pow2z (4 : Int)) = N3.frac (23945207375372868165924151329255896881951801) (25206064721771925853130283399681120400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (25206064721771925853130283399681120400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25206064721771925853130283399681120399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (23945207375372868165924151329255896881951801 : Int) * 3 ≤ (4 : Int) * 25206064721771925853130283399681120400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28988636760969098914748679610956790954144597 rfl
  have hBridge42 : (q11EdgeS002G003082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (25206064721771925853130283399681120400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25206064721771925853130283399681120399999999 rfl
  have hInt45 : (2 : Int) * 25206064721771925853130283399681120400000000 ≤ (23945207375372868165924151329255896881951801 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21423492682574752791511887188405449845855403 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G003082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 140 = 4 := rfl
  have he : (Nat.log2 q11EdgeS002G003082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G003082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 23945207375372868165924151329255896881951801 : Int) - (Nat.log2 1575379045110745365820642712480070025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G003082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS002G003082F01LogDown_exact : rdn (q11EdgeS002G003082F01LogArgument / pow2z q11EdgeS002G003082F01LogK) = q11EdgeS002G003082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G003082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS002G003082F01LogK]
  have hBridge8 : pow2z q11EdgeS002G003082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082F01LogArgument = N3.frac (23945207375372868165924151329255896881951801) (1575379045110745365820642712480070025000000) := rfl
  have hInt10 : (1575379045110745365820642712480070025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25206064721771925853130283399681120400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23945207375372868165924151329255896881951801 : Int) * 1 * (25206064721771925853130283399681120400000000 : Int) = (23945207375372868165924151329255896881951801 : Int) * 1575379045110745365820642712480070025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS002G003082F01LogArgument / pow2z q11EdgeS002G003082F01LogK) = N3.frac (23945207375372868165924151329255896881951801) (25206064721771925853130283399681120400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25206064721771925853130283399681120400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1044511875587 : Int) * 25206064721771925853130283399681120400000000 ≤ (23945207375372868165924151329255896881951801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24795345166907874511727484804059958684824576 rfl
  have hInt18 : (23945207375372868165924151329255896881951801 : Int) * 1099511627776 < ((1044511875587 : Int)+1) * 25206064721771925853130283399681120400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 410719554864051341402798595621161715175423 rfl
  have hBridge19 : (rdn (q11EdgeS002G003082F01LogArgument / pow2z q11EdgeS002G003082F01LogK)) = N3.frac (1044511875587) 1099511627776 := root129_rdn_cert (1044511875587 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G003082F01LogDown = N3.frac (1044511875587) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1044511875587 : Int) * 1099511627776 = (1044511875587 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G003082F01LogArgument / pow2z q11EdgeS002G003082F01LogK)) = q11EdgeS002G003082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G003082F01LogUp_exact : rup (q11EdgeS002G003082F01LogArgument / pow2z q11EdgeS002G003082F01LogK) = q11EdgeS002G003082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G003082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS002G003082F01LogK]
  have hBridge8 : pow2z q11EdgeS002G003082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082F01LogArgument = N3.frac (23945207375372868165924151329255896881951801) (1575379045110745365820642712480070025000000) := rfl
  have hInt10 : (1575379045110745365820642712480070025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25206064721771925853130283399681120400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23945207375372868165924151329255896881951801 : Int) * 1 * (25206064721771925853130283399681120400000000 : Int) = (23945207375372868165924151329255896881951801 : Int) * 1575379045110745365820642712480070025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS002G003082F01LogArgument / pow2z q11EdgeS002G003082F01LogK) = N3.frac (23945207375372868165924151329255896881951801) (25206064721771925853130283399681120400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25206064721771925853130283399681120400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1044511875588 : Int)-1) * 25206064721771925853130283399681120400000000 < (23945207375372868165924151329255896881951801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24795345166907874511727484804059958684824575 rfl
  have hInt18 : (23945207375372868165924151329255896881951801 : Int) * 1099511627776 ≤ (1044511875588 : Int) * 25206064721771925853130283399681120400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 410719554864051341402798595621161715175424 rfl
  have hBridge19 : (rup (q11EdgeS002G003082F01LogArgument / pow2z q11EdgeS002G003082F01LogK)) = N3.frac (1044511875588) 1099511627776 := root129_rup_cert (1044511875588 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G003082F01LogUp = N3.frac (261127968897) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1044511875588 : Int) * 274877906944 = (261127968897 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G003082F01LogArgument / pow2z q11EdgeS002G003082F01LogK)) = q11EdgeS002G003082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G003082F01LogY_exact : logCoordinate q11EdgeS002G003082F01LogDown = q11EdgeS002G003082F01LogY := by
  have hBridge1 : q11EdgeS002G003082F01LogDown = N3.frac (1044511875587) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1044511875587 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-54999752189 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G003082F01LogDown - (1 : Rat)) = N3.frac (-54999752189) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1044511875587 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2144023503363 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G003082F01LogDown + (1 : Rat)) = N3.frac (2144023503363) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2144023503363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2144023503363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-54999752189 : Int) * 1099511627776 * (2144023503363 : Int) = (-54999752189 : Int) * 1099511627776 * (2144023503363 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G003082F01LogDown - (1 : Rat)) / (q11EdgeS002G003082F01LogDown + (1 : Rat))) = N3.frac (-54999752189) (2144023503363) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G003082F01LogDown = ((q11EdgeS002G003082F01LogDown - (1 : Rat)) / (q11EdgeS002G003082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G003082F01LogDown = N3.frac (-54999752189) (2144023503363) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G003082F01LogY = N3.frac (-54999752189) (2144023503363) := rfl
  have hInt23 : (2144023503363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2144023503363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-54999752189 : Int) * 2144023503363 = (-54999752189 : Int) * 2144023503363 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G003082F01LogDown = q11EdgeS002G003082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G003082F01LogH0 : Rat := ((112915457611222482239137811928565648745310724389898991566447831737231139886560241977007812533085284346067734685493489442294964 : Rat) / 112890685058805249694596231479489611572538729069783515415636913217215994607551154915266611664483673705352332919911010994991695)
def q11EdgeS002G003082F01LogH1 : Rat := ((8189347322931594401197370755144745213690533466264451437466570394495465278250506018124969561280408189 : Rat) / 24558340961106406532403583849963250463817560368959385187008472091915534627779902249037439016300597655)
def q11EdgeS002G003082F01LogH2 : Rat := ((1068991196445869555096546051531733691576737711942314550564860878691212421024 : Rat) / 5342443536840909532653554457622626830757949345243326838300145391085917198495)
def q11EdgeS002G003082F01LogH3 : Rat := ((33222717739017889253802114860726895478598707426465 : Rat) / 232439992502224311982979729501844489613665621166971)
def q11EdgeS002G003082F01LogH4 : Rat := ((5621381040818903943114772 : Rat) / 50565204612702472795407459)
def q11EdgeS002G003082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G003082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G003082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G003082F01LogP1 : Rat := ((3024972740851410291721 : Rat) / 4596836782972952072309769)
def q11EdgeS002G003082F01LogP2 : Rat := ((9150460082894093446747844855928438321141841 : Rat) / 21130908409293119271179975409258589964878692833361)
def q11EdgeS002G003082F01LogP3 : Rat := ((27679892317003568871983098286376170279739515585717670327628998361 : Rat) / 97135337033471082411882808320411396922871806277151397060002643474289403609)
def q11EdgeS002G003082F01LogP4 : Rat := ((83730919728638179512887297238921873097595159285416877218111696750320790280798040869281 : Rat) / 446515290201934664225519706362968190251228370344716094309244947125736993232361859073407982114556321)
def q11EdgeS002G003082F01LogP5 : Rat := ((253283749745548057141938019417141672531150426203895169591469162278236295529623930828286449881139816637522601 : Rat) / 2052557910160095448992658754172538392227976892177882098466125694858472629228202816641211121172430431006406053089291108999849)
def q11EdgeS002G003082F01LogP6 : Rat := ((766176438680913200473370650358686474739986393903897206665863021410676617103984906553459610945758276908957026218238307032140686321 : Rat) / 9435273700606018740786332139242180710500823891248368375923091529348110642761194961025802878003580768828651207386296516965068297817915549780902224881)
theorem q11EdgeS002G003082F01LogH6_exact : hsum (q11EdgeS002G003082F01LogY ^ 2) 6 0 = q11EdgeS002G003082F01LogH6 := by
  have hBridge1 : q11EdgeS002G003082F01LogY = N3.frac (-54999752189) (2144023503363) := rfl
  have hInt2 : (2144023503363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2144023503363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4596836782972952072309769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-54999752189 : Int) * (-54999752189 : Int) * (4596836782972952072309769 : Int) = (3024972740851410291721 : Int) * 2144023503363 * 2144023503363 := rfl
  have hBridge6 : (q11EdgeS002G003082F01LogY * q11EdgeS002G003082F01LogY) = N3.frac (3024972740851410291721) (4596836782972952072309769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082F01LogY ^ 2) = (q11EdgeS002G003082F01LogY * q11EdgeS002G003082F01LogY) := pow_two q11EdgeS002G003082F01LogY
  have hBridge8 : (q11EdgeS002G003082F01LogY ^ 2) = N3.frac (3024972740851410291721) (4596836782972952072309769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G003082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G003082F01LogH5_exact : hsum (q11EdgeS002G003082F01LogY ^ 2) 5 1 = q11EdgeS002G003082F01LogH5 := by
  have hBridge1 : q11EdgeS002G003082F01LogY = N3.frac (-54999752189) (2144023503363) := rfl
  have hInt2 : (2144023503363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2144023503363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4596836782972952072309769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-54999752189 : Int) * (-54999752189 : Int) * (4596836782972952072309769 : Int) = (3024972740851410291721 : Int) * 2144023503363 * 2144023503363 := rfl
  have hBridge6 : (q11EdgeS002G003082F01LogY * q11EdgeS002G003082F01LogY) = N3.frac (3024972740851410291721) (4596836782972952072309769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082F01LogY ^ 2) = (q11EdgeS002G003082F01LogY * q11EdgeS002G003082F01LogY) := pow_two q11EdgeS002G003082F01LogY
  have hBridge8 : (q11EdgeS002G003082F01LogY ^ 2) = N3.frac (3024972740851410291721) (4596836782972952072309769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G003082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4596836782972952072309769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3024972740851410291721 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4596836782972952072309769 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G003082F01LogY ^ 2) * q11EdgeS002G003082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G003082F01LogY ^ 2) * q11EdgeS002G003082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G003082F01LogY ^ 2) * q11EdgeS002G003082F01LogH6)) = q11EdgeS002G003082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G003082F01LogY ^ 2) 5 0 q11EdgeS002G003082F01LogH6 q11EdgeS002G003082F01LogH5 q11EdgeS002G003082F01LogH6_exact hBridge32
theorem q11EdgeS002G003082F01LogH4_exact : hsum (q11EdgeS002G003082F01LogY ^ 2) 4 2 = q11EdgeS002G003082F01LogH4 := by
  have hBridge1 : q11EdgeS002G003082F01LogY = N3.frac (-54999752189) (2144023503363) := rfl
  have hInt2 : (2144023503363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2144023503363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4596836782972952072309769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-54999752189 : Int) * (-54999752189 : Int) * (4596836782972952072309769 : Int) = (3024972740851410291721 : Int) * 2144023503363 * 2144023503363 := rfl
  have hBridge6 : (q11EdgeS002G003082F01LogY * q11EdgeS002G003082F01LogY) = N3.frac (3024972740851410291721) (4596836782972952072309769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082F01LogY ^ 2) = (q11EdgeS002G003082F01LogY * q11EdgeS002G003082F01LogY) := pow_two q11EdgeS002G003082F01LogY
  have hBridge8 : (q11EdgeS002G003082F01LogY ^ 2) = N3.frac (3024972740851410291721) (4596836782972952072309769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082F01LogH4 = N3.frac (5621381040818903943114772) (50565204612702472795407459) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G003082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4596836782972952072309769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (50565204612702472795407459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3024972740851410291721 : Int) * (1 : Int) * (50565204612702472795407459 : Int) = (3024972740851410291721 : Int) * 4596836782972952072309769 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G003082F01LogY ^ 2) * q11EdgeS002G003082F01LogH5) = N3.frac (3024972740851410291721) (50565204612702472795407459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (50565204612702472795407459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (50565204612702472795407459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 50565204612702472795407459 + (3024972740851410291721 : Int) * 9) * (50565204612702472795407459 : Int) = (5621381040818903943114772 : Int) * 9 * 50565204612702472795407459 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G003082F01LogY ^ 2) * q11EdgeS002G003082F01LogH5)) = N3.frac (5621381040818903943114772) (50565204612702472795407459) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (50565204612702472795407459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (50565204612702472795407459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5621381040818903943114772 : Int) * 50565204612702472795407459 = (5621381040818903943114772 : Int) * 50565204612702472795407459 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G003082F01LogY ^ 2) * q11EdgeS002G003082F01LogH5)) = q11EdgeS002G003082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G003082F01LogY ^ 2) 4 1 q11EdgeS002G003082F01LogH5 q11EdgeS002G003082F01LogH4 q11EdgeS002G003082F01LogH5_exact hBridge32
theorem q11EdgeS002G003082F01LogH3_exact : hsum (q11EdgeS002G003082F01LogY ^ 2) 3 3 = q11EdgeS002G003082F01LogH3 := by
  have hBridge1 : q11EdgeS002G003082F01LogY = N3.frac (-54999752189) (2144023503363) := rfl
  have hInt2 : (2144023503363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2144023503363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4596836782972952072309769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-54999752189 : Int) * (-54999752189 : Int) * (4596836782972952072309769 : Int) = (3024972740851410291721 : Int) * 2144023503363 * 2144023503363 := rfl
  have hBridge6 : (q11EdgeS002G003082F01LogY * q11EdgeS002G003082F01LogY) = N3.frac (3024972740851410291721) (4596836782972952072309769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082F01LogY ^ 2) = (q11EdgeS002G003082F01LogY * q11EdgeS002G003082F01LogY) := pow_two q11EdgeS002G003082F01LogY
  have hBridge8 : (q11EdgeS002G003082F01LogY ^ 2) = N3.frac (3024972740851410291721) (4596836782972952072309769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082F01LogH3 = N3.frac (33222717739017889253802114860726895478598707426465) (232439992502224311982979729501844489613665621166971) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G003082F01LogH4 = N3.frac (5621381040818903943114772) (50565204612702472795407459) := rfl
  have hInt19 : (4596836782972952072309769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (50565204612702472795407459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (232439992502224311982979729501844489613665621166971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3024972740851410291721 : Int) * (5621381040818903943114772 : Int) * (232439992502224311982979729501844489613665621166971 : Int) = (17004524414416113376439217606254105217904402612 : Int) * 4596836782972952072309769 * 50565204612702472795407459 := rfl
  have hBridge23 : ((q11EdgeS002G003082F01LogY ^ 2) * q11EdgeS002G003082F01LogH4) = N3.frac (17004524414416113376439217606254105217904402612) (232439992502224311982979729501844489613665621166971) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (232439992502224311982979729501844489613665621166971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (232439992502224311982979729501844489613665621166971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 232439992502224311982979729501844489613665621166971 + (17004524414416113376439217606254105217904402612 : Int) * 7) * (232439992502224311982979729501844489613665621166971 : Int) = (33222717739017889253802114860726895478598707426465 : Int) * 7 * 232439992502224311982979729501844489613665621166971 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G003082F01LogY ^ 2) * q11EdgeS002G003082F01LogH4)) = N3.frac (33222717739017889253802114860726895478598707426465) (232439992502224311982979729501844489613665621166971) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (232439992502224311982979729501844489613665621166971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (232439992502224311982979729501844489613665621166971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (33222717739017889253802114860726895478598707426465 : Int) * 232439992502224311982979729501844489613665621166971 = (33222717739017889253802114860726895478598707426465 : Int) * 232439992502224311982979729501844489613665621166971 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G003082F01LogY ^ 2) * q11EdgeS002G003082F01LogH4)) = q11EdgeS002G003082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G003082F01LogY ^ 2) 3 2 q11EdgeS002G003082F01LogH4 q11EdgeS002G003082F01LogH3 q11EdgeS002G003082F01LogH4_exact hBridge32
theorem q11EdgeS002G003082F01LogH2_exact : hsum (q11EdgeS002G003082F01LogY ^ 2) 2 4 = q11EdgeS002G003082F01LogH2 := by
  have hBridge1 : q11EdgeS002G003082F01LogY = N3.frac (-54999752189) (2144023503363) := rfl
  have hInt2 : (2144023503363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2144023503363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4596836782972952072309769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-54999752189 : Int) * (-54999752189 : Int) * (4596836782972952072309769 : Int) = (3024972740851410291721 : Int) * 2144023503363 * 2144023503363 := rfl
  have hBridge6 : (q11EdgeS002G003082F01LogY * q11EdgeS002G003082F01LogY) = N3.frac (3024972740851410291721) (4596836782972952072309769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082F01LogY ^ 2) = (q11EdgeS002G003082F01LogY * q11EdgeS002G003082F01LogY) := pow_two q11EdgeS002G003082F01LogY
  have hBridge8 : (q11EdgeS002G003082F01LogY ^ 2) = N3.frac (3024972740851410291721) (4596836782972952072309769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082F01LogH2 = N3.frac (1068991196445869555096546051531733691576737711942314550564860878691212421024) (5342443536840909532653554457622626830757949345243326838300145391085917198495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G003082F01LogH3 = N3.frac (33222717739017889253802114860726895478598707426465) (232439992502224311982979729501844489613665621166971) := rfl
  have hInt19 : (4596836782972952072309769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (232439992502224311982979729501844489613665621166971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1068488707368181906530710891524525366151589869048665367660029078217183439699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3024972740851410291721 : Int) * (33222717739017889253802114860726895478598707426465 : Int) * (1068488707368181906530710891524525366151589869048665367660029078217183439699 : Int) = (100497815537529713167032001441665085029568578729836580966360094805796265 : Int) * 4596836782972952072309769 * 232439992502224311982979729501844489613665621166971 := rfl
  have hBridge23 : ((q11EdgeS002G003082F01LogY ^ 2) * q11EdgeS002G003082F01LogH3) = N3.frac (100497815537529713167032001441665085029568578729836580966360094805796265) (1068488707368181906530710891524525366151589869048665367660029078217183439699) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1068488707368181906530710891524525366151589869048665367660029078217183439699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5342443536840909532653554457622626830757949345243326838300145391085917198495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1068488707368181906530710891524525366151589869048665367660029078217183439699 + (100497815537529713167032001441665085029568578729836580966360094805796265 : Int) * 5) * (5342443536840909532653554457622626830757949345243326838300145391085917198495 : Int) = (1068991196445869555096546051531733691576737711942314550564860878691212421024 : Int) * 5 * 1068488707368181906530710891524525366151589869048665367660029078217183439699 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G003082F01LogY ^ 2) * q11EdgeS002G003082F01LogH3)) = N3.frac (1068991196445869555096546051531733691576737711942314550564860878691212421024) (5342443536840909532653554457622626830757949345243326838300145391085917198495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5342443536840909532653554457622626830757949345243326838300145391085917198495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5342443536840909532653554457622626830757949345243326838300145391085917198495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1068991196445869555096546051531733691576737711942314550564860878691212421024 : Int) * 5342443536840909532653554457622626830757949345243326838300145391085917198495 = (1068991196445869555096546051531733691576737711942314550564860878691212421024 : Int) * 5342443536840909532653554457622626830757949345243326838300145391085917198495 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G003082F01LogY ^ 2) * q11EdgeS002G003082F01LogH3)) = q11EdgeS002G003082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G003082F01LogY ^ 2) 2 3 q11EdgeS002G003082F01LogH3 q11EdgeS002G003082F01LogH2 q11EdgeS002G003082F01LogH3_exact hBridge32
theorem q11EdgeS002G003082F01LogH1_exact : hsum (q11EdgeS002G003082F01LogY ^ 2) 1 5 = q11EdgeS002G003082F01LogH1 := by
  have hBridge1 : q11EdgeS002G003082F01LogY = N3.frac (-54999752189) (2144023503363) := rfl
  have hInt2 : (2144023503363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2144023503363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4596836782972952072309769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-54999752189 : Int) * (-54999752189 : Int) * (4596836782972952072309769 : Int) = (3024972740851410291721 : Int) * 2144023503363 * 2144023503363 := rfl
  have hBridge6 : (q11EdgeS002G003082F01LogY * q11EdgeS002G003082F01LogY) = N3.frac (3024972740851410291721) (4596836782972952072309769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082F01LogY ^ 2) = (q11EdgeS002G003082F01LogY * q11EdgeS002G003082F01LogY) := pow_two q11EdgeS002G003082F01LogY
  have hBridge8 : (q11EdgeS002G003082F01LogY ^ 2) = N3.frac (3024972740851410291721) (4596836782972952072309769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082F01LogH1 = N3.frac (8189347322931594401197370755144745213690533466264451437466570394495465278250506018124969561280408189) (24558340961106406532403583849963250463817560368959385187008472091915534627779902249037439016300597655) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G003082F01LogH2 = N3.frac (1068991196445869555096546051531733691576737711942314550564860878691212421024) (5342443536840909532653554457622626830757949345243326838300145391085917198495) := rfl
  have hInt19 : (4596836782972952072309769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5342443536840909532653554457622626830757949345243326838300145391085917198495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (24558340961106406532403583849963250463817560368959385187008472091915534627779902249037439016300597655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3024972740851410291721 : Int) * (1068991196445869555096546051531733691576737711942314550564860878691212421024 : Int) * (24558340961106406532403583849963250463817560368959385187008472091915534627779902249037439016300597655 : Int) = (3233669229458890396176138490328392418013343277989708463746363856953735657205268445823222513542304 : Int) * 4596836782972952072309769 * 5342443536840909532653554457622626830757949345243326838300145391085917198495 := rfl
  have hBridge23 : ((q11EdgeS002G003082F01LogY ^ 2) * q11EdgeS002G003082F01LogH2) = N3.frac (3233669229458890396176138490328392418013343277989708463746363856953735657205268445823222513542304) (24558340961106406532403583849963250463817560368959385187008472091915534627779902249037439016300597655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (24558340961106406532403583849963250463817560368959385187008472091915534627779902249037439016300597655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (24558340961106406532403583849963250463817560368959385187008472091915534627779902249037439016300597655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 24558340961106406532403583849963250463817560368959385187008472091915534627779902249037439016300597655 + (3233669229458890396176138490328392418013343277989708463746363856953735657205268445823222513542304 : Int) * 3) * (24558340961106406532403583849963250463817560368959385187008472091915534627779902249037439016300597655 : Int) = (8189347322931594401197370755144745213690533466264451437466570394495465278250506018124969561280408189 : Int) * 3 * 24558340961106406532403583849963250463817560368959385187008472091915534627779902249037439016300597655 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G003082F01LogY ^ 2) * q11EdgeS002G003082F01LogH2)) = N3.frac (8189347322931594401197370755144745213690533466264451437466570394495465278250506018124969561280408189) (24558340961106406532403583849963250463817560368959385187008472091915534627779902249037439016300597655) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (24558340961106406532403583849963250463817560368959385187008472091915534627779902249037439016300597655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24558340961106406532403583849963250463817560368959385187008472091915534627779902249037439016300597655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8189347322931594401197370755144745213690533466264451437466570394495465278250506018124969561280408189 : Int) * 24558340961106406532403583849963250463817560368959385187008472091915534627779902249037439016300597655 = (8189347322931594401197370755144745213690533466264451437466570394495465278250506018124969561280408189 : Int) * 24558340961106406532403583849963250463817560368959385187008472091915534627779902249037439016300597655 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G003082F01LogY ^ 2) * q11EdgeS002G003082F01LogH2)) = q11EdgeS002G003082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G003082F01LogY ^ 2) 1 4 q11EdgeS002G003082F01LogH2 q11EdgeS002G003082F01LogH1 q11EdgeS002G003082F01LogH2_exact hBridge32
theorem q11EdgeS002G003082F01LogH0_exact : hsum (q11EdgeS002G003082F01LogY ^ 2) 0 6 = q11EdgeS002G003082F01LogH0 := by
  have hBridge1 : q11EdgeS002G003082F01LogY = N3.frac (-54999752189) (2144023503363) := rfl
  have hInt2 : (2144023503363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2144023503363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4596836782972952072309769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-54999752189 : Int) * (-54999752189 : Int) * (4596836782972952072309769 : Int) = (3024972740851410291721 : Int) * 2144023503363 * 2144023503363 := rfl
  have hBridge6 : (q11EdgeS002G003082F01LogY * q11EdgeS002G003082F01LogY) = N3.frac (3024972740851410291721) (4596836782972952072309769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082F01LogY ^ 2) = (q11EdgeS002G003082F01LogY * q11EdgeS002G003082F01LogY) := pow_two q11EdgeS002G003082F01LogY
  have hBridge8 : (q11EdgeS002G003082F01LogY ^ 2) = N3.frac (3024972740851410291721) (4596836782972952072309769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082F01LogH0 = N3.frac (112915457611222482239137811928565648745310724389898991566447831737231139886560241977007812533085284346067734685493489442294964) (112890685058805249694596231479489611572538729069783515415636913217215994607551154915266611664483673705352332919911010994991695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G003082F01LogH1 = N3.frac (8189347322931594401197370755144745213690533466264451437466570394495465278250506018124969561280408189) (24558340961106406532403583849963250463817560368959385187008472091915534627779902249037439016300597655) := rfl
  have hInt19 : (4596836782972952072309769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (24558340961106406532403583849963250463817560368959385187008472091915534627779902249037439016300597655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (112890685058805249694596231479489611572538729069783515415636913217215994607551154915266611664483673705352332919911010994991695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3024972740851410291721 : Int) * (8189347322931594401197370755144745213690533466264451437466570394495465278250506018124969561280408189 : Int) * (112890685058805249694596231479489611572538729069783515415636913217215994607551154915266611664483673705352332919911010994991695 : Int) = (24772552417232544541580449076037172771995320115476150810918520015145279009087061741200868601610640715401765582478447303269 : Int) * 4596836782972952072309769 * 24558340961106406532403583849963250463817560368959385187008472091915534627779902249037439016300597655 := rfl
  have hBridge23 : ((q11EdgeS002G003082F01LogY ^ 2) * q11EdgeS002G003082F01LogH1) = N3.frac (24772552417232544541580449076037172771995320115476150810918520015145279009087061741200868601610640715401765582478447303269) (112890685058805249694596231479489611572538729069783515415636913217215994607551154915266611664483673705352332919911010994991695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (112890685058805249694596231479489611572538729069783515415636913217215994607551154915266611664483673705352332919911010994991695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (112890685058805249694596231479489611572538729069783515415636913217215994607551154915266611664483673705352332919911010994991695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 112890685058805249694596231479489611572538729069783515415636913217215994607551154915266611664483673705352332919911010994991695 + (24772552417232544541580449076037172771995320115476150810918520015145279009087061741200868601610640715401765582478447303269 : Int) * 1) * (112890685058805249694596231479489611572538729069783515415636913217215994607551154915266611664483673705352332919911010994991695 : Int) = (112915457611222482239137811928565648745310724389898991566447831737231139886560241977007812533085284346067734685493489442294964 : Int) * 1 * 112890685058805249694596231479489611572538729069783515415636913217215994607551154915266611664483673705352332919911010994991695 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G003082F01LogY ^ 2) * q11EdgeS002G003082F01LogH1)) = N3.frac (112915457611222482239137811928565648745310724389898991566447831737231139886560241977007812533085284346067734685493489442294964) (112890685058805249694596231479489611572538729069783515415636913217215994607551154915266611664483673705352332919911010994991695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (112890685058805249694596231479489611572538729069783515415636913217215994607551154915266611664483673705352332919911010994991695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (112890685058805249694596231479489611572538729069783515415636913217215994607551154915266611664483673705352332919911010994991695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (112915457611222482239137811928565648745310724389898991566447831737231139886560241977007812533085284346067734685493489442294964 : Int) * 112890685058805249694596231479489611572538729069783515415636913217215994607551154915266611664483673705352332919911010994991695 = (112915457611222482239137811928565648745310724389898991566447831737231139886560241977007812533085284346067734685493489442294964 : Int) * 112890685058805249694596231479489611572538729069783515415636913217215994607551154915266611664483673705352332919911010994991695 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G003082F01LogY ^ 2) * q11EdgeS002G003082F01LogH1)) = q11EdgeS002G003082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G003082F01LogY ^ 2) 0 5 q11EdgeS002G003082F01LogH1 q11EdgeS002G003082F01LogH0 q11EdgeS002G003082F01LogH1_exact hBridge32
theorem q11EdgeS002G003082F01LogP0_exact : (q11EdgeS002G003082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G003082F01LogP0 := by
  have hBridge1 : q11EdgeS002G003082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G003082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G003082F01LogP1_exact : (q11EdgeS002G003082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G003082F01LogP1 := by
  have hBridge1 : q11EdgeS002G003082F01LogP1 = N3.frac (3024972740851410291721) (4596836782972952072309769) := rfl
  have hBridge2 : q11EdgeS002G003082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G003082F01LogY = N3.frac (-54999752189) (2144023503363) := rfl
  have hInt4 : (2144023503363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2144023503363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4596836782972952072309769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-54999752189 : Int) * (-54999752189 : Int) * (4596836782972952072309769 : Int) = (3024972740851410291721 : Int) * 2144023503363 * 2144023503363 := rfl
  have hBridge8 : (q11EdgeS002G003082F01LogY * q11EdgeS002G003082F01LogY) = N3.frac (3024972740851410291721) (4596836782972952072309769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082F01LogY ^ 2) = (q11EdgeS002G003082F01LogY * q11EdgeS002G003082F01LogY) := pow_two q11EdgeS002G003082F01LogY
  have hBridge10 : (q11EdgeS002G003082F01LogY ^ 2) = N3.frac (3024972740851410291721) (4596836782972952072309769) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4596836782972952072309769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4596836782972952072309769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3024972740851410291721 : Int) * (4596836782972952072309769 : Int) = (3024972740851410291721 : Int) * 1 * 4596836782972952072309769 := rfl
  have hBridge15 : (q11EdgeS002G003082F01LogP0 * (q11EdgeS002G003082F01LogY ^ 2)) = N3.frac (3024972740851410291721) (4596836782972952072309769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4596836782972952072309769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4596836782972952072309769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3024972740851410291721 : Int) * 4596836782972952072309769 = (3024972740851410291721 : Int) * 4596836782972952072309769 := rfl
  have hBridge19 : (q11EdgeS002G003082F01LogP0 * (q11EdgeS002G003082F01LogY ^ 2)) = q11EdgeS002G003082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082F01LogY ^ 2) 0 q11EdgeS002G003082F01LogP0 q11EdgeS002G003082F01LogP1 q11EdgeS002G003082F01LogP0_exact hBridge19
theorem q11EdgeS002G003082F01LogP2_exact : (q11EdgeS002G003082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G003082F01LogP2 := by
  have hBridge1 : q11EdgeS002G003082F01LogP2 = N3.frac (9150460082894093446747844855928438321141841) (21130908409293119271179975409258589964878692833361) := rfl
  have hBridge2 : q11EdgeS002G003082F01LogP1 = N3.frac (3024972740851410291721) (4596836782972952072309769) := rfl
  have hBridge3 : q11EdgeS002G003082F01LogY = N3.frac (-54999752189) (2144023503363) := rfl
  have hInt4 : (2144023503363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2144023503363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4596836782972952072309769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-54999752189 : Int) * (-54999752189 : Int) * (4596836782972952072309769 : Int) = (3024972740851410291721 : Int) * 2144023503363 * 2144023503363 := rfl
  have hBridge8 : (q11EdgeS002G003082F01LogY * q11EdgeS002G003082F01LogY) = N3.frac (3024972740851410291721) (4596836782972952072309769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082F01LogY ^ 2) = (q11EdgeS002G003082F01LogY * q11EdgeS002G003082F01LogY) := pow_two q11EdgeS002G003082F01LogY
  have hBridge10 : (q11EdgeS002G003082F01LogY ^ 2) = N3.frac (3024972740851410291721) (4596836782972952072309769) := hBridge9.trans hBridge8
  have hInt11 : (4596836782972952072309769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4596836782972952072309769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21130908409293119271179975409258589964878692833361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3024972740851410291721 : Int) * (3024972740851410291721 : Int) * (21130908409293119271179975409258589964878692833361 : Int) = (9150460082894093446747844855928438321141841 : Int) * 4596836782972952072309769 * 4596836782972952072309769 := rfl
  have hBridge15 : (q11EdgeS002G003082F01LogP1 * (q11EdgeS002G003082F01LogY ^ 2)) = N3.frac (9150460082894093446747844855928438321141841) (21130908409293119271179975409258589964878692833361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21130908409293119271179975409258589964878692833361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21130908409293119271179975409258589964878692833361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9150460082894093446747844855928438321141841 : Int) * 21130908409293119271179975409258589964878692833361 = (9150460082894093446747844855928438321141841 : Int) * 21130908409293119271179975409258589964878692833361 := rfl
  have hBridge19 : (q11EdgeS002G003082F01LogP1 * (q11EdgeS002G003082F01LogY ^ 2)) = q11EdgeS002G003082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082F01LogY ^ 2) 1 q11EdgeS002G003082F01LogP1 q11EdgeS002G003082F01LogP2 q11EdgeS002G003082F01LogP1_exact hBridge19
theorem q11EdgeS002G003082F01LogP3_exact : (q11EdgeS002G003082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G003082F01LogP3 := by
  have hBridge1 : q11EdgeS002G003082F01LogP3 = N3.frac (27679892317003568871983098286376170279739515585717670327628998361) (97135337033471082411882808320411396922871806277151397060002643474289403609) := rfl
  have hBridge2 : q11EdgeS002G003082F01LogP2 = N3.frac (9150460082894093446747844855928438321141841) (21130908409293119271179975409258589964878692833361) := rfl
  have hBridge3 : q11EdgeS002G003082F01LogY = N3.frac (-54999752189) (2144023503363) := rfl
  have hInt4 : (2144023503363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2144023503363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4596836782972952072309769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-54999752189 : Int) * (-54999752189 : Int) * (4596836782972952072309769 : Int) = (3024972740851410291721 : Int) * 2144023503363 * 2144023503363 := rfl
  have hBridge8 : (q11EdgeS002G003082F01LogY * q11EdgeS002G003082F01LogY) = N3.frac (3024972740851410291721) (4596836782972952072309769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082F01LogY ^ 2) = (q11EdgeS002G003082F01LogY * q11EdgeS002G003082F01LogY) := pow_two q11EdgeS002G003082F01LogY
  have hBridge10 : (q11EdgeS002G003082F01LogY ^ 2) = N3.frac (3024972740851410291721) (4596836782972952072309769) := hBridge9.trans hBridge8
  have hInt11 : (21130908409293119271179975409258589964878692833361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4596836782972952072309769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (97135337033471082411882808320411396922871806277151397060002643474289403609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9150460082894093446747844855928438321141841 : Int) * (3024972740851410291721 : Int) * (97135337033471082411882808320411396922871806277151397060002643474289403609 : Int) = (27679892317003568871983098286376170279739515585717670327628998361 : Int) * 21130908409293119271179975409258589964878692833361 * 4596836782972952072309769 := rfl
  have hBridge15 : (q11EdgeS002G003082F01LogP2 * (q11EdgeS002G003082F01LogY ^ 2)) = N3.frac (27679892317003568871983098286376170279739515585717670327628998361) (97135337033471082411882808320411396922871806277151397060002643474289403609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (97135337033471082411882808320411396922871806277151397060002643474289403609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (97135337033471082411882808320411396922871806277151397060002643474289403609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (27679892317003568871983098286376170279739515585717670327628998361 : Int) * 97135337033471082411882808320411396922871806277151397060002643474289403609 = (27679892317003568871983098286376170279739515585717670327628998361 : Int) * 97135337033471082411882808320411396922871806277151397060002643474289403609 := rfl
  have hBridge19 : (q11EdgeS002G003082F01LogP2 * (q11EdgeS002G003082F01LogY ^ 2)) = q11EdgeS002G003082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082F01LogY ^ 2) 2 q11EdgeS002G003082F01LogP2 q11EdgeS002G003082F01LogP3 q11EdgeS002G003082F01LogP2_exact hBridge19
theorem q11EdgeS002G003082F01LogP4_exact : (q11EdgeS002G003082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G003082F01LogP4 := by
  have hBridge1 : q11EdgeS002G003082F01LogP4 = N3.frac (83730919728638179512887297238921873097595159285416877218111696750320790280798040869281) (446515290201934664225519706362968190251228370344716094309244947125736993232361859073407982114556321) := rfl
  have hBridge2 : q11EdgeS002G003082F01LogP3 = N3.frac (27679892317003568871983098286376170279739515585717670327628998361) (97135337033471082411882808320411396922871806277151397060002643474289403609) := rfl
  have hBridge3 : q11EdgeS002G003082F01LogY = N3.frac (-54999752189) (2144023503363) := rfl
  have hInt4 : (2144023503363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2144023503363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4596836782972952072309769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-54999752189 : Int) * (-54999752189 : Int) * (4596836782972952072309769 : Int) = (3024972740851410291721 : Int) * 2144023503363 * 2144023503363 := rfl
  have hBridge8 : (q11EdgeS002G003082F01LogY * q11EdgeS002G003082F01LogY) = N3.frac (3024972740851410291721) (4596836782972952072309769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082F01LogY ^ 2) = (q11EdgeS002G003082F01LogY * q11EdgeS002G003082F01LogY) := pow_two q11EdgeS002G003082F01LogY
  have hBridge10 : (q11EdgeS002G003082F01LogY ^ 2) = N3.frac (3024972740851410291721) (4596836782972952072309769) := hBridge9.trans hBridge8
  have hInt11 : (97135337033471082411882808320411396922871806277151397060002643474289403609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4596836782972952072309769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (446515290201934664225519706362968190251228370344716094309244947125736993232361859073407982114556321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27679892317003568871983098286376170279739515585717670327628998361 : Int) * (3024972740851410291721 : Int) * (446515290201934664225519706362968190251228370344716094309244947125736993232361859073407982114556321 : Int) = (83730919728638179512887297238921873097595159285416877218111696750320790280798040869281 : Int) * 97135337033471082411882808320411396922871806277151397060002643474289403609 * 4596836782972952072309769 := rfl
  have hBridge15 : (q11EdgeS002G003082F01LogP3 * (q11EdgeS002G003082F01LogY ^ 2)) = N3.frac (83730919728638179512887297238921873097595159285416877218111696750320790280798040869281) (446515290201934664225519706362968190251228370344716094309244947125736993232361859073407982114556321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (446515290201934664225519706362968190251228370344716094309244947125736993232361859073407982114556321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (446515290201934664225519706362968190251228370344716094309244947125736993232361859073407982114556321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (83730919728638179512887297238921873097595159285416877218111696750320790280798040869281 : Int) * 446515290201934664225519706362968190251228370344716094309244947125736993232361859073407982114556321 = (83730919728638179512887297238921873097595159285416877218111696750320790280798040869281 : Int) * 446515290201934664225519706362968190251228370344716094309244947125736993232361859073407982114556321 := rfl
  have hBridge19 : (q11EdgeS002G003082F01LogP3 * (q11EdgeS002G003082F01LogY ^ 2)) = q11EdgeS002G003082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082F01LogY ^ 2) 3 q11EdgeS002G003082F01LogP3 q11EdgeS002G003082F01LogP4 q11EdgeS002G003082F01LogP3_exact hBridge19
theorem q11EdgeS002G003082F01LogP5_exact : (q11EdgeS002G003082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G003082F01LogP5 := by
  have hBridge1 : q11EdgeS002G003082F01LogP5 = N3.frac (253283749745548057141938019417141672531150426203895169591469162278236295529623930828286449881139816637522601) (2052557910160095448992658754172538392227976892177882098466125694858472629228202816641211121172430431006406053089291108999849) := rfl
  have hBridge2 : q11EdgeS002G003082F01LogP4 = N3.frac (83730919728638179512887297238921873097595159285416877218111696750320790280798040869281) (446515290201934664225519706362968190251228370344716094309244947125736993232361859073407982114556321) := rfl
  have hBridge3 : q11EdgeS002G003082F01LogY = N3.frac (-54999752189) (2144023503363) := rfl
  have hInt4 : (2144023503363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2144023503363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4596836782972952072309769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-54999752189 : Int) * (-54999752189 : Int) * (4596836782972952072309769 : Int) = (3024972740851410291721 : Int) * 2144023503363 * 2144023503363 := rfl
  have hBridge8 : (q11EdgeS002G003082F01LogY * q11EdgeS002G003082F01LogY) = N3.frac (3024972740851410291721) (4596836782972952072309769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082F01LogY ^ 2) = (q11EdgeS002G003082F01LogY * q11EdgeS002G003082F01LogY) := pow_two q11EdgeS002G003082F01LogY
  have hBridge10 : (q11EdgeS002G003082F01LogY ^ 2) = N3.frac (3024972740851410291721) (4596836782972952072309769) := hBridge9.trans hBridge8
  have hInt11 : (446515290201934664225519706362968190251228370344716094309244947125736993232361859073407982114556321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4596836782972952072309769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2052557910160095448992658754172538392227976892177882098466125694858472629228202816641211121172430431006406053089291108999849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (83730919728638179512887297238921873097595159285416877218111696750320790280798040869281 : Int) * (3024972740851410291721 : Int) * (2052557910160095448992658754172538392227976892177882098466125694858472629228202816641211121172430431006406053089291108999849 : Int) = (253283749745548057141938019417141672531150426203895169591469162278236295529623930828286449881139816637522601 : Int) * 446515290201934664225519706362968190251228370344716094309244947125736993232361859073407982114556321 * 4596836782972952072309769 := rfl
  have hBridge15 : (q11EdgeS002G003082F01LogP4 * (q11EdgeS002G003082F01LogY ^ 2)) = N3.frac (253283749745548057141938019417141672531150426203895169591469162278236295529623930828286449881139816637522601) (2052557910160095448992658754172538392227976892177882098466125694858472629228202816641211121172430431006406053089291108999849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2052557910160095448992658754172538392227976892177882098466125694858472629228202816641211121172430431006406053089291108999849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2052557910160095448992658754172538392227976892177882098466125694858472629228202816641211121172430431006406053089291108999849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (253283749745548057141938019417141672531150426203895169591469162278236295529623930828286449881139816637522601 : Int) * 2052557910160095448992658754172538392227976892177882098466125694858472629228202816641211121172430431006406053089291108999849 = (253283749745548057141938019417141672531150426203895169591469162278236295529623930828286449881139816637522601 : Int) * 2052557910160095448992658754172538392227976892177882098466125694858472629228202816641211121172430431006406053089291108999849 := rfl
  have hBridge19 : (q11EdgeS002G003082F01LogP4 * (q11EdgeS002G003082F01LogY ^ 2)) = q11EdgeS002G003082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082F01LogY ^ 2) 4 q11EdgeS002G003082F01LogP4 q11EdgeS002G003082F01LogP5 q11EdgeS002G003082F01LogP4_exact hBridge19
theorem q11EdgeS002G003082F01LogP6_exact : (q11EdgeS002G003082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G003082F01LogP6 := by
  have hBridge1 : q11EdgeS002G003082F01LogP6 = N3.frac (766176438680913200473370650358686474739986393903897206665863021410676617103984906553459610945758276908957026218238307032140686321) (9435273700606018740786332139242180710500823891248368375923091529348110642761194961025802878003580768828651207386296516965068297817915549780902224881) := rfl
  have hBridge2 : q11EdgeS002G003082F01LogP5 = N3.frac (253283749745548057141938019417141672531150426203895169591469162278236295529623930828286449881139816637522601) (2052557910160095448992658754172538392227976892177882098466125694858472629228202816641211121172430431006406053089291108999849) := rfl
  have hBridge3 : q11EdgeS002G003082F01LogY = N3.frac (-54999752189) (2144023503363) := rfl
  have hInt4 : (2144023503363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2144023503363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4596836782972952072309769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-54999752189 : Int) * (-54999752189 : Int) * (4596836782972952072309769 : Int) = (3024972740851410291721 : Int) * 2144023503363 * 2144023503363 := rfl
  have hBridge8 : (q11EdgeS002G003082F01LogY * q11EdgeS002G003082F01LogY) = N3.frac (3024972740851410291721) (4596836782972952072309769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082F01LogY ^ 2) = (q11EdgeS002G003082F01LogY * q11EdgeS002G003082F01LogY) := pow_two q11EdgeS002G003082F01LogY
  have hBridge10 : (q11EdgeS002G003082F01LogY ^ 2) = N3.frac (3024972740851410291721) (4596836782972952072309769) := hBridge9.trans hBridge8
  have hInt11 : (2052557910160095448992658754172538392227976892177882098466125694858472629228202816641211121172430431006406053089291108999849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4596836782972952072309769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9435273700606018740786332139242180710500823891248368375923091529348110642761194961025802878003580768828651207386296516965068297817915549780902224881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (253283749745548057141938019417141672531150426203895169591469162278236295529623930828286449881139816637522601 : Int) * (3024972740851410291721 : Int) * (9435273700606018740786332139242180710500823891248368375923091529348110642761194961025802878003580768828651207386296516965068297817915549780902224881 : Int) = (766176438680913200473370650358686474739986393903897206665863021410676617103984906553459610945758276908957026218238307032140686321 : Int) * 2052557910160095448992658754172538392227976892177882098466125694858472629228202816641211121172430431006406053089291108999849 * 4596836782972952072309769 := rfl
  have hBridge15 : (q11EdgeS002G003082F01LogP5 * (q11EdgeS002G003082F01LogY ^ 2)) = N3.frac (766176438680913200473370650358686474739986393903897206665863021410676617103984906553459610945758276908957026218238307032140686321) (9435273700606018740786332139242180710500823891248368375923091529348110642761194961025802878003580768828651207386296516965068297817915549780902224881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9435273700606018740786332139242180710500823891248368375923091529348110642761194961025802878003580768828651207386296516965068297817915549780902224881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9435273700606018740786332139242180710500823891248368375923091529348110642761194961025802878003580768828651207386296516965068297817915549780902224881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (766176438680913200473370650358686474739986393903897206665863021410676617103984906553459610945758276908957026218238307032140686321 : Int) * 9435273700606018740786332139242180710500823891248368375923091529348110642761194961025802878003580768828651207386296516965068297817915549780902224881 = (766176438680913200473370650358686474739986393903897206665863021410676617103984906553459610945758276908957026218238307032140686321 : Int) * 9435273700606018740786332139242180710500823891248368375923091529348110642761194961025802878003580768828651207386296516965068297817915549780902224881 := rfl
  have hBridge19 : (q11EdgeS002G003082F01LogP5 * (q11EdgeS002G003082F01LogY ^ 2)) = q11EdgeS002G003082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082F01LogY ^ 2) 5 q11EdgeS002G003082F01LogP5 q11EdgeS002G003082F01LogP6 q11EdgeS002G003082F01LogP5_exact hBridge19
def q11EdgeS002G003082F01LogPositive : QI := ⟨((2992070522295 : Rat) / 1099511627776), ((2992070522297 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G003082F01LogPositive_exact : logPos q11EdgeS002G003082F01LogArgument q11EdgeS002G003082F01LogK = q11EdgeS002G003082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G003082F01LogArgument q11EdgeS002G003082F01LogK q11EdgeS002G003082F01LogDown q11EdgeS002G003082F01LogUp q11EdgeS002G003082F01LogY q11EdgeS002G003082F01LogH0 q11EdgeS002G003082F01LogP6 q11EdgeS002G003082F01LogPositive
    q11EdgeS002G003082F01LogDown_exact q11EdgeS002G003082F01LogUp_exact q11EdgeS002G003082F01LogY_exact q11EdgeS002G003082F01LogH0_exact q11EdgeS002G003082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G003082F01LogDown = N3.frac (1044511875587) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G003082F01LogUp = N3.frac (261127968897) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G003082F01LogY = N3.frac (-54999752189) (2144023503363) := rfl
  have hBridge7 : q11EdgeS002G003082F01LogH0 = N3.frac (112915457611222482239137811928565648745310724389898991566447831737231139886560241977007812533085284346067734685493489442294964) (112890685058805249694596231479489611572538729069783515415636913217215994607551154915266611664483673705352332919911010994991695) := rfl
  have hBridge8 : q11EdgeS002G003082F01LogP6 = N3.frac (766176438680913200473370650358686474739986393903897206665863021410676617103984906553459610945758276908957026218238307032140686321) (9435273700606018740786332139242180710500823891248368375923091529348110642761194961025802878003580768828651207386296516965068297817915549780902224881) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1044511875587 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1044511875586 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G003082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2144023503363 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2144023503362 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-54999752189 : Int) * 1 < (0 : Int) * 2144023503363 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54999752188 rfl
  have hBridge16 : q11EdgeS002G003082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G003082F01LogY) = N3.frac (54999752189) (2144023503363) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-54999752189) (2144023503363))
  have hInt18 : (2144023503363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (112890685058805249694596231479489611572538729069783515415636913217215994607551154915266611664483673705352332919911010994991695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (242040282076828711121344198026392621682918553504196742825419771747958636163960343455666658154068726818266072231212721091681306360989570285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-54999752189 : Int) * (112915457611222482239137811928565648745310724389898991566447831737231139886560241977007812533085284346067734685493489442294964 : Int) * (242040282076828711121344198026392621682918553504196742825419771747958636163960343455666658154068726818266072231212721091681306360989570285 : Int) = (-6210322186924770428498033493090798851210108617248522750895631672544082058774806880355305125036659002636326324310741772499110835442676196 : Int) * 2144023503363 * 112890685058805249694596231479489611572538729069783515415636913217215994607551154915266611664483673705352332919911010994991695 := rfl
  have hBridge22 : (q11EdgeS002G003082F01LogY * q11EdgeS002G003082F01LogH0) = N3.frac (-6210322186924770428498033493090798851210108617248522750895631672544082058774806880355305125036659002636326324310741772499110835442676196) (242040282076828711121344198026392621682918553504196742825419771747958636163960343455666658154068726818266072231212721091681306360989570285) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (242040282076828711121344198026392621682918553504196742825419771747958636163960343455666658154068726818266072231212721091681306360989570285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (242040282076828711121344198026392621682918553504196742825419771747958636163960343455666658154068726818266072231212721091681306360989570285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-6210322186924770428498033493090798851210108617248522750895631672544082058774806880355305125036659002636326324310741772499110835442676196 : Int) * (242040282076828711121344198026392621682918553504196742825419771747958636163960343455666658154068726818266072231212721091681306360989570285 : Int) = (-12420644373849540856996066986181597702420217234497045501791263345088164117549613760710610250073318005272652648621483544998221670885352392 : Int) * 1 * 242040282076828711121344198026392621682918553504196742825419771747958636163960343455666658154068726818266072231212721091681306360989570285 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G003082F01LogY * q11EdgeS002G003082F01LogH0)) = N3.frac (-12420644373849540856996066986181597702420217234497045501791263345088164117549613760710610250073318005272652648621483544998221670885352392) (242040282076828711121344198026392621682918553504196742825419771747958636163960343455666658154068726818266072231212721091681306360989570285) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2144023503363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9435273700606018740786332139242180710500823891248368375923091529348110642761194961025802878003580768828651207386296516965068297817915549780902224881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20229448574762093876824345610604942618831916921612216880904205279802645711877802976126804130737085331242737787510347320781370296180134345307324215260322885774803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (54999752189 : Int) * (766176438680913200473370650358686474739986393903897206665863021410676617103984906553459610945758276908957026218238307032140686321 : Int) * (20229448574762093876824345610604942618831916921612216880904205279802645711877802976126804130737085331242737787510347320781370296180134345307324215260322885774803 : Int) = (42139514260500780070254263263273520074245259873946086647951785103406015139536008704836600682637057150688277356453482718914633805839382106669 : Int) * 2144023503363 * 9435273700606018740786332139242180710500823891248368375923091529348110642761194961025802878003580768828651207386296516965068297817915549780902224881 := rfl
  have hBridge32 : ((-q11EdgeS002G003082F01LogY) * q11EdgeS002G003082F01LogP6) = N3.frac (42139514260500780070254263263273520074245259873946086647951785103406015139536008704836600682637057150688277356453482718914633805839382106669) (20229448574762093876824345610604942618831916921612216880904205279802645711877802976126804130737085331242737787510347320781370296180134345307324215260322885774803) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2144023503363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2144023503363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4596836782972952072309769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-54999752189 : Int) * (-54999752189 : Int) * (4596836782972952072309769 : Int) = (3024972740851410291721 : Int) * 2144023503363 * 2144023503363 := rfl
  have hBridge37 : (q11EdgeS002G003082F01LogY * q11EdgeS002G003082F01LogY) = N3.frac (3024972740851410291721) (4596836782972952072309769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G003082F01LogY ^ 2) = (q11EdgeS002G003082F01LogY * q11EdgeS002G003082F01LogY) := pow_two q11EdgeS002G003082F01LogY
  have hBridge39 : (q11EdgeS002G003082F01LogY ^ 2) = N3.frac (3024972740851410291721) (4596836782972952072309769) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4596836782972952072309769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4596836782972952072309769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4596836782972952072309769 - (3024972740851410291721 : Int) * 1) * (4596836782972952072309769 : Int) = (4593811810232100662018048 : Int) * 1 * 4596836782972952072309769 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G003082F01LogY ^ 2)) = N3.frac (4593811810232100662018048) (4596836782972952072309769) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (20229448574762093876824345610604942618831916921612216880904205279802645711877802976126804130737085331242737787510347320781370296180134345307324215260322885774803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4596836782972952072309769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (20216136479208086730934115303480263135526475771021766657299743881908075426665407177837767261357972219945260503135261640214946065766755133667840369189948516990976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4593811810232100662018048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (42139514260500780070254263263273520074245259873946086647951785103406015139536008704836600682637057150688277356453482718914633805839382106669 : Int) * 4596836782972952072309769 * (20216136479208086730934115303480263135526475771021766657299743881908075426665407177837767261357972219945260503135261640214946065766755133667840369189948516990976 : Int) = (42139514260500780070254263263273520074245259873946086647951785103406015139536008704836600682637057150688277356453482718914633805839382106669 : Int) * 20229448574762093876824345610604942618831916921612216880904205279802645711877802976126804130737085331242737787510347320781370296180134345307324215260322885774803 * (4593811810232100662018048 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G003082F01LogY) * q11EdgeS002G003082F01LogP6) / ((1 : Rat) - (q11EdgeS002G003082F01LogY ^ 2))) = N3.frac (42139514260500780070254263263273520074245259873946086647951785103406015139536008704836600682637057150688277356453482718914633805839382106669) (20216136479208086730934115303480263135526475771021766657299743881908075426665407177837767261357972219945260503135261640214946065766755133667840369189948516990976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (20216136479208086730934115303480263135526475771021766657299743881908075426665407177837767261357972219945260503135261640214946065766755133667840369189948516990976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (10108068239604043365467057651740131567763237885510883328649871940954037713332703588918883630678986109972630251567630820107473032883377566833920184594974258495488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (42139514260500780070254263263273520074245259873946086647951785103406015139536008704836600682637057150688277356453482718914633805839382106669 : Int) * (10108068239604043365467057651740131567763237885510883328649871940954037713332703588918883630678986109972630251567630820107473032883377566833920184594974258495488 : Int) = (42139514260500780070254263263273520074245259873946086647951785103406015139536008704836600682637057150688277356453482718914633805839382106669 : Int) * 1 * 20216136479208086730934115303480263135526475771021766657299743881908075426665407177837767261357972219945260503135261640214946065766755133667840369189948516990976 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G003082F01LogY) * q11EdgeS002G003082F01LogP6) / ((1 : Rat) - (q11EdgeS002G003082F01LogY ^ 2)))) = N3.frac (42139514260500780070254263263273520074245259873946086647951785103406015139536008704836600682637057150688277356453482718914633805839382106669) (10108068239604043365467057651740131567763237885510883328649871940954037713332703588918883630678986109972630251567630820107473032883377566833920184594974258495488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS002G003082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS002G003082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G003082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G003082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((261127968897 : Int) * 1099511627776 - (1044511875587 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G003082F01LogUp - q11EdgeS002G003082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1044511875587 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1044511875587 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1044511875587 : Int) = (1 : Int) * 1099511627776 * (1044511875587 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G003082F01LogUp - q11EdgeS002G003082F01LogDown) / q11EdgeS002G003082F01LogDown) = N3.frac (1) (1044511875587) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (242040282076828711121344198026392621682918553504196742825419771747958636163960343455666658154068726818266072231212721091681306360989570285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (10108068239604043365467057651740131567763237885510883328649871940954037713332703588918883630678986109972630251567630820107473032883377566833920184594974258495488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (555943753178222385100688170845707236226978083703098583075742956752472074233298697390538599687344236048494663836219695105911016808585766175865610152723584217251840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-12420644373849540856996066986181597702420217234497045501791263345088164117549613760710610250073318005272652648621483544998221670885352392 : Int) * 10108068239604043365467057651740131567763237885510883328649871940954037713332703588918883630678986109972630251567630820107473032883377566833920184594974258495488 - (42139514260500780070254263263273520074245259873946086647951785103406015139536008704836600682637057150688277356453482718914633805839382106669 : Int) * 242040282076828711121344198026392621682918553504196742825419771747958636163960343455666658154068726818266072231212721091681306360989570285) * (555943753178222385100688170845707236226978083703098583075742956752472074233298697390538599687344236048494663836219695105911016808585766175865610152723584217251840 : Int) = (-28529051407641457869221310962145643565025493584737085571023456937139130215559983188582819691070800117329243916854426514454734101569731323558661779822477187852203 : Int) * 242040282076828711121344198026392621682918553504196742825419771747958636163960343455666658154068726818266072231212721091681306360989570285 * 10108068239604043365467057651740131567763237885510883328649871940954037713332703588918883630678986109972630251567630820107473032883377566833920184594974258495488 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G003082F01LogY * q11EdgeS002G003082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G003082F01LogY) * q11EdgeS002G003082F01LogP6) / ((1 : Rat) - (q11EdgeS002G003082F01LogY ^ 2))))) = N3.frac (-28529051407641457869221310962145643565025493584737085571023456937139130215559983188582819691070800117329243916854426514454734101569731323558661779822477187852203) (555943753178222385100688170845707236226978083703098583075742956752472074233298697390538599687344236048494663836219695105911016808585766175865610152723584217251840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G003082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (555943753178222385100688170845707236226978083703098583075742956752472074233298697390538599687344236048494663836219695105911016808585766175865610152723584217251840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (53018927877256620893544022640772555945108230943975313479971213984725196288423413981489047974333213429307428725835771093932248764856888406359253897926672384000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-28529051407641457869221310962145643565025493584737085571023456937139130215559983188582819691070800117329243916854426514454734101569731323558661779822477187852203 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 555943753178222385100688170845707236226978083703098583075742956752472074233298697390538599687344236048494663836219695105911016808585766175865610152723584217251840) * (53018927877256620893544022640772555945108230943975313479971213984725196288423413981489047974333213429307428725835771093932248764856888406359253897926672384000000000000000000000 : Int) = (144278939137835928371406060986238229190406273727315377597885266840192551878201707261274611010205087878092947470503191701261053655273489255753940961803888068196820635075965613637 : Int) * 555943753178222385100688170845707236226978083703098583075742956752472074233298697390538599687344236048494663836219695105911016808585766175865610152723584217251840 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G003082F01LogY * q11EdgeS002G003082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G003082F01LogY) * q11EdgeS002G003082F01LogP6) / ((1 : Rat) - (q11EdgeS002G003082F01LogY ^ 2))))) + ((q11EdgeS002G003082F01LogK : Rat) * L2.lo)) = N3.frac (144278939137835928371406060986238229190406273727315377597885266840192551878201707261274611010205087878092947470503191701261053655273489255753940961803888068196820635075965613637) (53018927877256620893544022640772555945108230943975313479971213984725196288423413981489047974333213429307428725835771093932248764856888406359253897926672384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (242040282076828711121344198026392621682918553504196742825419771747958636163960343455666658154068726818266072231212721091681306360989570285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (10108068239604043365467057651740131567763237885510883328649871940954037713332703588918883630678986109972630251567630820107473032883377566833920184594974258495488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (185314584392740795033562723615235745408992694567699527691914318917490691411099565796846199895781412016164887945406565035303672269528588725288536717574528072417280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-12420644373849540856996066986181597702420217234497045501791263345088164117549613760710610250073318005272652648621483544998221670885352392 : Int) * 10108068239604043365467057651740131567763237885510883328649871940954037713332703588918883630678986109972630251567630820107473032883377566833920184594974258495488 + (42139514260500780070254263263273520074245259873946086647951785103406015139536008704836600682637057150688277356453482718914633805839382106669 : Int) * 242040282076828711121344198026392621682918553504196742825419771747958636163960343455666658154068726818266072231212721091681306360989570285) * (185314584392740795033562723615235745408992694567699527691914318917490691411099565796846199895781412016164887945406565035303672269528588725288536717574528072417280 : Int) = (-9509683802547152621528654797830185919099174875258999454285492783668353561428428942402719341907279719932405947254783409293007864119949408159350687060048385372871 : Int) * 242040282076828711121344198026392621682918553504196742825419771747958636163960343455666658154068726818266072231212721091681306360989570285 * 10108068239604043365467057651740131567763237885510883328649871940954037713332703588918883630678986109972630251567630820107473032883377566833920184594974258495488 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G003082F01LogY * q11EdgeS002G003082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G003082F01LogY) * q11EdgeS002G003082F01LogP6) / ((1 : Rat) - (q11EdgeS002G003082F01LogY ^ 2))))) = N3.frac (-9509683802547152621528654797830185919099174875258999454285492783668353561428428942402719341907279719932405947254783409293007864119949408159350687060048385372871) (185314584392740795033562723615235745408992694567699527691914318917490691411099565796846199895781412016164887945406565035303672269528588725288536717574528072417280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (185314584392740795033562723615235745408992694567699527691914318917490691411099565796846199895781412016164887945406565035303672269528588725288536717574528072417280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1044511875587 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (185314584392740795033562723615235745408992694567699527691914318917490691411099565796846199895781412016164887945406565035303672269528588725288536717574528072417280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-9509683802547152621528654797830185919099174875258999454285492783668353561428428942402719341907279719932405947254783409293007864119949408159350687060048385372871 : Int) * 1044511875587 + (1 : Int) * 185314584392740795033562723615235745408992694567699527691914318917490691411099565796846199895781412016164887945406565035303672269528588725288536717574528072417280) * (185314584392740795033562723615235745408992694567699527691914318917490691411099565796846199895781412016164887945406565035303672269528588725288536717574528072417280 : Int) = (-9509683802369735218506217375125545096813060049875091500086938977300797199678367357833550690134178335800252447773898346353798069985260874232949496733235645215431 : Int) * 185314584392740795033562723615235745408992694567699527691914318917490691411099565796846199895781412016164887945406565035303672269528588725288536717574528072417280 * 1044511875587 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G003082F01LogY * q11EdgeS002G003082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G003082F01LogY) * q11EdgeS002G003082F01LogP6) / ((1 : Rat) - (q11EdgeS002G003082F01LogY ^ 2))))) + ((q11EdgeS002G003082F01LogUp - q11EdgeS002G003082F01LogDown) / q11EdgeS002G003082F01LogDown)) = N3.frac (-9509683802369735218506217375125545096813060049875091500086938977300797199678367357833550690134178335800252447773898346353798069985260874232949496733235645215431) (185314584392740795033562723615235745408992694567699527691914318917490691411099565796846199895781412016164887945406565035303672269528588725288536717574528072417280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G003082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (185314584392740795033562723615235745408992694567699527691914318917490691411099565796846199895781412016164887945406565035303672269528588725288536717574528072417280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (17672975959085540297848007546924185315036076981325104493323737994908398762807804660496349324777737809769142908611923697977416254952296135453084632642224128000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-9509683802369735218506217375125545096813060049875091500086938977300797199678367357833550690134178335800252447773898346353798069985260874232949496733235645215431 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 185314584392740795033562723615235745408992694567699527691914318917490691411099565796846199895781412016164887945406565035303672269528588725288536717574528072417280) * (17672975959085540297848007546924185315036076981325104493323737994908398762807804660496349324777737809769142908611923697977416254952296135453084632642224128000000000000000000000 : Int) = (48092979712628895966074665447760876716950211681284241161870065306417674564717616617650188479867603370923441118894756820456264003857910479853881242640872022847648187734764465641 : Int) * 185314584392740795033562723615235745408992694567699527691914318917490691411099565796846199895781412016164887945406565035303672269528588725288536717574528072417280 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G003082F01LogY * q11EdgeS002G003082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G003082F01LogY) * q11EdgeS002G003082F01LogP6) / ((1 : Rat) - (q11EdgeS002G003082F01LogY ^ 2))))) + ((q11EdgeS002G003082F01LogUp - q11EdgeS002G003082F01LogDown) / q11EdgeS002G003082F01LogDown)) + ((q11EdgeS002G003082F01LogK : Rat) * L2.hi)) = N3.frac (48092979712628895966074665447760876716950211681284241161870065306417674564717616617650188479867603370923441118894756820456264003857910479853881242640872022847648187734764465641) (17672975959085540297848007546924185315036076981325104493323737994908398762807804660496349324777737809769142908611923697977416254952296135453084632642224128000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (53018927877256620893544022640772555945108230943975313479971213984725196288423413981489047974333213429307428725835771093932248764856888406359253897926672384000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2992070522295 : Int) * 53018927877256620893544022640772555945108230943975313479971213984725196288423413981489047974333213429307428725835771093932248764856888406359253897926672384000000000000000000000 ≤ (144278939137835928371406060986238229190406273727315377597885266840192551878201707261274611010205087878092947470503191701261053655273489255753940961803888068196820635075965613637 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12262304967745392499476683081268757839456489563090269906302566123445508805345245986318260645516196083704075840988749213410203109399391264022753542557552340281033265020573581312 rfl
  have hInt115 : (144278939137835928371406060986238229190406273727315377597885266840192551878201707261274611010205087878092947470503191701261053655273489255753940961803888068196820635075965613637 : Int) * 1099511627776 < ((2992070522295 : Int)+1) * 53018927877256620893544022640772555945108230943975313479971213984725196288423413981489047974333213429307428725835771093932248764856888406359253897926672384000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40756622909511228394067339559503798105651741380885043573668647861279687483078167995170787328817017345603352884847021880522045655457497142336500355369120043718966734979426418687 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G003082F01LogY * q11EdgeS002G003082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G003082F01LogY) * q11EdgeS002G003082F01LogP6) / ((1 : Rat) - (q11EdgeS002G003082F01LogY ^ 2))))) + ((q11EdgeS002G003082F01LogK : Rat) * L2.lo))) = N3.frac (2992070522295) 1099511627776 := root129_rdn_cert (2992070522295 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (17672975959085540297848007546924185315036076981325104493323737994908398762807804660496349324777737809769142908611923697977416254952296135453084632642224128000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2992070522297 : Int)-1) * 17672975959085540297848007546924185315036076981325104493323737994908398762807804660496349324777737809769142908611923697977416254952296135453084632642224128000000000000000000000 < (48092979712628895966074665447760876716950211681284241161870065306417674564717616617650188479867603370923441118894756820456264003857910479853881242640872022847648187734764465641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5018022349072133873788569588497900440337274508763821826089105077910595059211264863438684742670939156521686310957397129689300948656920333347981661262363861627315760898733244415 rfl
  have hInt119 : (48092979712628895966074665447760876716950211681284241161870065306417674564717616617650188479867603370923441118894756820456264003857910479853881242640872022847648187734764465641 : Int) * 1099511627776 ≤ (2992070522297 : Int) * 17672975959085540297848007546924185315036076981325104493323737994908398762807804660496349324777737809769142908611923697977416254952296135453084632642224128000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12654953610013406424059437958426284874698802472561282667234632916997803703596539797057664582106798653247456597654526568288115306295375802105102971379860266372684239101266755584 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G003082F01LogY * q11EdgeS002G003082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G003082F01LogY) * q11EdgeS002G003082F01LogP6) / ((1 : Rat) - (q11EdgeS002G003082F01LogY ^ 2))))) + ((q11EdgeS002G003082F01LogUp - q11EdgeS002G003082F01LogDown) / q11EdgeS002G003082F01LogDown)) + ((q11EdgeS002G003082F01LogK : Rat) * L2.hi))) = N3.frac (2992070522297) 1099511627776 := root129_rup_cert (2992070522297 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G003082F01LogPositive.lo = N3.frac (2992070522295) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G003082F01LogPositive.hi = N3.frac (2992070522297) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2992070522295 : Int) * 1099511627776 = (2992070522295 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G003082F01LogY * q11EdgeS002G003082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G003082F01LogY) * q11EdgeS002G003082F01LogP6) / ((1 : Rat) - (q11EdgeS002G003082F01LogY ^ 2))))) + ((q11EdgeS002G003082F01LogK : Rat) * L2.lo))) = q11EdgeS002G003082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2992070522297 : Int) * 1099511627776 = (2992070522297 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G003082F01LogY * q11EdgeS002G003082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G003082F01LogY) * q11EdgeS002G003082F01LogP6) / ((1 : Rat) - (q11EdgeS002G003082F01LogY ^ 2))))) + ((q11EdgeS002G003082F01LogUp - q11EdgeS002G003082F01LogDown) / q11EdgeS002G003082F01LogDown)) + ((q11EdgeS002G003082F01LogK : Rat) * L2.hi))) = q11EdgeS002G003082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G003082F01LogValue : QI := ⟨((2992070522295 : Rat) / 1099511627776), ((2992070522297 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G003082F01LogValue_exact : logI q11EdgeS002G003082F01LogArgument = q11EdgeS002G003082F01LogValue := by
  refine q11LogI082_exact q11EdgeS002G003082F01LogArgument q11EdgeS002G003082F01LogK q11EdgeS002G003082F01LogPositive q11EdgeS002G003082F01LogValue q11EdgeS002G003082F01LogK_exact q11EdgeS002G003082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G003082F01LogArgument = N3.frac (23945207375372868165924151329255896881951801) (1575379045110745365820642712480070025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1575379045110745365820642712480070025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1575379045110745365820642712480070024999999 rfl
  have hInt7 : (0 : Int) * 1575379045110745365820642712480070025000000 < (23945207375372868165924151329255896881951801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23945207375372868165924151329255896881951800 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G003082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G003082F01LogPositive.lo = N3.frac (2992070522295) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G003082F01LogPositive.hi = N3.frac (2992070522297) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G003082F01LogValue.lo = N3.frac (2992070522295) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G003082F01LogValue.hi = N3.frac (2992070522297) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2992070522295 : Int) * 1099511627776 = (2992070522295 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G003082F01LogPositive.lo = q11EdgeS002G003082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2992070522297 : Int) * 1099511627776 = (2992070522297 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G003082F01LogPositive.hi = q11EdgeS002G003082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G003082F01AtanMagnitude : Rat := ((4889939383760013835349 : Rat) / 183576138225000000000)
def q11EdgeS002G003082F01AtanReduced : Rat := ((183576138225000000000 : Rat) / 4889939383760013835349)
def q11EdgeS002G003082F01AtanRatio : Rat := ((183576138225000000000 : Rat) / 4889939383760013835349)
def q11EdgeS002G003082F01AtanDown : Rat := ((10319355861 : Rat) / 274877906944)
def q11EdgeS002G003082F01AtanUp : Rat := ((41277423445 : Rat) / 1099511627776)
def q11EdgeS002G003082F01AtanIndex : Nat := 0
theorem q11EdgeS002G003082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G003082F01AtanArgument = q11EdgeS002G003082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS002G003082F01AtanArgument = N3.frac (4889939383760013835349) (183576138225000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (183576138225000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 183576138224999999999 rfl
  have hInt5 : (0 : Int) * 183576138225000000000 ≤ (4889939383760013835349 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4889939383760013835349 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G003082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G003082F01AtanMagnitude = N3.frac (4889939383760013835349) (183576138225000000000) := rfl
  have hInt8 : (183576138225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (183576138225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4889939383760013835349 : Int) * 183576138225000000000 = (4889939383760013835349 : Int) * 183576138225000000000 := rfl
  have hBridge11 : q11EdgeS002G003082F01AtanArgument = q11EdgeS002G003082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G003082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS002G003082F01AtanMagnitude = q11EdgeS002G003082F01AtanReduced := by
  have hBridge1 : q11EdgeS002G003082F01AtanMagnitude = N3.frac (4889939383760013835349) (183576138225000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (183576138225000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 183576138224999999999 rfl
  have hInt5 : (1 : Int) * 183576138225000000000 < (4889939383760013835349 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4706363245535013835348 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G003082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (183576138225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4889939383760013835349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4889939383760013835349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 183576138225000000000 * (4889939383760013835349 : Int) = (183576138225000000000 : Int) * 1 * (4889939383760013835349 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G003082F01AtanMagnitude) = N3.frac (183576138225000000000) (4889939383760013835349) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G003082F01AtanReduced = N3.frac (183576138225000000000) (4889939383760013835349) := rfl
  have hInt14 : (4889939383760013835349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4889939383760013835349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (183576138225000000000 : Int) * 4889939383760013835349 = (183576138225000000000 : Int) * 4889939383760013835349 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G003082F01AtanMagnitude) = q11EdgeS002G003082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G003082F01AtanIndex_exact : atIdx q11EdgeS002G003082F01AtanReduced = q11EdgeS002G003082F01AtanIndex := by
  have hBridge1 : q11EdgeS002G003082F01AtanReduced = N3.frac (183576138225000000000) (4889939383760013835349) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (4889939383760013835349 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4889939383760013835348 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (183576138225000000000 : Int) * 8 < (1 : Int) * 4889939383760013835349 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3421330277960013835348 rfl
  have hBridge13 : q11EdgeS002G003082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G003082F01AtanIndex]
theorem q11EdgeS002G003082F01AtanRatio_exact : (q11EdgeS002G003082F01AtanReduced - (q11EdgeS002G003082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS002G003082F01AtanReduced * ((q11EdgeS002G003082F01AtanIndex : Rat) / 4)) = q11EdgeS002G003082F01AtanRatio := by
  have hBridge1 : q11EdgeS002G003082F01AtanReduced = N3.frac (183576138225000000000) (4889939383760013835349) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G003082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G003082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G003082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G003082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (4889939383760013835349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4889939383760013835349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((183576138225000000000 : Int) * 1 - (0 : Int) * 4889939383760013835349) * (4889939383760013835349 : Int) = (183576138225000000000 : Int) * 4889939383760013835349 * 1 := rfl
  have hBridge16 : (q11EdgeS002G003082F01AtanReduced - ((q11EdgeS002G003082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (183576138225000000000) (4889939383760013835349) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (4889939383760013835349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (183576138225000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4889939383760013835349 * 1 := rfl
  have hBridge22 : (q11EdgeS002G003082F01AtanReduced * ((q11EdgeS002G003082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G003082F01AtanReduced * ((q11EdgeS002G003082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (4889939383760013835349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4889939383760013835349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (183576138225000000000 : Int) * 1 * (4889939383760013835349 : Int) = (183576138225000000000 : Int) * 4889939383760013835349 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G003082F01AtanReduced - ((q11EdgeS002G003082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G003082F01AtanReduced * ((q11EdgeS002G003082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (183576138225000000000) (4889939383760013835349) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G003082F01AtanRatio = N3.frac (183576138225000000000) (4889939383760013835349) := rfl
  have hInt35 : (4889939383760013835349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (4889939383760013835349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (183576138225000000000 : Int) * 4889939383760013835349 = (183576138225000000000 : Int) * 4889939383760013835349 := rfl
  have hBridge38 : ((q11EdgeS002G003082F01AtanReduced - ((q11EdgeS002G003082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G003082F01AtanReduced * ((q11EdgeS002G003082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G003082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G003082F01AtanDown_exact : rdn q11EdgeS002G003082F01AtanRatio = q11EdgeS002G003082F01AtanDown := by
  have hBridge1 : q11EdgeS002G003082F01AtanRatio = N3.frac (183576138225000000000) (4889939383760013835349) := rfl
  have hInt2 : 0 < (4889939383760013835349 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (41277423444 : Int) * 4889939383760013835349 ≤ (183576138225000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1647217380600831478044 rfl
  have hInt4 : (183576138225000000000 : Int) * 1099511627776 < ((41277423444 : Int)+1) * 4889939383760013835349 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3242722003159182357304 rfl
  have hBridge5 : (rdn q11EdgeS002G003082F01AtanRatio) = N3.frac (41277423444) 1099511627776 := root129_rdn_cert (41277423444 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G003082F01AtanDown = N3.frac (10319355861) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (41277423444 : Int) * 274877906944 = (10319355861 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G003082F01AtanRatio) = q11EdgeS002G003082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G003082F01AtanUp_exact : rup q11EdgeS002G003082F01AtanRatio = q11EdgeS002G003082F01AtanUp := by
  have hBridge1 : q11EdgeS002G003082F01AtanRatio = N3.frac (183576138225000000000) (4889939383760013835349) := rfl
  have hInt2 : 0 < (4889939383760013835349 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((41277423445 : Int)-1) * 4889939383760013835349 < (183576138225000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1647217380600831478043 rfl
  have hInt4 : (183576138225000000000 : Int) * 1099511627776 ≤ (41277423445 : Int) * 4889939383760013835349 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3242722003159182357305 rfl
  have hBridge5 : (rup q11EdgeS002G003082F01AtanRatio) = N3.frac (41277423445) 1099511627776 := root129_rup_cert (41277423445 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G003082F01AtanUp = N3.frac (41277423445) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (41277423445 : Int) * 1099511627776 = (41277423445 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G003082F01AtanRatio) = q11EdgeS002G003082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G003082F01AtanH0 : Rat := ((947665736915572890020681205293840433730213296826878200452470753259483340456000295213580864388233219294294288013614357 : Rat) / (385 * 2 ^ 380))
def q11EdgeS002G003082F01AtanH1 : Rat := ((12537541288086426147229224041825582969637956676530137343396834689934853699176510020555205993929 : Rat) / (1155 * 2 ^ 304))
def q11EdgeS002G003082F01AtanH2 : Rat := ((33181253911965067584264668045474987312782360792213565588716026602531237 : Rat) / (385 * 2 ^ 228))
def q11EdgeS002G003082F01AtanH3 : Rat := ((62730139094446464729404520640071087894974671575 : Rat) / (77 * 2 ^ 152))
def q11EdgeS002G003082F01AtanH4 : Rat := ((830178099036583962148607 : Rat) / (99 * 2 ^ 76))
def q11EdgeS002G003082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G003082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G003082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G003082F01AtanP1 : Rat := ((106489105385955051321 : Rat) / (1 * 2 ^ 76))
def q11EdgeS002G003082F01AtanP2 : Rat := ((11339929565901041119766017050195743845041 : Rat) / (1 * 2 ^ 152))
def q11EdgeS002G003082F01AtanP3 : Rat := ((1207578954612543484995942542076709254987734127113569026349161 : Rat) / (1 * 2 ^ 228))
def q11EdgeS002G003082F01AtanP4 : Rat := ((128594002559596574892442600359126807212844115601866799227264243550971435020291681 : Rat) / (1 * 2 ^ 304))
def q11EdgeS002G003082F01AtanP5 : Rat := ((13693860290570653278823585199784596158256794283539455386417418193409744258019941431297197416744360601 : Rat) / (1 * 2 ^ 380))
def q11EdgeS002G003082F01AtanP6 : Rat := ((1458246931623123358157039499421161585967284231828493311887429949020045089481209584256829102875142998780790425496285403921 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS002G003082F01AtanH6_exact : hsum (-q11EdgeS002G003082F01AtanDown ^ 2) 6 0 = q11EdgeS002G003082F01AtanH6 := by
  have hBridge1 : q11EdgeS002G003082F01AtanDown = N3.frac (10319355861) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10319355861 : Int) * (10319355861 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (106489105385955051321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G003082F01AtanDown * q11EdgeS002G003082F01AtanDown) = N3.frac (106489105385955051321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082F01AtanDown ^ 2) = (q11EdgeS002G003082F01AtanDown * q11EdgeS002G003082F01AtanDown) := pow_two q11EdgeS002G003082F01AtanDown
  have hBridge8 : (q11EdgeS002G003082F01AtanDown ^ 2) = N3.frac (106489105385955051321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G003082F01AtanDown ^ 2)) = N3.frac (-106489105385955051321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (106489105385955051321) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G003082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G003082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G003082F01AtanH5_exact : hsum (-q11EdgeS002G003082F01AtanDown ^ 2) 5 1 = q11EdgeS002G003082F01AtanH5 := by
  have hBridge1 : q11EdgeS002G003082F01AtanDown = N3.frac (10319355861) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10319355861 : Int) * (10319355861 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (106489105385955051321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G003082F01AtanDown * q11EdgeS002G003082F01AtanDown) = N3.frac (106489105385955051321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082F01AtanDown ^ 2) = (q11EdgeS002G003082F01AtanDown * q11EdgeS002G003082F01AtanDown) := pow_two q11EdgeS002G003082F01AtanDown
  have hBridge8 : (q11EdgeS002G003082F01AtanDown ^ 2) = N3.frac (106489105385955051321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G003082F01AtanDown ^ 2)) = N3.frac (-106489105385955051321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (106489105385955051321) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G003082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G003082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-106489105385955051321 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G003082F01AtanDown ^ 2)) * q11EdgeS002G003082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G003082F01AtanDown ^ 2)) * q11EdgeS002G003082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G003082F01AtanDown ^ 2)) * q11EdgeS002G003082F01AtanH6)) = q11EdgeS002G003082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G003082F01AtanDown ^ 2) 5 0 q11EdgeS002G003082F01AtanH6 q11EdgeS002G003082F01AtanH5 q11EdgeS002G003082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d258f6ae2dc5904c : q11EdgeS002G003082F01AtanH4 = N3.frac (830178099036583962148607) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G003082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082F01AtanH4_exact : hsum (-q11EdgeS002G003082F01AtanDown ^ 2) 4 2 = q11EdgeS002G003082F01AtanH4 := by
  have hBridge1 : q11EdgeS002G003082F01AtanDown = N3.frac (10319355861) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10319355861 : Int) * (10319355861 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (106489105385955051321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G003082F01AtanDown * q11EdgeS002G003082F01AtanDown) = N3.frac (106489105385955051321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082F01AtanDown ^ 2) = (q11EdgeS002G003082F01AtanDown * q11EdgeS002G003082F01AtanDown) := pow_two q11EdgeS002G003082F01AtanDown
  have hBridge8 : (q11EdgeS002G003082F01AtanDown ^ 2) = N3.frac (106489105385955051321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G003082F01AtanDown ^ 2)) = N3.frac (-106489105385955051321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (106489105385955051321) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G003082F01AtanH4 = N3.frac (830178099036583962148607) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_d258f6ae2dc5904c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G003082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-106489105385955051321 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-106489105385955051321 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G003082F01AtanDown ^ 2)) * q11EdgeS002G003082F01AtanH5) = N3.frac (-106489105385955051321) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-106489105385955051321 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (830178099036583962148607 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G003082F01AtanDown ^ 2)) * q11EdgeS002G003082F01AtanH5)) = N3.frac (830178099036583962148607) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (830178099036583962148607 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (830178099036583962148607 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G003082F01AtanDown ^ 2)) * q11EdgeS002G003082F01AtanH5)) = q11EdgeS002G003082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G003082F01AtanDown ^ 2) 4 1 q11EdgeS002G003082F01AtanH5 q11EdgeS002G003082F01AtanH4 q11EdgeS002G003082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_2e77331e66fe34fd : q11EdgeS002G003082F01AtanH3 = N3.frac (62730139094446464729404520640071087894974671575) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G003082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082F01AtanH3_exact : hsum (-q11EdgeS002G003082F01AtanDown ^ 2) 3 3 = q11EdgeS002G003082F01AtanH3 := by
  have hBridge1 : q11EdgeS002G003082F01AtanDown = N3.frac (10319355861) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10319355861 : Int) * (10319355861 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (106489105385955051321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G003082F01AtanDown * q11EdgeS002G003082F01AtanDown) = N3.frac (106489105385955051321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082F01AtanDown ^ 2) = (q11EdgeS002G003082F01AtanDown * q11EdgeS002G003082F01AtanDown) := pow_two q11EdgeS002G003082F01AtanDown
  have hBridge8 : (q11EdgeS002G003082F01AtanDown ^ 2) = N3.frac (106489105385955051321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G003082F01AtanDown ^ 2)) = N3.frac (-106489105385955051321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (106489105385955051321) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G003082F01AtanH3 = N3.frac (62730139094446464729404520640071087894974671575) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_2e77331e66fe34fd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G003082F01AtanH4 = N3.frac (830178099036583962148607) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_d258f6ae2dc5904c
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-106489105385955051321 : Int) * (830178099036583962148607 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-9822769230824291022866002243814015123739983 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G003082F01AtanDown ^ 2)) * q11EdgeS002G003082F01AtanH4) = N3.frac (-9822769230824291022866002243814015123739983) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-9822769230824291022866002243814015123739983 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62730139094446464729404520640071087894974671575 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G003082F01AtanDown ^ 2)) * q11EdgeS002G003082F01AtanH4)) = N3.frac (62730139094446464729404520640071087894974671575) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62730139094446464729404520640071087894974671575 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62730139094446464729404520640071087894974671575 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G003082F01AtanDown ^ 2)) * q11EdgeS002G003082F01AtanH4)) = q11EdgeS002G003082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G003082F01AtanDown ^ 2) 3 2 q11EdgeS002G003082F01AtanH4 q11EdgeS002G003082F01AtanH3 q11EdgeS002G003082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d0666fc3c5bfd1aa : q11EdgeS002G003082F01AtanH2 = N3.frac (33181253911965067584264668045474987312782360792213565588716026602531237) (((385 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G003082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082F01AtanH2_exact : hsum (-q11EdgeS002G003082F01AtanDown ^ 2) 2 4 = q11EdgeS002G003082F01AtanH2 := by
  have hBridge1 : q11EdgeS002G003082F01AtanDown = N3.frac (10319355861) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10319355861 : Int) * (10319355861 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (106489105385955051321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G003082F01AtanDown * q11EdgeS002G003082F01AtanDown) = N3.frac (106489105385955051321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082F01AtanDown ^ 2) = (q11EdgeS002G003082F01AtanDown * q11EdgeS002G003082F01AtanDown) := pow_two q11EdgeS002G003082F01AtanDown
  have hBridge8 : (q11EdgeS002G003082F01AtanDown ^ 2) = N3.frac (106489105385955051321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G003082F01AtanDown ^ 2)) = N3.frac (-106489105385955051321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (106489105385955051321) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G003082F01AtanH2 = N3.frac (33181253911965067584264668045474987312782360792213565588716026602531237) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_d0666fc3c5bfd1aa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G003082F01AtanH3 = N3.frac (62730139094446464729404520640071087894974671575) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_2e77331e66fe34fd
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-106489105385955051321 : Int) * (62730139094446464729404520640071087894974671575 : Int) * (((77 * 2 ^ 228 : Nat) : Int) : Int) = (-6680076392904128553018908346639535427720227271283941600724244900575 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G003082F01AtanDown ^ 2)) * q11EdgeS002G003082F01AtanH3) = N3.frac (-6680076392904128553018908346639535427720227271283941600724244900575) (((77 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 228 : Nat) : Int) + (-6680076392904128553018908346639535427720227271283941600724244900575 : Int) * 5) * (((385 * 2 ^ 228 : Nat) : Int) : Int) = (33181253911965067584264668045474987312782360792213565588716026602531237 : Int) * 5 * ((77 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G003082F01AtanDown ^ 2)) * q11EdgeS002G003082F01AtanH3)) = N3.frac (33181253911965067584264668045474987312782360792213565588716026602531237) (((385 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (33181253911965067584264668045474987312782360792213565588716026602531237 : Int) * ((385 * 2 ^ 228 : Nat) : Int) = (33181253911965067584264668045474987312782360792213565588716026602531237 : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G003082F01AtanDown ^ 2)) * q11EdgeS002G003082F01AtanH3)) = q11EdgeS002G003082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G003082F01AtanDown ^ 2) 2 3 q11EdgeS002G003082F01AtanH3 q11EdgeS002G003082F01AtanH2 q11EdgeS002G003082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_73be8293831a3806 : q11EdgeS002G003082F01AtanH1 = N3.frac (12537541288086426147229224041825582969637956676530137343396834689934853699176510020555205993929) (((1155 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G003082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082F01AtanH1_exact : hsum (-q11EdgeS002G003082F01AtanDown ^ 2) 1 5 = q11EdgeS002G003082F01AtanH1 := by
  have hBridge1 : q11EdgeS002G003082F01AtanDown = N3.frac (10319355861) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10319355861 : Int) * (10319355861 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (106489105385955051321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G003082F01AtanDown * q11EdgeS002G003082F01AtanDown) = N3.frac (106489105385955051321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082F01AtanDown ^ 2) = (q11EdgeS002G003082F01AtanDown * q11EdgeS002G003082F01AtanDown) := pow_two q11EdgeS002G003082F01AtanDown
  have hBridge8 : (q11EdgeS002G003082F01AtanDown ^ 2) = N3.frac (106489105385955051321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G003082F01AtanDown ^ 2)) = N3.frac (-106489105385955051321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (106489105385955051321) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G003082F01AtanH1 = N3.frac (12537541288086426147229224041825582969637956676530137343396834689934853699176510020555205993929) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_73be8293831a3806
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G003082F01AtanH2 = N3.frac (33181253911965067584264668045474987312782360792213565588716026602531237) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_d0666fc3c5bfd1aa
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-106489105385955051321 : Int) * (33181253911965067584264668045474987312782360792213565588716026602531237 : Int) * (((385 * 2 ^ 304 : Nat) : Int) : Int) = (-3533442044669381394800466258728834146362876150676653507263492696045035788548029844840614077 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G003082F01AtanDown ^ 2)) * q11EdgeS002G003082F01AtanH2) = N3.frac (-3533442044669381394800466258728834146362876150676653507263492696045035788548029844840614077) (((385 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 304 : Nat) : Int) + (-3533442044669381394800466258728834146362876150676653507263492696045035788548029844840614077 : Int) * 3) * (((1155 * 2 ^ 304 : Nat) : Int) : Int) = (12537541288086426147229224041825582969637956676530137343396834689934853699176510020555205993929 : Int) * 3 * ((385 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G003082F01AtanDown ^ 2)) * q11EdgeS002G003082F01AtanH2)) = N3.frac (12537541288086426147229224041825582969637956676530137343396834689934853699176510020555205993929) (((1155 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (12537541288086426147229224041825582969637956676530137343396834689934853699176510020555205993929 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) = (12537541288086426147229224041825582969637956676530137343396834689934853699176510020555205993929 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G003082F01AtanDown ^ 2)) * q11EdgeS002G003082F01AtanH2)) = q11EdgeS002G003082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G003082F01AtanDown ^ 2) 1 4 q11EdgeS002G003082F01AtanH2 q11EdgeS002G003082F01AtanH1 q11EdgeS002G003082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_fbc09b213300cabb : q11EdgeS002G003082F01AtanH0 = N3.frac (947665736915572890020681205293840433730213296826878200452470753259483340456000295213580864388233219294294288013614357) (((385 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G003082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082F01AtanH0_exact : hsum (-q11EdgeS002G003082F01AtanDown ^ 2) 0 6 = q11EdgeS002G003082F01AtanH0 := by
  have hBridge1 : q11EdgeS002G003082F01AtanDown = N3.frac (10319355861) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10319355861 : Int) * (10319355861 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (106489105385955051321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G003082F01AtanDown * q11EdgeS002G003082F01AtanDown) = N3.frac (106489105385955051321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082F01AtanDown ^ 2) = (q11EdgeS002G003082F01AtanDown * q11EdgeS002G003082F01AtanDown) := pow_two q11EdgeS002G003082F01AtanDown
  have hBridge8 : (q11EdgeS002G003082F01AtanDown ^ 2) = N3.frac (106489105385955051321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G003082F01AtanDown ^ 2)) = N3.frac (-106489105385955051321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (106489105385955051321) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G003082F01AtanH0 = N3.frac (947665736915572890020681205293840433730213296826878200452470753259483340456000295213580864388233219294294288013614357) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_fbc09b213300cabb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G003082F01AtanH1 = N3.frac (12537541288086426147229224041825582969637956676530137343396834689934853699176510020555205993929) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_73be8293831a3806
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-106489105385955051321 : Int) * (12537541288086426147229224041825582969637956676530137343396834689934853699176510020555205993929 : Int) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (-445037185169266024783197115865273454517929368696609995035056780179339670651335123574917369935063312615198003143403 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G003082F01AtanDown ^ 2)) * q11EdgeS002G003082F01AtanH1) = N3.frac (-445037185169266024783197115865273454517929368696609995035056780179339670651335123574917369935063312615198003143403) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 380 : Nat) : Int) + (-445037185169266024783197115865273454517929368696609995035056780179339670651335123574917369935063312615198003143403 : Int) * 1) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (947665736915572890020681205293840433730213296826878200452470753259483340456000295213580864388233219294294288013614357 : Int) * 1 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G003082F01AtanDown ^ 2)) * q11EdgeS002G003082F01AtanH1)) = N3.frac (947665736915572890020681205293840433730213296826878200452470753259483340456000295213580864388233219294294288013614357) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (947665736915572890020681205293840433730213296826878200452470753259483340456000295213580864388233219294294288013614357 : Int) * ((385 * 2 ^ 380 : Nat) : Int) = (947665736915572890020681205293840433730213296826878200452470753259483340456000295213580864388233219294294288013614357 : Int) * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G003082F01AtanDown ^ 2)) * q11EdgeS002G003082F01AtanH1)) = q11EdgeS002G003082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G003082F01AtanDown ^ 2) 0 5 q11EdgeS002G003082F01AtanH1 q11EdgeS002G003082F01AtanH0 q11EdgeS002G003082F01AtanH1_exact hBridge33
theorem q11EdgeS002G003082F01AtanP0_exact : (q11EdgeS002G003082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G003082F01AtanP0 := by
  have hBridge1 : q11EdgeS002G003082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G003082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_07dbf5e448cb2d8e : q11EdgeS002G003082F01AtanP1 = N3.frac (106489105385955051321) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G003082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082F01AtanP1_exact : (q11EdgeS002G003082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G003082F01AtanP1 := by
  have hBridge1 : q11EdgeS002G003082F01AtanP1 = N3.frac (106489105385955051321) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_07dbf5e448cb2d8e
  have hBridge2 : q11EdgeS002G003082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G003082F01AtanDown = N3.frac (10319355861) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10319355861 : Int) * (10319355861 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (106489105385955051321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G003082F01AtanDown * q11EdgeS002G003082F01AtanDown) = N3.frac (106489105385955051321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082F01AtanDown ^ 2) = (q11EdgeS002G003082F01AtanDown * q11EdgeS002G003082F01AtanDown) := pow_two q11EdgeS002G003082F01AtanDown
  have hBridge10 : (q11EdgeS002G003082F01AtanDown ^ 2) = N3.frac (106489105385955051321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (106489105385955051321 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (106489105385955051321 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G003082F01AtanP0 * (q11EdgeS002G003082F01AtanDown ^ 2)) = N3.frac (106489105385955051321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (106489105385955051321 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (106489105385955051321 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G003082F01AtanP0 * (q11EdgeS002G003082F01AtanDown ^ 2)) = q11EdgeS002G003082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082F01AtanDown ^ 2) 0 q11EdgeS002G003082F01AtanP0 q11EdgeS002G003082F01AtanP1 q11EdgeS002G003082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_35f5d84ae721fd60 : q11EdgeS002G003082F01AtanP2 = N3.frac (11339929565901041119766017050195743845041) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G003082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082F01AtanP2_exact : (q11EdgeS002G003082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G003082F01AtanP2 := by
  have hBridge1 : q11EdgeS002G003082F01AtanP2 = N3.frac (11339929565901041119766017050195743845041) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_35f5d84ae721fd60
  have hBridge2 : q11EdgeS002G003082F01AtanP1 = N3.frac (106489105385955051321) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_07dbf5e448cb2d8e
  have hBridge3 : q11EdgeS002G003082F01AtanDown = N3.frac (10319355861) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10319355861 : Int) * (10319355861 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (106489105385955051321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G003082F01AtanDown * q11EdgeS002G003082F01AtanDown) = N3.frac (106489105385955051321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082F01AtanDown ^ 2) = (q11EdgeS002G003082F01AtanDown * q11EdgeS002G003082F01AtanDown) := pow_two q11EdgeS002G003082F01AtanDown
  have hBridge10 : (q11EdgeS002G003082F01AtanDown ^ 2) = N3.frac (106489105385955051321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (106489105385955051321 : Int) * (106489105385955051321 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (11339929565901041119766017050195743845041 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G003082F01AtanP1 * (q11EdgeS002G003082F01AtanDown ^ 2)) = N3.frac (11339929565901041119766017050195743845041) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11339929565901041119766017050195743845041 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (11339929565901041119766017050195743845041 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G003082F01AtanP1 * (q11EdgeS002G003082F01AtanDown ^ 2)) = q11EdgeS002G003082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082F01AtanDown ^ 2) 1 q11EdgeS002G003082F01AtanP1 q11EdgeS002G003082F01AtanP2 q11EdgeS002G003082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_68ac9aab3eb8052f : q11EdgeS002G003082F01AtanP3 = N3.frac (1207578954612543484995942542076709254987734127113569026349161) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G003082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082F01AtanP3_exact : (q11EdgeS002G003082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G003082F01AtanP3 := by
  have hBridge1 : q11EdgeS002G003082F01AtanP3 = N3.frac (1207578954612543484995942542076709254987734127113569026349161) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_68ac9aab3eb8052f
  have hBridge2 : q11EdgeS002G003082F01AtanP2 = N3.frac (11339929565901041119766017050195743845041) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_35f5d84ae721fd60
  have hBridge3 : q11EdgeS002G003082F01AtanDown = N3.frac (10319355861) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10319355861 : Int) * (10319355861 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (106489105385955051321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G003082F01AtanDown * q11EdgeS002G003082F01AtanDown) = N3.frac (106489105385955051321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082F01AtanDown ^ 2) = (q11EdgeS002G003082F01AtanDown * q11EdgeS002G003082F01AtanDown) := pow_two q11EdgeS002G003082F01AtanDown
  have hBridge10 : (q11EdgeS002G003082F01AtanDown ^ 2) = N3.frac (106489105385955051321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11339929565901041119766017050195743845041 : Int) * (106489105385955051321 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (1207578954612543484995942542076709254987734127113569026349161 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G003082F01AtanP2 * (q11EdgeS002G003082F01AtanDown ^ 2)) = N3.frac (1207578954612543484995942542076709254987734127113569026349161) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1207578954612543484995942542076709254987734127113569026349161 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (1207578954612543484995942542076709254987734127113569026349161 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G003082F01AtanP2 * (q11EdgeS002G003082F01AtanDown ^ 2)) = q11EdgeS002G003082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082F01AtanDown ^ 2) 2 q11EdgeS002G003082F01AtanP2 q11EdgeS002G003082F01AtanP3 q11EdgeS002G003082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_405697bd600f55ff : q11EdgeS002G003082F01AtanP4 = N3.frac (128594002559596574892442600359126807212844115601866799227264243550971435020291681) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G003082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082F01AtanP4_exact : (q11EdgeS002G003082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G003082F01AtanP4 := by
  have hBridge1 : q11EdgeS002G003082F01AtanP4 = N3.frac (128594002559596574892442600359126807212844115601866799227264243550971435020291681) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_405697bd600f55ff
  have hBridge2 : q11EdgeS002G003082F01AtanP3 = N3.frac (1207578954612543484995942542076709254987734127113569026349161) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_68ac9aab3eb8052f
  have hBridge3 : q11EdgeS002G003082F01AtanDown = N3.frac (10319355861) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10319355861 : Int) * (10319355861 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (106489105385955051321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G003082F01AtanDown * q11EdgeS002G003082F01AtanDown) = N3.frac (106489105385955051321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082F01AtanDown ^ 2) = (q11EdgeS002G003082F01AtanDown * q11EdgeS002G003082F01AtanDown) := pow_two q11EdgeS002G003082F01AtanDown
  have hBridge10 : (q11EdgeS002G003082F01AtanDown ^ 2) = N3.frac (106489105385955051321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1207578954612543484995942542076709254987734127113569026349161 : Int) * (106489105385955051321 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (128594002559596574892442600359126807212844115601866799227264243550971435020291681 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G003082F01AtanP3 * (q11EdgeS002G003082F01AtanDown ^ 2)) = N3.frac (128594002559596574892442600359126807212844115601866799227264243550971435020291681) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (128594002559596574892442600359126807212844115601866799227264243550971435020291681 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (128594002559596574892442600359126807212844115601866799227264243550971435020291681 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G003082F01AtanP3 * (q11EdgeS002G003082F01AtanDown ^ 2)) = q11EdgeS002G003082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082F01AtanDown ^ 2) 3 q11EdgeS002G003082F01AtanP3 q11EdgeS002G003082F01AtanP4 q11EdgeS002G003082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_08f4d625c400ead0 : q11EdgeS002G003082F01AtanP5 = N3.frac (13693860290570653278823585199784596158256794283539455386417418193409744258019941431297197416744360601) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G003082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082F01AtanP5_exact : (q11EdgeS002G003082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G003082F01AtanP5 := by
  have hBridge1 : q11EdgeS002G003082F01AtanP5 = N3.frac (13693860290570653278823585199784596158256794283539455386417418193409744258019941431297197416744360601) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_08f4d625c400ead0
  have hBridge2 : q11EdgeS002G003082F01AtanP4 = N3.frac (128594002559596574892442600359126807212844115601866799227264243550971435020291681) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_405697bd600f55ff
  have hBridge3 : q11EdgeS002G003082F01AtanDown = N3.frac (10319355861) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10319355861 : Int) * (10319355861 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (106489105385955051321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G003082F01AtanDown * q11EdgeS002G003082F01AtanDown) = N3.frac (106489105385955051321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082F01AtanDown ^ 2) = (q11EdgeS002G003082F01AtanDown * q11EdgeS002G003082F01AtanDown) := pow_two q11EdgeS002G003082F01AtanDown
  have hBridge10 : (q11EdgeS002G003082F01AtanDown ^ 2) = N3.frac (106489105385955051321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (128594002559596574892442600359126807212844115601866799227264243550971435020291681 : Int) * (106489105385955051321 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (13693860290570653278823585199784596158256794283539455386417418193409744258019941431297197416744360601 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G003082F01AtanP4 * (q11EdgeS002G003082F01AtanDown ^ 2)) = N3.frac (13693860290570653278823585199784596158256794283539455386417418193409744258019941431297197416744360601) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13693860290570653278823585199784596158256794283539455386417418193409744258019941431297197416744360601 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (13693860290570653278823585199784596158256794283539455386417418193409744258019941431297197416744360601 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G003082F01AtanP4 * (q11EdgeS002G003082F01AtanDown ^ 2)) = q11EdgeS002G003082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082F01AtanDown ^ 2) 4 q11EdgeS002G003082F01AtanP4 q11EdgeS002G003082F01AtanP5 q11EdgeS002G003082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_39984dfc8f8ba16e : q11EdgeS002G003082F01AtanP6 = N3.frac (1458246931623123358157039499421161585967284231828493311887429949020045089481209584256829102875142998780790425496285403921) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS002G003082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082F01AtanP6_exact : (q11EdgeS002G003082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G003082F01AtanP6 := by
  have hBridge1 : q11EdgeS002G003082F01AtanP6 = N3.frac (1458246931623123358157039499421161585967284231828493311887429949020045089481209584256829102875142998780790425496285403921) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_39984dfc8f8ba16e
  have hBridge2 : q11EdgeS002G003082F01AtanP5 = N3.frac (13693860290570653278823585199784596158256794283539455386417418193409744258019941431297197416744360601) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_08f4d625c400ead0
  have hBridge3 : q11EdgeS002G003082F01AtanDown = N3.frac (10319355861) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10319355861 : Int) * (10319355861 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (106489105385955051321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G003082F01AtanDown * q11EdgeS002G003082F01AtanDown) = N3.frac (106489105385955051321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082F01AtanDown ^ 2) = (q11EdgeS002G003082F01AtanDown * q11EdgeS002G003082F01AtanDown) := pow_two q11EdgeS002G003082F01AtanDown
  have hBridge10 : (q11EdgeS002G003082F01AtanDown ^ 2) = N3.frac (106489105385955051321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13693860290570653278823585199784596158256794283539455386417418193409744258019941431297197416744360601 : Int) * (106489105385955051321 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (1458246931623123358157039499421161585967284231828493311887429949020045089481209584256829102875142998780790425496285403921 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G003082F01AtanP5 * (q11EdgeS002G003082F01AtanDown ^ 2)) = N3.frac (1458246931623123358157039499421161585967284231828493311887429949020045089481209584256829102875142998780790425496285403921) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1458246931623123358157039499421161585967284231828493311887429949020045089481209584256829102875142998780790425496285403921 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (1458246931623123358157039499421161585967284231828493311887429949020045089481209584256829102875142998780790425496285403921 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G003082F01AtanP5 * (q11EdgeS002G003082F01AtanDown ^ 2)) = q11EdgeS002G003082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082F01AtanDown ^ 2) 5 q11EdgeS002G003082F01AtanP5 q11EdgeS002G003082F01AtanP6 q11EdgeS002G003082F01AtanP5_exact hBridge19
def q11EdgeS002G003082F01AtanSeries : QI := ⟨((9605739194478362398404908609732621030622816377242896247916402065600975186159538483559576988958531030112292665805351630455356656695621842638842151285851 : Rat) / (5005 * 2 ^ 494)), ((9605739194711183390158367554798745519990864731592462486648017203488970934476216297146199407237462518432889114788858800251158298110779641076831270751141 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS002G003082F01AtanShifted : QI := ⟨((9605739194478362398404908609732621030622816377242896247916402065600975186159538483559576988958531030112292665805351630455356656695621842638842151285851 : Rat) / (5005 * 2 ^ 494)), ((9605739194711183390158367554798745519990864731592462486648017203488970934476216297146199407237462518432889114788858800251158298110779641076831270751141 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS002G003082F01AtanPositive : QI := ⟨((7486370669750747669637152438928349387307285933160848325708460985207442584421525926686983923727608227208237652310402799816847674544834821780879726271943656121189369007 : Rat) / (95462799072265625 * 2 ^ 494)), ((7486370669755188377664675590697639631176303047454865553615357110293708215217805460358169173719287000369551188118548862429271644147676643057138244219986806415361997649 : Rat) / (95462799072265625 * 2 ^ 494))⟩
def q11EdgeS002G003082F01AtanValue : QI := ⟨((842925389047 : Rat) / 549755813888), ((105365673631 : Rat) / 68719476736)⟩
private theorem root158SharedFracBridge_ed3b7c93ceba96ce : q11EdgeS002G003082F01AtanSeries.lo = N3.frac (9605739194478362398404908609732621030622816377242896247916402065600975186159538483559576988958531030112292665805351630455356656695621842638842151285851) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G003082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ea35241d174db3d0 : q11EdgeS002G003082F01AtanSeries.hi = N3.frac (9605739194711183390158367554798745519990864731592462486648017203488970934476216297146199407237462518432889114788858800251158298110779641076831270751141) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G003082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082F01AtanSeries_exact : atser q11EdgeS002G003082F01AtanRatio = q11EdgeS002G003082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G003082F01AtanRatio q11EdgeS002G003082F01AtanDown q11EdgeS002G003082F01AtanUp q11EdgeS002G003082F01AtanH0 q11EdgeS002G003082F01AtanP6 q11EdgeS002G003082F01AtanSeries
    q11EdgeS002G003082F01AtanDown_exact q11EdgeS002G003082F01AtanUp_exact q11EdgeS002G003082F01AtanH0_exact q11EdgeS002G003082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G003082F01AtanDown = N3.frac (10319355861) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G003082F01AtanUp = N3.frac (41277423445) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G003082F01AtanH0 = N3.frac (947665736915572890020681205293840433730213296826878200452470753259483340456000295213580864388233219294294288013614357) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_fbc09b213300cabb
  have hBridge7 : q11EdgeS002G003082F01AtanP6 = N3.frac (1458246931623123358157039499421161585967284231828493311887429949020045089481209584256829102875142998780790425496285403921) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_39984dfc8f8ba16e
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (10319355861 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10319355861 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G003082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (10319355861 : Int) * (947665736915572890020681205293840433730213296826878200452470753259483340456000295213580864388233219294294288013614357 : Int) * (((385 * 2 ^ 418 : Nat) : Int) : Int) = (9779299976508601164807625007061536507012658677390578260172336919579334263166485059029995939722160650959474044872113362701696377 : Int) * 274877906944 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G003082F01AtanDown * q11EdgeS002G003082F01AtanH0) = N3.frac (9779299976508601164807625007061536507012658677390578260172336919579334263166485059029995939722160650959474044872113362701696377) (((385 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (10319355861 : Int) * (1458246931623123358157039499421161585967284231828493311887429949020045089481209584256829102875142998780790425496285403921 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (15048169020630344269123847716760269919579549891972245204824851216646933500622189572670082732029978855681665531557776616680923730981 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G003082F01AtanDown * q11EdgeS002G003082F01AtanP6) = N3.frac (15048169020630344269123847716760269919579549891972245204824851216646933500622189572670082732029978855681665531557776616680923730981) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (15048169020630344269123847716760269919579549891972245204824851216646933500622189572670082732029978855681665531557776616680923730981 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (15048169020630344269123847716760269919579549891972245204824851216646933500622189572670082732029978855681665531557776616680923730981 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G003082F01AtanDown * q11EdgeS002G003082F01AtanP6) / (13 : Rat)) = N3.frac (15048169020630344269123847716760269919579549891972245204824851216646933500622189572670082732029978855681665531557776616680923730981) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((9779299976508601164807625007061536507012658677390578260172336919579334263166485059029995939722160650959474044872113362701696377 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (15048169020630344269123847716760269919579549891972245204824851216646933500622189572670082732029978855681665531557776616680923730981 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (9605739194478362398404908609732621030622816377242896247916402065600975186159538483559576988958531030112292665805351630455356656695621842638842151285851 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G003082F01AtanDown * q11EdgeS002G003082F01AtanH0) - ((q11EdgeS002G003082F01AtanDown * q11EdgeS002G003082F01AtanP6) / (13 : Rat))) = N3.frac (9605739194478362398404908609732621030622816377242896247916402065600975186159538483559576988958531030112292665805351630455356656695621842638842151285851) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((9779299976508601164807625007061536507012658677390578260172336919579334263166485059029995939722160650959474044872113362701696377 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (15048169020630344269123847716760269919579549891972245204824851216646933500622189572670082732029978855681665531557776616680923730981 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (9605739194478362409991998755617986117848179119148304085992655482419603993874673920377715784437617001068256369468435349330239115995109837483153424141221 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G003082F01AtanDown * q11EdgeS002G003082F01AtanH0) + ((q11EdgeS002G003082F01AtanDown * q11EdgeS002G003082F01AtanP6) / (13 : Rat))) = N3.frac (9605739194478362409991998755617986117848179119148304085992655482419603993874673920377715784437617001068256369468435349330239115995109837483153424141221) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((41277423445 : Int) * 274877906944 - (10319355861 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS002G003082F01AtanUp - q11EdgeS002G003082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((9605739194478362409991998755617986117848179119148304085992655482419603993874673920377715784437617001068256369468435349330239115995109837483153424141221 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 494 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (9605739194711183390158367554798745519990864731592462486648017203488970934476216297146199407237462518432889114788858800251158298110779641076831270751141 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G003082F01AtanDown * q11EdgeS002G003082F01AtanH0) + ((q11EdgeS002G003082F01AtanDown * q11EdgeS002G003082F01AtanP6) / (13 : Rat))) + (q11EdgeS002G003082F01AtanUp - q11EdgeS002G003082F01AtanDown)) = N3.frac (9605739194711183390158367554798745519990864731592462486648017203488970934476216297146199407237462518432889114788858800251158298110779641076831270751141) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G003082F01AtanSeries.lo = N3.frac (9605739194478362398404908609732621030622816377242896247916402065600975186159538483559576988958531030112292665805351630455356656695621842638842151285851) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ed3b7c93ceba96ce
  have hBridge52 : q11EdgeS002G003082F01AtanSeries.hi = N3.frac (9605739194711183390158367554798745519990864731592462486648017203488970934476216297146199407237462518432889114788858800251158298110779641076831270751141) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ea35241d174db3d0
  have hInt53 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (9605739194478362398404908609732621030622816377242896247916402065600975186159538483559576988958531030112292665805351630455356656695621842638842151285851 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (9605739194478362398404908609732621030622816377242896247916402065600975186159538483559576988958531030112292665805351630455356656695621842638842151285851 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G003082F01AtanDown * q11EdgeS002G003082F01AtanH0) - ((q11EdgeS002G003082F01AtanDown * q11EdgeS002G003082F01AtanP6) / (13 : Rat))) = q11EdgeS002G003082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (9605739194711183390158367554798745519990864731592462486648017203488970934476216297146199407237462518432889114788858800251158298110779641076831270751141 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (9605739194711183390158367554798745519990864731592462486648017203488970934476216297146199407237462518432889114788858800251158298110779641076831270751141 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G003082F01AtanDown * q11EdgeS002G003082F01AtanH0) + ((q11EdgeS002G003082F01AtanDown * q11EdgeS002G003082F01AtanP6) / (13 : Rat))) + (q11EdgeS002G003082F01AtanUp - q11EdgeS002G003082F01AtanDown)) = q11EdgeS002G003082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_6a48c77e4a3c0078 : q11EdgeS002G003082F01AtanShifted.lo = N3.frac (9605739194478362398404908609732621030622816377242896247916402065600975186159538483559576988958531030112292665805351630455356656695621842638842151285851) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G003082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f33833ec24caf5b3 : q11EdgeS002G003082F01AtanShifted.hi = N3.frac (9605739194711183390158367554798745519990864731592462486648017203488970934476216297146199407237462518432889114788858800251158298110779641076831270751141) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G003082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082F01AtanShifted_exact : atanS q11EdgeS002G003082F01AtanReduced = q11EdgeS002G003082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G003082F01AtanReduced q11EdgeS002G003082F01AtanRatio q11EdgeS002G003082F01AtanIndex q11EdgeS002G003082F01AtanSeries q11EdgeS002G003082F01AtanShifted
    q11EdgeS002G003082F01AtanIndex_exact q11EdgeS002G003082F01AtanRatio_exact q11EdgeS002G003082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G003082F01AtanSeries.lo = N3.frac (9605739194478362398404908609732621030622816377242896247916402065600975186159538483559576988958531030112292665805351630455356656695621842638842151285851) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ed3b7c93ceba96ce
  have hBridge5 : q11EdgeS002G003082F01AtanSeries.hi = N3.frac (9605739194711183390158367554798745519990864731592462486648017203488970934476216297146199407237462518432889114788858800251158298110779641076831270751141) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ea35241d174db3d0
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (9605739194478362398404908609732621030622816377242896247916402065600975186159538483559576988958531030112292665805351630455356656695621842638842151285851 : Int) * 1) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (9605739194478362398404908609732621030622816377242896247916402065600975186159538483559576988958531030112292665805351630455356656695621842638842151285851 : Int) * 1 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G003082F01AtanSeries.lo) = N3.frac (9605739194478362398404908609732621030622816377242896247916402065600975186159538483559576988958531030112292665805351630455356656695621842638842151285851) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (9605739194711183390158367554798745519990864731592462486648017203488970934476216297146199407237462518432889114788858800251158298110779641076831270751141 : Int) * 1) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (9605739194711183390158367554798745519990864731592462486648017203488970934476216297146199407237462518432889114788858800251158298110779641076831270751141 : Int) * 1 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G003082F01AtanSeries.hi) = N3.frac (9605739194711183390158367554798745519990864731592462486648017203488970934476216297146199407237462518432889114788858800251158298110779641076831270751141) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G003082F01AtanShifted.lo = N3.frac (9605739194478362398404908609732621030622816377242896247916402065600975186159538483559576988958531030112292665805351630455356656695621842638842151285851) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6a48c77e4a3c0078
  have hBridge17 : q11EdgeS002G003082F01AtanShifted.hi = N3.frac (9605739194711183390158367554798745519990864731592462486648017203488970934476216297146199407237462518432889114788858800251158298110779641076831270751141) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f33833ec24caf5b3
  have hInt18 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (9605739194478362398404908609732621030622816377242896247916402065600975186159538483559576988958531030112292665805351630455356656695621842638842151285851 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (9605739194478362398404908609732621030622816377242896247916402065600975186159538483559576988958531030112292665805351630455356656695621842638842151285851 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G003082F01AtanSeries.lo) = q11EdgeS002G003082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (9605739194711183390158367554798745519990864731592462486648017203488970934476216297146199407237462518432889114788858800251158298110779641076831270751141 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (9605739194711183390158367554798745519990864731592462486648017203488970934476216297146199407237462518432889114788858800251158298110779641076831270751141 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G003082F01AtanSeries.hi) = q11EdgeS002G003082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G003082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_0816f72012fcba3f : q11EdgeS002G003082F01AtanPositive.lo = N3.frac (7486370669750747669637152438928349387307285933160848325708460985207442584421525926686983923727608227208237652310402799816847674544834821780879726271943656121189369007) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G003082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_34412e0d4bafbc0c : q11EdgeS002G003082F01AtanPositive.hi = N3.frac (7486370669755188377664675590697639631176303047454865553615357110293708215217805460358169173719287000369551188118548862429271644147676643057138244219986806415361997649) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G003082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082F01AtanPositive_exact : atanP q11EdgeS002G003082F01AtanMagnitude = q11EdgeS002G003082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G003082F01AtanMagnitude q11EdgeS002G003082F01AtanReduced q11EdgeS002G003082F01AtanShifted q11EdgeS002G003082F01AtanPositive
    q11EdgeS002G003082F01AtanReduced_exact q11EdgeS002G003082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G003082F01AtanMagnitude = N3.frac (4889939383760013835349) (183576138225000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (183576138225000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 183576138224999999999 rfl
  have hInt7 : (1 : Int) * 183576138225000000000 < (4889939383760013835349 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4706363245535013835348 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G003082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G003082F01AtanShifted.lo = N3.frac (9605739194478362398404908609732621030622816377242896247916402065600975186159538483559576988958531030112292665805351630455356656695621842638842151285851) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6a48c77e4a3c0078
  have hBridge24 : q11EdgeS002G003082F01AtanShifted.hi = N3.frac (9605739194711183390158367554798745519990864731592462486648017203488970934476216297146199407237462518432889114788858800251158298110779641076831270751141) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f33833ec24caf5b3
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) - (9605739194711183390158367554798745519990864731592462486648017203488970934476216297146199407237462518432889114788858800251158298110779641076831270751141 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7486370669750747669637152438928349387307285933160848325708460985207442584421525926686983923727608227208237652310402799816847674544834821780879726271943656121189369007 : Int) * 100000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G003082F01AtanShifted.hi) = N3.frac (7486370669750747669637152438928349387307285933160848325708460985207442584421525926686983923727608227208237652310402799816847674544834821780879726271943656121189369007) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) - (9605739194478362398404908609732621030622816377242896247916402065600975186159538483559576988958531030112292665805351630455356656695621842638842151285851 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7486370669755188377664675590697639631176303047454865553615357110293708215217805460358169173719287000369551188118548862429271644147676643057138244219986806415361997649 : Int) * 200000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G003082F01AtanShifted.lo) = N3.frac (7486370669755188377664675590697639631176303047454865553615357110293708215217805460358169173719287000369551188118548862429271644147676643057138244219986806415361997649) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G003082F01AtanPositive.lo = N3.frac (7486370669750747669637152438928349387307285933160848325708460985207442584421525926686983923727608227208237652310402799816847674544834821780879726271943656121189369007) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0816f72012fcba3f
  have hBridge46 : q11EdgeS002G003082F01AtanPositive.hi = N3.frac (7486370669755188377664675590697639631176303047454865553615357110293708215217805460358169173719287000369551188118548862429271644147676643057138244219986806415361997649) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_34412e0d4bafbc0c
  have hInt47 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (7486370669750747669637152438928349387307285933160848325708460985207442584421525926686983923727608227208237652310402799816847674544834821780879726271943656121189369007 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7486370669750747669637152438928349387307285933160848325708460985207442584421525926686983923727608227208237652310402799816847674544834821780879726271943656121189369007 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G003082F01AtanShifted.hi) = q11EdgeS002G003082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (7486370669755188377664675590697639631176303047454865553615357110293708215217805460358169173719287000369551188118548862429271644147676643057138244219986806415361997649 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7486370669755188377664675590697639631176303047454865553615357110293708215217805460358169173719287000369551188118548862429271644147676643057138244219986806415361997649 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G003082F01AtanShifted.lo) = q11EdgeS002G003082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G003082F01AtanValue_exact : atanI q11EdgeS002G003082F01AtanArgument = q11EdgeS002G003082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G003082F01AtanArgument q11EdgeS002G003082F01AtanMagnitude q11EdgeS002G003082F01AtanPositive q11EdgeS002G003082F01AtanValue
    q11EdgeS002G003082F01AtanMagnitude_exact q11EdgeS002G003082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G003082F01AtanArgument = N3.frac (4889939383760013835349) (183576138225000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (183576138225000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 183576138224999999999 rfl
  have hInt7 : (0 : Int) * 183576138225000000000 ≤ (4889939383760013835349 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4889939383760013835349 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G003082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G003082F01AtanPositive.lo = N3.frac (7486370669750747669637152438928349387307285933160848325708460985207442584421525926686983923727608227208237652310402799816847674544834821780879726271943656121189369007) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0816f72012fcba3f
  have hBridge10 : q11EdgeS002G003082F01AtanPositive.hi = N3.frac (7486370669755188377664675590697639631176303047454865553615357110293708215217805460358169173719287000369551188118548862429271644147676643057138244219986806415361997649) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_34412e0d4bafbc0c
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1685850778094 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) ≤ (7486370669750747669637152438928349387307285933160848325708460985207442584421525926686983923727608227208237652310402799816847674544834821780879726271943656121189369007 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3091574343329014014989645800073883553372888389931682813883857836852090481587854364711042839594415231712305446031528784964475214760507210182155211565709442032894738432 rfl
  have hInt13 : (7486370669750747669637152438928349387307285933160848325708460985207442584421525926686983923727608227208237652310402799816847674544834821780879726271943656121189369007 : Int) * 1099511627776 < ((1685850778094 : Int)+1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1791035498649592584405633617149490621712028392580248626756792345311967503659935300508373424728327679429861363425546261157936384700379623554714266834290557967105261567 rfl
  have hBridge14 : (rdn q11EdgeS002G003082F01AtanPositive.lo) = N3.frac (1685850778094) 1099511627776 := root129_rdn_cert (1685850778094 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1685850778096 : Int)-1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) < (7486370669755188377664675590697639631176303047454865553615357110293708215217805460358169173719287000369551188118548862429271644147676643057138244219986806415361997649 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3091574613170338226972576827469520848905090921518283242590039792628777607859160065083844908774179507286879580325947557902218762207093228483521306998469607343075098623 rfl
  have hInt17 : (7486370669755188377664675590697639631176303047454865553615357110293708215217805460358169173719287000369551188118548862429271644147676643057138244219986806415361997649 : Int) * 1099511627776 ≤ (1685850778096 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1791035228808268372422702589753853326179825860993648198050610389535280377388629600135571355548563403855287229131127488220192837253793605253348171401530392656924901376 rfl
  have hBridge18 : (rup q11EdgeS002G003082F01AtanPositive.hi) = N3.frac (1685850778096) 1099511627776 := root129_rup_cert (1685850778096 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G003082F01AtanValue.lo = N3.frac (842925389047) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G003082F01AtanValue.hi = N3.frac (105365673631) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1685850778094 : Int) * 549755813888 = (842925389047 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G003082F01AtanPositive.lo) = q11EdgeS002G003082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1685850778096 : Int) * 68719476736 = (105365673631 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G003082F01AtanPositive.hi) = q11EdgeS002G003082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G003082F01 : EV := ⟨⟨((895699536805 : Rat) / 549755813888), ((1791399073615 : Rat) / 1099511627776)⟩, ⟨((2992070522295 : Rat) / 2199023255552), ((2992070522297 : Rat) / 2199023255552)⟩, ⟨((842925389047 : Rat) / 549755813888), ((105365673631 : Rat) / 68719476736)⟩⟩
theorem q11EdgeS002G003082F01AtU_exact : edge q11EdgeS002G003082F01U q11EdgeS002G003082Y = q11EdgeS002G003082F01 := by
  refine q11Edge082_exact q11EdgeS002G003082F01U q11EdgeS002G003082Y q11EdgeS002G003082F01LogArgument q11EdgeS002G003082F01AtanArgument q11EdgeS002G003082F01LogValue q11EdgeS002G003082F01AtanValue q11EdgeS002G003082F01
    q11EdgeS002G003082F01LogArgument_exact q11EdgeS002G003082F01AtanArgument_exact q11EdgeS002G003082F01LogValue_exact q11EdgeS002G003082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G003082F01U = N3.frac (4889939383760013835349) (1255141045903107005000) := rfl
  have hBridge5 : q11EdgeS002G003082Y = N3.frac (36715227645000000) (251028209180621401) := rfl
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
  have hInt17 : 0 < (1255141045903107005000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1255141045903107004999 rfl
  have hInt18 : (0 : Int) * 1255141045903107005000 ≤ (4889939383760013835349 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4889939383760013835349 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G003082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (251028209180621401 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 251028209180621400 rfl
  have hInt22 : (0 : Int) * 251028209180621401 ≤ (36715227645000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36715227645000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G003082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G003082F01LogValue.lo = N3.frac (2992070522295) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G003082F01LogValue.hi = N3.frac (2992070522297) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2992070522295 : Int) * (2199023255552 : Int) = (2992070522295 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082F01LogValue.lo) = N3.frac (2992070522295) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2992070522297 : Int) * (2199023255552 : Int) = (2992070522297 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082F01LogValue.hi) = N3.frac (2992070522297) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G003082F01AtanValue.lo = N3.frac (842925389047) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G003082F01AtanValue.hi = N3.frac (105365673631) (68719476736) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2992070522295 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (793047266743 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082F01LogValue.lo) - (1 : Rat)) = N3.frac (793047266743) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1255141045903107005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2760084348938792638086916341760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4889939383760013835349 : Int) * (793047266743 : Int) * (2760084348938792638086916341760000 : Int) = (3877953062829828734379388885498307 : Int) * 1255141045903107005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G003082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082F01LogValue.lo) - (1 : Rat))) = N3.frac (3877953062829828734379388885498307) (2760084348938792638086916341760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (251028209180621401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2156315897608431748505403392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (36715227645000000 : Int) * (842925389047 : Int) * (2156315897608431748505403392 : Int) = (483565586665793665692421875 : Int) * 251028209180621401 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G003082Y * q11EdgeS002G003082F01AtanValue.lo) = N3.frac (483565586665793665692421875) (2156315897608431748505403392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2760084348938792638086916341760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2156315897608431748505403392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2760084348938792638086916341760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((3877953062829828734379388885498307 : Int) * 2156315897608431748505403392 + (483565586665793665692421875 : Int) * 2760084348938792638086916341760000) * (2760084348938792638086916341760000 : Int) = (4496917013762044626465688885498307 : Int) * 2760084348938792638086916341760000 * 2156315897608431748505403392 := rfl
  have hBridge57 : ((q11EdgeS002G003082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G003082Y * q11EdgeS002G003082F01AtanValue.lo)) = N3.frac (4496917013762044626465688885498307) (2760084348938792638086916341760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2992070522297 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (793047266745 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082F01LogValue.hi) - (1 : Rat)) = N3.frac (793047266745) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1255141045903107005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (552016869787758527617383268352000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (4889939383760013835349 : Int) * (793047266745 : Int) * (552016869787758527617383268352000 : Int) = (775590612567921722629381782633801 : Int) * 1255141045903107005000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G003082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082F01LogValue.hi) - (1 : Rat))) = N3.frac (775590612567921722629381782633801) (552016869787758527617383268352000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (251028209180621401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (269539487201053968563175424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (36715227645000000 : Int) * (105365673631 : Int) * (269539487201053968563175424 : Int) = (60445698333295917640546875 : Int) * 251028209180621401 * 68719476736 := rfl
  have hBridge72 : (q11EdgeS002G003082Y * q11EdgeS002G003082F01AtanValue.hi) = N3.frac (60445698333295917640546875) (269539487201053968563175424) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (552016869787758527617383268352000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (269539487201053968563175424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (552016869787758527617383268352000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((775590612567921722629381782633801 : Int) * 269539487201053968563175424 + (60445698333295917640546875 : Int) * 552016869787758527617383268352000) * (552016869787758527617383268352000 : Int) = (899383402754511761957221782633801 : Int) * 552016869787758527617383268352000 * 269539487201053968563175424 := rfl
  have hBridge77 : ((q11EdgeS002G003082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G003082Y * q11EdgeS002G003082F01AtanValue.hi)) = N3.frac (899383402754511761957221782633801) (552016869787758527617383268352000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2760084348938792638086916341760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1791399073610 : Int) * 2760084348938792638086916341760000 ≤ (4496917013762044626465688885498307 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 681562310453539017000653508575232 rfl
  have hInt80 : (4496917013762044626465688885498307 : Int) * 1099511627776 < ((1791399073610 : Int)+1) * 2760084348938792638086916341760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2078522038485253621086262833184767 rfl
  have hBridge81 : (rdn ((q11EdgeS002G003082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G003082Y * q11EdgeS002G003082F01AtanValue.lo))) = N3.frac (1791399073610) 1099511627776 := root129_rdn_cert (1791399073610 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (552016869787758527617383268352000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1791399073615 : Int)-1) * 552016869787758527617383268352000 < (899383402754511761957221782633801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 240338346413732333778621563928575 rfl
  have hInt84 : (899383402754511761957221782633801 : Int) * 1099511627776 ≤ (1791399073615 : Int) * 552016869787758527617383268352000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 311678523374026193838761704423424 rfl
  have hBridge85 : (rup ((q11EdgeS002G003082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G003082Y * q11EdgeS002G003082F01AtanValue.hi))) = N3.frac (1791399073615) 1099511627776 := root129_rup_cert (1791399073615 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G003082F01.g.lo = N3.frac (895699536805) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1791399073610 : Int) * 549755813888 = (895699536805 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G003082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G003082Y * q11EdgeS002G003082F01AtanValue.lo))) = q11EdgeS002G003082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G003082F01.g.hi = N3.frac (1791399073615) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1791399073615 : Int) * 1099511627776 = (1791399073615 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G003082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G003082Y * q11EdgeS002G003082F01AtanValue.hi))) = q11EdgeS002G003082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G003082F01.l.lo = N3.frac (2992070522295) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2992070522295 : Int) * 2199023255552 = (2992070522295 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082F01LogValue.lo) = q11EdgeS002G003082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G003082F01.l.hi = N3.frac (2992070522297) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2992070522297 : Int) * 2199023255552 = (2992070522297 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082F01LogValue.hi) = q11EdgeS002G003082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G003082F01.a.lo = N3.frac (842925389047) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (842925389047 : Int) * 549755813888 = (842925389047 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G003082F01AtanValue.lo = q11EdgeS002G003082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G003082F01.a.hi = N3.frac (105365673631) (68719476736) := rfl
  have hInt112 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (105365673631 : Int) * 68719476736 = (105365673631 : Int) * 68719476736 := rfl
  have hBridge115 : q11EdgeS002G003082F01AtanValue.hi = q11EdgeS002G003082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G003082F01_exact : edge (q11EdgeS002G003082X + frequencyEdge 1) q11EdgeS002G003082Y = q11EdgeS002G003082F01 := by
  rw [q11EdgeS002G003082F01U_exact]
  exact q11EdgeS002G003082F01AtU_exact

end Li2Lean.P0.Q11Data
end
