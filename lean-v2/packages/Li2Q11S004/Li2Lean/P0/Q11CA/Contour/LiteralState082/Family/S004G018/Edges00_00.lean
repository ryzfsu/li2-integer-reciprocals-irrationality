/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G018.Coordinates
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
def q11EdgeS004G018082P00U : Rat := ((2625074929536930704679 : Rat) / 1425974688813266605000)
def q11EdgeS004G018082P00LogArgument : Rat := ((8044554467690385958315211367209087512493041 : Rat) / 2033403813136092531312791050808226025000000)
def q11EdgeS004G018082P00AtanArgument : Rat := ((2625074929536930704679 : Rat) / 1074027970775000000000)
theorem q11EdgeS004G018082P00U_exact : q11EdgeS004G018082X - pinnedEdge 0 = q11EdgeS004G018082P00U := by
  have hBridge1 : q11EdgeS004G018082X = N3.frac (2981568601740247355929) (1425974688813266605000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1425974688813266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1425974688813266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((2981568601740247355929 : Int) * 32 - (8 : Int) * 1425974688813266605000) * (1425974688813266605000 : Int) = (2625074929536930704679 : Int) * 1425974688813266605000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G018082X - pinnedEdge 0) = N3.frac (2625074929536930704679) (1425974688813266605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G018082P00U = N3.frac (2625074929536930704679) (1425974688813266605000) := rfl
  have hInt9 : (1425974688813266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1425974688813266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2625074929536930704679 : Int) * 1425974688813266605000 = (2625074929536930704679 : Int) * 1425974688813266605000 := rfl
  have hBridge12 : (q11EdgeS004G018082X - pinnedEdge 0) = q11EdgeS004G018082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G018082P00LogArgument_exact : q11EdgeS004G018082P00U ^ 2 + q11EdgeS004G018082Y ^ 2 = q11EdgeS004G018082P00LogArgument := by
  have hBridge1 : q11EdgeS004G018082P00U = N3.frac (2625074929536930704679) (1425974688813266605000) := rfl
  have hInt2 : (1425974688813266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1425974688813266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2033403813136092531312791050808226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2625074929536930704679 : Int) * (2625074929536930704679 : Int) * (2033403813136092531312791050808226025000000 : Int) = (6891018385683321704214586367209087512493041 : Int) * 1425974688813266605000 * 1425974688813266605000 := rfl
  have hBridge6 : (q11EdgeS004G018082P00U * q11EdgeS004G018082P00U) = N3.frac (6891018385683321704214586367209087512493041) (2033403813136092531312791050808226025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P00U ^ 2) = (q11EdgeS004G018082P00U * q11EdgeS004G018082P00U) := pow_two q11EdgeS004G018082P00U
  have hBridge8 : (q11EdgeS004G018082P00U ^ 2) = N3.frac (6891018385683321704214586367209087512493041) (2033403813136092531312791050808226025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082Y = N3.frac (214805594155000000) (285194937762653321) := rfl
  have hInt10 : (285194937762653321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (285194937762653321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (81336152525443701252511642032329041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (214805594155000000 : Int) * (214805594155000000 : Int) * (81336152525443701252511642032329041 : Int) = (46141443280282570164025000000000000 : Int) * 285194937762653321 * 285194937762653321 := rfl
  have hBridge14 : (q11EdgeS004G018082Y * q11EdgeS004G018082Y) = N3.frac (46141443280282570164025000000000000) (81336152525443701252511642032329041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G018082Y ^ 2) = (q11EdgeS004G018082Y * q11EdgeS004G018082Y) := pow_two q11EdgeS004G018082Y
  have hBridge16 : (q11EdgeS004G018082Y ^ 2) = N3.frac (46141443280282570164025000000000000) (81336152525443701252511642032329041) := hBridge15.trans hBridge14
  have hInt17 : (2033403813136092531312791050808226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (81336152525443701252511642032329041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2033403813136092531312791050808226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((6891018385683321704214586367209087512493041 : Int) * 81336152525443701252511642032329041 + (46141443280282570164025000000000000 : Int) * 2033403813136092531312791050808226025000000) * (2033403813136092531312791050808226025000000 : Int) = (8044554467690385958315211367209087512493041 : Int) * 2033403813136092531312791050808226025000000 * 81336152525443701252511642032329041 := rfl
  have hBridge21 : ((q11EdgeS004G018082P00U ^ 2) + (q11EdgeS004G018082Y ^ 2)) = N3.frac (8044554467690385958315211367209087512493041) (2033403813136092531312791050808226025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G018082P00LogArgument = N3.frac (8044554467690385958315211367209087512493041) (2033403813136092531312791050808226025000000) := rfl
  have hInt23 : (2033403813136092531312791050808226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2033403813136092531312791050808226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8044554467690385958315211367209087512493041 : Int) * 2033403813136092531312791050808226025000000 = (8044554467690385958315211367209087512493041 : Int) * 2033403813136092531312791050808226025000000 := rfl
  have hBridge26 : ((q11EdgeS004G018082P00U ^ 2) + (q11EdgeS004G018082Y ^ 2)) = q11EdgeS004G018082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G018082P00AtanArgument_exact : q11EdgeS004G018082P00U / q11EdgeS004G018082Y = q11EdgeS004G018082P00AtanArgument := by
  have hBridge1 : q11EdgeS004G018082P00U = N3.frac (2625074929536930704679) (1425974688813266605000) := rfl
  have hBridge2 : q11EdgeS004G018082Y = N3.frac (214805594155000000) (285194937762653321) := rfl
  have hInt3 : (1425974688813266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (285194937762653321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1074027970775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (214805594155000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2625074929536930704679 : Int) * 285194937762653321 * (1074027970775000000000 : Int) = (2625074929536930704679 : Int) * 1425974688813266605000 * (214805594155000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G018082P00U / q11EdgeS004G018082Y) = N3.frac (2625074929536930704679) (1074027970775000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G018082P00AtanArgument = N3.frac (2625074929536930704679) (1074027970775000000000) := rfl
  have hInt10 : (1074027970775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1074027970775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2625074929536930704679 : Int) * 1074027970775000000000 = (2625074929536930704679 : Int) * 1074027970775000000000 := rfl
  have hBridge13 : (q11EdgeS004G018082P00U / q11EdgeS004G018082Y) = q11EdgeS004G018082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G018082P00LogK : Int := 2
def q11EdgeS004G018082P00LogDown : Rat := ((271868071665 : Rat) / 274877906944)
def q11EdgeS004G018082P00LogUp : Rat := ((1087472286661 : Rat) / 1099511627776)
def q11EdgeS004G018082P00LogY : Rat := ((-3009835279 : Rat) / 546745978609)
theorem q11EdgeS004G018082P00LogK_exact : logRed q11EdgeS004G018082P00LogArgument = q11EdgeS004G018082P00LogK := by
  have hBridge1 : q11EdgeS004G018082P00LogArgument = N3.frac (8044554467690385958315211367209087512493041) (2033403813136092531312791050808226025000000) := rfl
  have hInt2 : (2033403813136092531312791050808226025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-956557601139706571950700999865311171355439 : Int) * 8044554467690385958315211367209087512493041 + (3784334264615940848143030235786993125378721 : Int) * 2033403813136092531312791050808226025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G018082P00LogArgument.num = (8044554467690385958315211367209087512493041 : Int) ∧ q11EdgeS004G018082P00LogArgument.den = (2033403813136092531312791050808226025000000 : Nat) := N3.canonical hInt2 (-956557601139706571950700999865311171355439) (3784334264615940848143030235786993125378721) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 8044554467690385958315211367209087512493041 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (8044554467690385958315211367209087512493041 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 8044554467690385958315211367209087512493041 = 142 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 2033403813136092531312791050808226025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (2033403813136092531312791050808226025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 2033403813136092531312791050808226025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (2033403813136092531312791050808226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8133615252544370125251164203232904100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8044554467690385958315211367209087512493041 : Int) * 1 * (8133615252544370125251164203232904100000000 : Int) = (8044554467690385958315211367209087512493041 : Int) * 2033403813136092531312791050808226025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G018082P00LogArgument / pow2z (2 : Int)) = N3.frac (8044554467690385958315211367209087512493041) (8133615252544370125251164203232904100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (8133615252544370125251164203232904100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8133615252544370125251164203232904099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (8044554467690385958315211367209087512493041 : Int) * 3 ≤ (4 : Int) * 8133615252544370125251164203232904100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8400797607106322626059022711304353862520877 rfl
  have hBridge42 : (q11EdgeS004G018082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (8133615252544370125251164203232904100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8133615252544370125251164203232904099999999 rfl
  have hInt45 : (2 : Int) * 8133615252544370125251164203232904100000000 ≤ (8044554467690385958315211367209087512493041 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7866432897982417624443305695161454337479123 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G018082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (142 : Int) - 140 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G018082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G018082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 8044554467690385958315211367209087512493041 : Int) - (Nat.log2 2033403813136092531312791050808226025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G018082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G018082P00LogDown_exact : rdn (q11EdgeS004G018082P00LogArgument / pow2z q11EdgeS004G018082P00LogK) = q11EdgeS004G018082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G018082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G018082P00LogK]
  have hBridge8 : pow2z q11EdgeS004G018082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082P00LogArgument = N3.frac (8044554467690385958315211367209087512493041) (2033403813136092531312791050808226025000000) := rfl
  have hInt10 : (2033403813136092531312791050808226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8133615252544370125251164203232904100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8044554467690385958315211367209087512493041 : Int) * 1 * (8133615252544370125251164203232904100000000 : Int) = (8044554467690385958315211367209087512493041 : Int) * 2033403813136092531312791050808226025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G018082P00LogArgument / pow2z q11EdgeS004G018082P00LogK) = N3.frac (8044554467690385958315211367209087512493041) (8133615252544370125251164203232904100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (8133615252544370125251164203232904100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1087472286660 : Int) * 8133615252544370125251164203232904100000000 ≤ (8044554467690385958315211367209087512493041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5869900996577589944739094821368939782306816 rfl
  have hInt18 : (8044554467690385958315211367209087512493041 : Int) * 1099511627776 < ((1087472286660 : Int)+1) * 8133615252544370125251164203232904100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2263714255966780180512069381863964317693183 rfl
  have hBridge19 : (rdn (q11EdgeS004G018082P00LogArgument / pow2z q11EdgeS004G018082P00LogK)) = N3.frac (1087472286660) 1099511627776 := root129_rdn_cert (1087472286660 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G018082P00LogDown = N3.frac (271868071665) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1087472286660 : Int) * 274877906944 = (271868071665 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G018082P00LogArgument / pow2z q11EdgeS004G018082P00LogK)) = q11EdgeS004G018082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G018082P00LogUp_exact : rup (q11EdgeS004G018082P00LogArgument / pow2z q11EdgeS004G018082P00LogK) = q11EdgeS004G018082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G018082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G018082P00LogK]
  have hBridge8 : pow2z q11EdgeS004G018082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082P00LogArgument = N3.frac (8044554467690385958315211367209087512493041) (2033403813136092531312791050808226025000000) := rfl
  have hInt10 : (2033403813136092531312791050808226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8133615252544370125251164203232904100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8044554467690385958315211367209087512493041 : Int) * 1 * (8133615252544370125251164203232904100000000 : Int) = (8044554467690385958315211367209087512493041 : Int) * 2033403813136092531312791050808226025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G018082P00LogArgument / pow2z q11EdgeS004G018082P00LogK) = N3.frac (8044554467690385958315211367209087512493041) (8133615252544370125251164203232904100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (8133615252544370125251164203232904100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1087472286661 : Int)-1) * 8133615252544370125251164203232904100000000 < (8044554467690385958315211367209087512493041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5869900996577589944739094821368939782306815 rfl
  have hInt18 : (8044554467690385958315211367209087512493041 : Int) * 1099511627776 ≤ (1087472286661 : Int) * 8133615252544370125251164203232904100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2263714255966780180512069381863964317693184 rfl
  have hBridge19 : (rup (q11EdgeS004G018082P00LogArgument / pow2z q11EdgeS004G018082P00LogK)) = N3.frac (1087472286661) 1099511627776 := root129_rup_cert (1087472286661 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G018082P00LogUp = N3.frac (1087472286661) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1087472286661 : Int) * 1099511627776 = (1087472286661 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G018082P00LogArgument / pow2z q11EdgeS004G018082P00LogK)) = q11EdgeS004G018082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G018082P00LogY_exact : logCoordinate q11EdgeS004G018082P00LogDown = q11EdgeS004G018082P00LogY := by
  have hBridge1 : q11EdgeS004G018082P00LogDown = N3.frac (271868071665) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((271868071665 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-3009835279 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS004G018082P00LogDown - (1 : Rat)) = N3.frac (-3009835279) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((271868071665 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (546745978609 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS004G018082P00LogDown + (1 : Rat)) = N3.frac (546745978609) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (546745978609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (546745978609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-3009835279 : Int) * 274877906944 * (546745978609 : Int) = (-3009835279 : Int) * 274877906944 * (546745978609 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G018082P00LogDown - (1 : Rat)) / (q11EdgeS004G018082P00LogDown + (1 : Rat))) = N3.frac (-3009835279) (546745978609) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G018082P00LogDown = ((q11EdgeS004G018082P00LogDown - (1 : Rat)) / (q11EdgeS004G018082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G018082P00LogDown = N3.frac (-3009835279) (546745978609) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G018082P00LogY = N3.frac (-3009835279) (546745978609) := rfl
  have hInt23 : (546745978609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (546745978609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-3009835279 : Int) * 546745978609 = (-3009835279 : Int) * 546745978609 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G018082P00LogDown = q11EdgeS004G018082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G018082P00LogH0 : Rat := ((751918751026483421004536278099124027793227949429486845593660586218022853828453815693329567064047106009423263349741733188 : Rat) / 751911155332979493568751664869206889690619334950908531882132750366219472507302865481712386656952271554387426132816596315)
def q11EdgeS004G018082P00LogH1 : Rat := ((838459279094049925453554059594090818611019781561707221121893629470614172090713695494550290809353 : Rat) / 2515332100011313752752380412971746434113381642732444952629725912299458352234196541588597822685115)
def q11EdgeS004G018082P00LogH2 : Rat := ((1682920245666090711052148387755639293634555609847186740901639877855684128 : Rat) / 8414419081926636247821071289428658615452186097770557266699749002152549915)
def q11EdgeS004G018082P00LogH3 : Rat := ((804257530166358367081236849851781171604582181869 : Rat) / 5629670013432630429869284783832242258474264342143)
def q11EdgeS004G018082P00LogH4 : Rat := ((298938577122900396217660 : Rat) / 2690380486126017770173929)
def q11EdgeS004G018082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G018082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G018082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G018082P00LogP1 : Rat := ((9059108406713007841 : Rat) / 298931165125113085574881)
def q11EdgeS004G018082P00LogP2 : Rat := ((82067445124578291488402403073327481281 : Rat) / 89359841483057625870941028314797496166258164161)
def q11EdgeS004G018082P00LogP3 : Rat := ((743457882045525649492366004841795694018039740200133724321 : Rat) / 26712441529925829358162131077551297191911701897684308783173806356039841)
def q11EdgeS004G018082P00LogP4 : Rat := ((6735065549275669185356615414345622702907472020443986674532755997015405400961 : Rat) / 7985181269877186516674223533243639473375814738833158579776907658093518578521258862186024833921)
def q11EdgeS004G018082P00LogP5 : Rat := ((61013688937206376474621810807488952788863413291814564583476350775150540016555352226844941935201 : Rat) / 2387019540739617439900798936092720284732124872860027085340103969416569753991437668195912338593499274775833098834338401)
def q11EdgeS004G018082P00LogP6 : Rat := ((552729622375618729898610195018668108577087855397067884166487903675390410120164733509690068292018540690594026911041 : Rat) / 713554532489706183033332210622680485060995075214358450008111141663923479546280864260414390611177854836526438415545539237846853974060379305281)
theorem q11EdgeS004G018082P00LogH6_exact : hsum (q11EdgeS004G018082P00LogY ^ 2) 6 0 = q11EdgeS004G018082P00LogH6 := by
  have hBridge1 : q11EdgeS004G018082P00LogY = N3.frac (-3009835279) (546745978609) := rfl
  have hInt2 : (546745978609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (546745978609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (298931165125113085574881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3009835279 : Int) * (-3009835279 : Int) * (298931165125113085574881 : Int) = (9059108406713007841 : Int) * 546745978609 * 546745978609 := rfl
  have hBridge6 : (q11EdgeS004G018082P00LogY * q11EdgeS004G018082P00LogY) = N3.frac (9059108406713007841) (298931165125113085574881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P00LogY ^ 2) = (q11EdgeS004G018082P00LogY * q11EdgeS004G018082P00LogY) := pow_two q11EdgeS004G018082P00LogY
  have hBridge8 : (q11EdgeS004G018082P00LogY ^ 2) = N3.frac (9059108406713007841) (298931165125113085574881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G018082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G018082P00LogH5_exact : hsum (q11EdgeS004G018082P00LogY ^ 2) 5 1 = q11EdgeS004G018082P00LogH5 := by
  have hBridge1 : q11EdgeS004G018082P00LogY = N3.frac (-3009835279) (546745978609) := rfl
  have hInt2 : (546745978609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (546745978609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (298931165125113085574881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3009835279 : Int) * (-3009835279 : Int) * (298931165125113085574881 : Int) = (9059108406713007841 : Int) * 546745978609 * 546745978609 := rfl
  have hBridge6 : (q11EdgeS004G018082P00LogY * q11EdgeS004G018082P00LogY) = N3.frac (9059108406713007841) (298931165125113085574881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P00LogY ^ 2) = (q11EdgeS004G018082P00LogY * q11EdgeS004G018082P00LogY) := pow_two q11EdgeS004G018082P00LogY
  have hBridge8 : (q11EdgeS004G018082P00LogY ^ 2) = N3.frac (9059108406713007841) (298931165125113085574881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G018082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (298931165125113085574881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9059108406713007841 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 298931165125113085574881 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G018082P00LogY ^ 2) * q11EdgeS004G018082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G018082P00LogY ^ 2) * q11EdgeS004G018082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G018082P00LogY ^ 2) * q11EdgeS004G018082P00LogH6)) = q11EdgeS004G018082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G018082P00LogY ^ 2) 5 0 q11EdgeS004G018082P00LogH6 q11EdgeS004G018082P00LogH5 q11EdgeS004G018082P00LogH6_exact hBridge32
theorem q11EdgeS004G018082P00LogH4_exact : hsum (q11EdgeS004G018082P00LogY ^ 2) 4 2 = q11EdgeS004G018082P00LogH4 := by
  have hBridge1 : q11EdgeS004G018082P00LogY = N3.frac (-3009835279) (546745978609) := rfl
  have hInt2 : (546745978609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (546745978609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (298931165125113085574881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3009835279 : Int) * (-3009835279 : Int) * (298931165125113085574881 : Int) = (9059108406713007841 : Int) * 546745978609 * 546745978609 := rfl
  have hBridge6 : (q11EdgeS004G018082P00LogY * q11EdgeS004G018082P00LogY) = N3.frac (9059108406713007841) (298931165125113085574881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P00LogY ^ 2) = (q11EdgeS004G018082P00LogY * q11EdgeS004G018082P00LogY) := pow_two q11EdgeS004G018082P00LogY
  have hBridge8 : (q11EdgeS004G018082P00LogY ^ 2) = N3.frac (9059108406713007841) (298931165125113085574881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082P00LogH4 = N3.frac (298938577122900396217660) (2690380486126017770173929) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G018082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (298931165125113085574881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (298931165125113085574881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9059108406713007841 : Int) * (1 : Int) * (298931165125113085574881 : Int) = (823555309701182531 : Int) * 298931165125113085574881 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G018082P00LogY ^ 2) * q11EdgeS004G018082P00LogH5) = N3.frac (823555309701182531) (298931165125113085574881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (298931165125113085574881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2690380486126017770173929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 298931165125113085574881 + (823555309701182531 : Int) * 9) * (2690380486126017770173929 : Int) = (298938577122900396217660 : Int) * 9 * 298931165125113085574881 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G018082P00LogY ^ 2) * q11EdgeS004G018082P00LogH5)) = N3.frac (298938577122900396217660) (2690380486126017770173929) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2690380486126017770173929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2690380486126017770173929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (298938577122900396217660 : Int) * 2690380486126017770173929 = (298938577122900396217660 : Int) * 2690380486126017770173929 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G018082P00LogY ^ 2) * q11EdgeS004G018082P00LogH5)) = q11EdgeS004G018082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G018082P00LogY ^ 2) 4 1 q11EdgeS004G018082P00LogH5 q11EdgeS004G018082P00LogH4 q11EdgeS004G018082P00LogH5_exact hBridge32
theorem q11EdgeS004G018082P00LogH3_exact : hsum (q11EdgeS004G018082P00LogY ^ 2) 3 3 = q11EdgeS004G018082P00LogH3 := by
  have hBridge1 : q11EdgeS004G018082P00LogY = N3.frac (-3009835279) (546745978609) := rfl
  have hInt2 : (546745978609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (546745978609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (298931165125113085574881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3009835279 : Int) * (-3009835279 : Int) * (298931165125113085574881 : Int) = (9059108406713007841 : Int) * 546745978609 * 546745978609 := rfl
  have hBridge6 : (q11EdgeS004G018082P00LogY * q11EdgeS004G018082P00LogY) = N3.frac (9059108406713007841) (298931165125113085574881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P00LogY ^ 2) = (q11EdgeS004G018082P00LogY * q11EdgeS004G018082P00LogY) := pow_two q11EdgeS004G018082P00LogY
  have hBridge8 : (q11EdgeS004G018082P00LogY ^ 2) = N3.frac (9059108406713007841) (298931165125113085574881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082P00LogH3 = N3.frac (804257530166358367081236849851781171604582181869) (5629670013432630429869284783832242258474264342143) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G018082P00LogH4 = N3.frac (298938577122900396217660) (2690380486126017770173929) := rfl
  have hInt19 : (298931165125113085574881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2690380486126017770173929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (804238573347518632838469254833177465496323477449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9059108406713007841 : Int) * (298938577122900396217660 : Int) * (804238573347518632838469254833177465496323477449 : Int) = (2708116977104891823942145514815158322672060 : Int) * 298931165125113085574881 * 2690380486126017770173929 := rfl
  have hBridge23 : ((q11EdgeS004G018082P00LogY ^ 2) * q11EdgeS004G018082P00LogH4) = N3.frac (2708116977104891823942145514815158322672060) (804238573347518632838469254833177465496323477449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (804238573347518632838469254833177465496323477449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5629670013432630429869284783832242258474264342143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 804238573347518632838469254833177465496323477449 + (2708116977104891823942145514815158322672060 : Int) * 7) * (5629670013432630429869284783832242258474264342143 : Int) = (804257530166358367081236849851781171604582181869 : Int) * 7 * 804238573347518632838469254833177465496323477449 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G018082P00LogY ^ 2) * q11EdgeS004G018082P00LogH4)) = N3.frac (804257530166358367081236849851781171604582181869) (5629670013432630429869284783832242258474264342143) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5629670013432630429869284783832242258474264342143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5629670013432630429869284783832242258474264342143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (804257530166358367081236849851781171604582181869 : Int) * 5629670013432630429869284783832242258474264342143 = (804257530166358367081236849851781171604582181869 : Int) * 5629670013432630429869284783832242258474264342143 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G018082P00LogY ^ 2) * q11EdgeS004G018082P00LogH4)) = q11EdgeS004G018082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G018082P00LogY ^ 2) 3 2 q11EdgeS004G018082P00LogH4 q11EdgeS004G018082P00LogH3 q11EdgeS004G018082P00LogH4_exact hBridge32
theorem q11EdgeS004G018082P00LogH2_exact : hsum (q11EdgeS004G018082P00LogY ^ 2) 2 4 = q11EdgeS004G018082P00LogH2 := by
  have hBridge1 : q11EdgeS004G018082P00LogY = N3.frac (-3009835279) (546745978609) := rfl
  have hInt2 : (546745978609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (546745978609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (298931165125113085574881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3009835279 : Int) * (-3009835279 : Int) * (298931165125113085574881 : Int) = (9059108406713007841 : Int) * 546745978609 * 546745978609 := rfl
  have hBridge6 : (q11EdgeS004G018082P00LogY * q11EdgeS004G018082P00LogY) = N3.frac (9059108406713007841) (298931165125113085574881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P00LogY ^ 2) = (q11EdgeS004G018082P00LogY * q11EdgeS004G018082P00LogY) := pow_two q11EdgeS004G018082P00LogY
  have hBridge8 : (q11EdgeS004G018082P00LogY ^ 2) = N3.frac (9059108406713007841) (298931165125113085574881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082P00LogH2 = N3.frac (1682920245666090711052148387755639293634555609847186740901639877855684128) (8414419081926636247821071289428658615452186097770557266699749002152549915) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G018082P00LogH3 = N3.frac (804257530166358367081236849851781171604582181869) (5629670013432630429869284783832242258474264342143) := rfl
  have hInt19 : (298931165125113085574881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5629670013432630429869284783832242258474264342143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1682883816385327249564214257885731723090437219554111453339949800430509983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9059108406713007841 : Int) * (804257530166358367081236849851781171604582181869 : Int) * (1682883816385327249564214257885731723090437219554111453339949800430509983 : Int) = (7285856152692297586825973981514108823678058615057512338015485034829 : Int) * 298931165125113085574881 * 5629670013432630429869284783832242258474264342143 := rfl
  have hBridge23 : ((q11EdgeS004G018082P00LogY ^ 2) * q11EdgeS004G018082P00LogH3) = N3.frac (7285856152692297586825973981514108823678058615057512338015485034829) (1682883816385327249564214257885731723090437219554111453339949800430509983) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1682883816385327249564214257885731723090437219554111453339949800430509983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8414419081926636247821071289428658615452186097770557266699749002152549915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1682883816385327249564214257885731723090437219554111453339949800430509983 + (7285856152692297586825973981514108823678058615057512338015485034829 : Int) * 5) * (8414419081926636247821071289428658615452186097770557266699749002152549915 : Int) = (1682920245666090711052148387755639293634555609847186740901639877855684128 : Int) * 5 * 1682883816385327249564214257885731723090437219554111453339949800430509983 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G018082P00LogY ^ 2) * q11EdgeS004G018082P00LogH3)) = N3.frac (1682920245666090711052148387755639293634555609847186740901639877855684128) (8414419081926636247821071289428658615452186097770557266699749002152549915) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8414419081926636247821071289428658615452186097770557266699749002152549915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8414419081926636247821071289428658615452186097770557266699749002152549915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1682920245666090711052148387755639293634555609847186740901639877855684128 : Int) * 8414419081926636247821071289428658615452186097770557266699749002152549915 = (1682920245666090711052148387755639293634555609847186740901639877855684128 : Int) * 8414419081926636247821071289428658615452186097770557266699749002152549915 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G018082P00LogY ^ 2) * q11EdgeS004G018082P00LogH3)) = q11EdgeS004G018082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G018082P00LogY ^ 2) 2 3 q11EdgeS004G018082P00LogH3 q11EdgeS004G018082P00LogH2 q11EdgeS004G018082P00LogH3_exact hBridge32
theorem q11EdgeS004G018082P00LogH1_exact : hsum (q11EdgeS004G018082P00LogY ^ 2) 1 5 = q11EdgeS004G018082P00LogH1 := by
  have hBridge1 : q11EdgeS004G018082P00LogY = N3.frac (-3009835279) (546745978609) := rfl
  have hInt2 : (546745978609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (546745978609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (298931165125113085574881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3009835279 : Int) * (-3009835279 : Int) * (298931165125113085574881 : Int) = (9059108406713007841 : Int) * 546745978609 * 546745978609 := rfl
  have hBridge6 : (q11EdgeS004G018082P00LogY * q11EdgeS004G018082P00LogY) = N3.frac (9059108406713007841) (298931165125113085574881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P00LogY ^ 2) = (q11EdgeS004G018082P00LogY * q11EdgeS004G018082P00LogY) := pow_two q11EdgeS004G018082P00LogY
  have hBridge8 : (q11EdgeS004G018082P00LogY ^ 2) = N3.frac (9059108406713007841) (298931165125113085574881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082P00LogH1 = N3.frac (838459279094049925453554059594090818611019781561707221121893629470614172090713695494550290809353) (2515332100011313752752380412971746434113381642732444952629725912299458352234196541588597822685115) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G018082P00LogH2 = N3.frac (1682920245666090711052148387755639293634555609847186740901639877855684128) (8414419081926636247821071289428658615452186097770557266699749002152549915) := rfl
  have hInt19 : (298931165125113085574881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8414419081926636247821071289428658615452186097770557266699749002152549915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2515332100011313752752380412971746434113381642732444952629725912299458352234196541588597822685115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9059108406713007841 : Int) * (1682920245666090711052148387755639293634555609847186740901639877855684128 : Int) * (2515332100011313752752380412971746434113381642732444952629725912299458352234196541588597822685115 : Int) = (15245756945341202760588603508673906559233984225570245318325370794721345981514965017683247648 : Int) * 298931165125113085574881 * 8414419081926636247821071289428658615452186097770557266699749002152549915 := rfl
  have hBridge23 : ((q11EdgeS004G018082P00LogY ^ 2) * q11EdgeS004G018082P00LogH2) = N3.frac (15245756945341202760588603508673906559233984225570245318325370794721345981514965017683247648) (2515332100011313752752380412971746434113381642732444952629725912299458352234196541588597822685115) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2515332100011313752752380412971746434113381642732444952629725912299458352234196541588597822685115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2515332100011313752752380412971746434113381642732444952629725912299458352234196541588597822685115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2515332100011313752752380412971746434113381642732444952629725912299458352234196541588597822685115 + (15245756945341202760588603508673906559233984225570245318325370794721345981514965017683247648 : Int) * 3) * (2515332100011313752752380412971746434113381642732444952629725912299458352234196541588597822685115 : Int) = (838459279094049925453554059594090818611019781561707221121893629470614172090713695494550290809353 : Int) * 3 * 2515332100011313752752380412971746434113381642732444952629725912299458352234196541588597822685115 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G018082P00LogY ^ 2) * q11EdgeS004G018082P00LogH2)) = N3.frac (838459279094049925453554059594090818611019781561707221121893629470614172090713695494550290809353) (2515332100011313752752380412971746434113381642732444952629725912299458352234196541588597822685115) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2515332100011313752752380412971746434113381642732444952629725912299458352234196541588597822685115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2515332100011313752752380412971746434113381642732444952629725912299458352234196541588597822685115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (838459279094049925453554059594090818611019781561707221121893629470614172090713695494550290809353 : Int) * 2515332100011313752752380412971746434113381642732444952629725912299458352234196541588597822685115 = (838459279094049925453554059594090818611019781561707221121893629470614172090713695494550290809353 : Int) * 2515332100011313752752380412971746434113381642732444952629725912299458352234196541588597822685115 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G018082P00LogY ^ 2) * q11EdgeS004G018082P00LogH2)) = q11EdgeS004G018082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G018082P00LogY ^ 2) 1 4 q11EdgeS004G018082P00LogH2 q11EdgeS004G018082P00LogH1 q11EdgeS004G018082P00LogH2_exact hBridge32
theorem q11EdgeS004G018082P00LogH0_exact : hsum (q11EdgeS004G018082P00LogY ^ 2) 0 6 = q11EdgeS004G018082P00LogH0 := by
  have hBridge1 : q11EdgeS004G018082P00LogY = N3.frac (-3009835279) (546745978609) := rfl
  have hInt2 : (546745978609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (546745978609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (298931165125113085574881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3009835279 : Int) * (-3009835279 : Int) * (298931165125113085574881 : Int) = (9059108406713007841 : Int) * 546745978609 * 546745978609 := rfl
  have hBridge6 : (q11EdgeS004G018082P00LogY * q11EdgeS004G018082P00LogY) = N3.frac (9059108406713007841) (298931165125113085574881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P00LogY ^ 2) = (q11EdgeS004G018082P00LogY * q11EdgeS004G018082P00LogY) := pow_two q11EdgeS004G018082P00LogY
  have hBridge8 : (q11EdgeS004G018082P00LogY ^ 2) = N3.frac (9059108406713007841) (298931165125113085574881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082P00LogH0 = N3.frac (751918751026483421004536278099124027793227949429486845593660586218022853828453815693329567064047106009423263349741733188) (751911155332979493568751664869206889690619334950908531882132750366219472507302865481712386656952271554387426132816596315) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G018082P00LogH1 = N3.frac (838459279094049925453554059594090818611019781561707221121893629470614172090713695494550290809353) (2515332100011313752752380412971746434113381642732444952629725912299458352234196541588597822685115) := rfl
  have hInt19 : (298931165125113085574881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2515332100011313752752380412971746434113381642732444952629725912299458352234196541588597822685115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (751911155332979493568751664869206889690619334950908531882132750366219472507302865481712386656952271554387426132816596315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9059108406713007841 : Int) * (838459279094049925453554059594090818611019781561707221121893629470614172090713695494550290809353 : Int) * (751911155332979493568751664869206889690619334950908531882132750366219472507302865481712386656952271554387426132816596315 : Int) = (7595693503927435784613229917138102608614478578313711527835851803381321150950211617180407094834455035837216925136873 : Int) * 298931165125113085574881 * 2515332100011313752752380412971746434113381642732444952629725912299458352234196541588597822685115 := rfl
  have hBridge23 : ((q11EdgeS004G018082P00LogY ^ 2) * q11EdgeS004G018082P00LogH1) = N3.frac (7595693503927435784613229917138102608614478578313711527835851803381321150950211617180407094834455035837216925136873) (751911155332979493568751664869206889690619334950908531882132750366219472507302865481712386656952271554387426132816596315) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (751911155332979493568751664869206889690619334950908531882132750366219472507302865481712386656952271554387426132816596315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (751911155332979493568751664869206889690619334950908531882132750366219472507302865481712386656952271554387426132816596315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 751911155332979493568751664869206889690619334950908531882132750366219472507302865481712386656952271554387426132816596315 + (7595693503927435784613229917138102608614478578313711527835851803381321150950211617180407094834455035837216925136873 : Int) * 1) * (751911155332979493568751664869206889690619334950908531882132750366219472507302865481712386656952271554387426132816596315 : Int) = (751918751026483421004536278099124027793227949429486845593660586218022853828453815693329567064047106009423263349741733188 : Int) * 1 * 751911155332979493568751664869206889690619334950908531882132750366219472507302865481712386656952271554387426132816596315 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G018082P00LogY ^ 2) * q11EdgeS004G018082P00LogH1)) = N3.frac (751918751026483421004536278099124027793227949429486845593660586218022853828453815693329567064047106009423263349741733188) (751911155332979493568751664869206889690619334950908531882132750366219472507302865481712386656952271554387426132816596315) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (751911155332979493568751664869206889690619334950908531882132750366219472507302865481712386656952271554387426132816596315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (751911155332979493568751664869206889690619334950908531882132750366219472507302865481712386656952271554387426132816596315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (751918751026483421004536278099124027793227949429486845593660586218022853828453815693329567064047106009423263349741733188 : Int) * 751911155332979493568751664869206889690619334950908531882132750366219472507302865481712386656952271554387426132816596315 = (751918751026483421004536278099124027793227949429486845593660586218022853828453815693329567064047106009423263349741733188 : Int) * 751911155332979493568751664869206889690619334950908531882132750366219472507302865481712386656952271554387426132816596315 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G018082P00LogY ^ 2) * q11EdgeS004G018082P00LogH1)) = q11EdgeS004G018082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G018082P00LogY ^ 2) 0 5 q11EdgeS004G018082P00LogH1 q11EdgeS004G018082P00LogH0 q11EdgeS004G018082P00LogH1_exact hBridge32
theorem q11EdgeS004G018082P00LogP0_exact : (q11EdgeS004G018082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G018082P00LogP0 := by
  have hBridge1 : q11EdgeS004G018082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G018082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G018082P00LogP1_exact : (q11EdgeS004G018082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G018082P00LogP1 := by
  have hBridge1 : q11EdgeS004G018082P00LogP1 = N3.frac (9059108406713007841) (298931165125113085574881) := rfl
  have hBridge2 : q11EdgeS004G018082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G018082P00LogY = N3.frac (-3009835279) (546745978609) := rfl
  have hInt4 : (546745978609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (546745978609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (298931165125113085574881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-3009835279 : Int) * (-3009835279 : Int) * (298931165125113085574881 : Int) = (9059108406713007841 : Int) * 546745978609 * 546745978609 := rfl
  have hBridge8 : (q11EdgeS004G018082P00LogY * q11EdgeS004G018082P00LogY) = N3.frac (9059108406713007841) (298931165125113085574881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082P00LogY ^ 2) = (q11EdgeS004G018082P00LogY * q11EdgeS004G018082P00LogY) := pow_two q11EdgeS004G018082P00LogY
  have hBridge10 : (q11EdgeS004G018082P00LogY ^ 2) = N3.frac (9059108406713007841) (298931165125113085574881) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (298931165125113085574881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (298931165125113085574881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (9059108406713007841 : Int) * (298931165125113085574881 : Int) = (9059108406713007841 : Int) * 1 * 298931165125113085574881 := rfl
  have hBridge15 : (q11EdgeS004G018082P00LogP0 * (q11EdgeS004G018082P00LogY ^ 2)) = N3.frac (9059108406713007841) (298931165125113085574881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (298931165125113085574881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (298931165125113085574881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9059108406713007841 : Int) * 298931165125113085574881 = (9059108406713007841 : Int) * 298931165125113085574881 := rfl
  have hBridge19 : (q11EdgeS004G018082P00LogP0 * (q11EdgeS004G018082P00LogY ^ 2)) = q11EdgeS004G018082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082P00LogY ^ 2) 0 q11EdgeS004G018082P00LogP0 q11EdgeS004G018082P00LogP1 q11EdgeS004G018082P00LogP0_exact hBridge19
theorem q11EdgeS004G018082P00LogP2_exact : (q11EdgeS004G018082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G018082P00LogP2 := by
  have hBridge1 : q11EdgeS004G018082P00LogP2 = N3.frac (82067445124578291488402403073327481281) (89359841483057625870941028314797496166258164161) := rfl
  have hBridge2 : q11EdgeS004G018082P00LogP1 = N3.frac (9059108406713007841) (298931165125113085574881) := rfl
  have hBridge3 : q11EdgeS004G018082P00LogY = N3.frac (-3009835279) (546745978609) := rfl
  have hInt4 : (546745978609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (546745978609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (298931165125113085574881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-3009835279 : Int) * (-3009835279 : Int) * (298931165125113085574881 : Int) = (9059108406713007841 : Int) * 546745978609 * 546745978609 := rfl
  have hBridge8 : (q11EdgeS004G018082P00LogY * q11EdgeS004G018082P00LogY) = N3.frac (9059108406713007841) (298931165125113085574881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082P00LogY ^ 2) = (q11EdgeS004G018082P00LogY * q11EdgeS004G018082P00LogY) := pow_two q11EdgeS004G018082P00LogY
  have hBridge10 : (q11EdgeS004G018082P00LogY ^ 2) = N3.frac (9059108406713007841) (298931165125113085574881) := hBridge9.trans hBridge8
  have hInt11 : (298931165125113085574881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (298931165125113085574881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (89359841483057625870941028314797496166258164161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9059108406713007841 : Int) * (9059108406713007841 : Int) * (89359841483057625870941028314797496166258164161 : Int) = (82067445124578291488402403073327481281 : Int) * 298931165125113085574881 * 298931165125113085574881 := rfl
  have hBridge15 : (q11EdgeS004G018082P00LogP1 * (q11EdgeS004G018082P00LogY ^ 2)) = N3.frac (82067445124578291488402403073327481281) (89359841483057625870941028314797496166258164161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (89359841483057625870941028314797496166258164161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (89359841483057625870941028314797496166258164161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (82067445124578291488402403073327481281 : Int) * 89359841483057625870941028314797496166258164161 = (82067445124578291488402403073327481281 : Int) * 89359841483057625870941028314797496166258164161 := rfl
  have hBridge19 : (q11EdgeS004G018082P00LogP1 * (q11EdgeS004G018082P00LogY ^ 2)) = q11EdgeS004G018082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082P00LogY ^ 2) 1 q11EdgeS004G018082P00LogP1 q11EdgeS004G018082P00LogP2 q11EdgeS004G018082P00LogP1_exact hBridge19
theorem q11EdgeS004G018082P00LogP3_exact : (q11EdgeS004G018082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G018082P00LogP3 := by
  have hBridge1 : q11EdgeS004G018082P00LogP3 = N3.frac (743457882045525649492366004841795694018039740200133724321) (26712441529925829358162131077551297191911701897684308783173806356039841) := rfl
  have hBridge2 : q11EdgeS004G018082P00LogP2 = N3.frac (82067445124578291488402403073327481281) (89359841483057625870941028314797496166258164161) := rfl
  have hBridge3 : q11EdgeS004G018082P00LogY = N3.frac (-3009835279) (546745978609) := rfl
  have hInt4 : (546745978609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (546745978609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (298931165125113085574881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-3009835279 : Int) * (-3009835279 : Int) * (298931165125113085574881 : Int) = (9059108406713007841 : Int) * 546745978609 * 546745978609 := rfl
  have hBridge8 : (q11EdgeS004G018082P00LogY * q11EdgeS004G018082P00LogY) = N3.frac (9059108406713007841) (298931165125113085574881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082P00LogY ^ 2) = (q11EdgeS004G018082P00LogY * q11EdgeS004G018082P00LogY) := pow_two q11EdgeS004G018082P00LogY
  have hBridge10 : (q11EdgeS004G018082P00LogY ^ 2) = N3.frac (9059108406713007841) (298931165125113085574881) := hBridge9.trans hBridge8
  have hInt11 : (89359841483057625870941028314797496166258164161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (298931165125113085574881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (26712441529925829358162131077551297191911701897684308783173806356039841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (82067445124578291488402403073327481281 : Int) * (9059108406713007841 : Int) * (26712441529925829358162131077551297191911701897684308783173806356039841 : Int) = (743457882045525649492366004841795694018039740200133724321 : Int) * 89359841483057625870941028314797496166258164161 * 298931165125113085574881 := rfl
  have hBridge15 : (q11EdgeS004G018082P00LogP2 * (q11EdgeS004G018082P00LogY ^ 2)) = N3.frac (743457882045525649492366004841795694018039740200133724321) (26712441529925829358162131077551297191911701897684308783173806356039841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (26712441529925829358162131077551297191911701897684308783173806356039841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (26712441529925829358162131077551297191911701897684308783173806356039841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (743457882045525649492366004841795694018039740200133724321 : Int) * 26712441529925829358162131077551297191911701897684308783173806356039841 = (743457882045525649492366004841795694018039740200133724321 : Int) * 26712441529925829358162131077551297191911701897684308783173806356039841 := rfl
  have hBridge19 : (q11EdgeS004G018082P00LogP2 * (q11EdgeS004G018082P00LogY ^ 2)) = q11EdgeS004G018082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082P00LogY ^ 2) 2 q11EdgeS004G018082P00LogP2 q11EdgeS004G018082P00LogP3 q11EdgeS004G018082P00LogP2_exact hBridge19
theorem q11EdgeS004G018082P00LogP4_exact : (q11EdgeS004G018082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G018082P00LogP4 := by
  have hBridge1 : q11EdgeS004G018082P00LogP4 = N3.frac (6735065549275669185356615414345622702907472020443986674532755997015405400961) (7985181269877186516674223533243639473375814738833158579776907658093518578521258862186024833921) := rfl
  have hBridge2 : q11EdgeS004G018082P00LogP3 = N3.frac (743457882045525649492366004841795694018039740200133724321) (26712441529925829358162131077551297191911701897684308783173806356039841) := rfl
  have hBridge3 : q11EdgeS004G018082P00LogY = N3.frac (-3009835279) (546745978609) := rfl
  have hInt4 : (546745978609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (546745978609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (298931165125113085574881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-3009835279 : Int) * (-3009835279 : Int) * (298931165125113085574881 : Int) = (9059108406713007841 : Int) * 546745978609 * 546745978609 := rfl
  have hBridge8 : (q11EdgeS004G018082P00LogY * q11EdgeS004G018082P00LogY) = N3.frac (9059108406713007841) (298931165125113085574881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082P00LogY ^ 2) = (q11EdgeS004G018082P00LogY * q11EdgeS004G018082P00LogY) := pow_two q11EdgeS004G018082P00LogY
  have hBridge10 : (q11EdgeS004G018082P00LogY ^ 2) = N3.frac (9059108406713007841) (298931165125113085574881) := hBridge9.trans hBridge8
  have hInt11 : (26712441529925829358162131077551297191911701897684308783173806356039841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (298931165125113085574881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7985181269877186516674223533243639473375814738833158579776907658093518578521258862186024833921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (743457882045525649492366004841795694018039740200133724321 : Int) * (9059108406713007841 : Int) * (7985181269877186516674223533243639473375814738833158579776907658093518578521258862186024833921 : Int) = (6735065549275669185356615414345622702907472020443986674532755997015405400961 : Int) * 26712441529925829358162131077551297191911701897684308783173806356039841 * 298931165125113085574881 := rfl
  have hBridge15 : (q11EdgeS004G018082P00LogP3 * (q11EdgeS004G018082P00LogY ^ 2)) = N3.frac (6735065549275669185356615414345622702907472020443986674532755997015405400961) (7985181269877186516674223533243639473375814738833158579776907658093518578521258862186024833921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7985181269877186516674223533243639473375814738833158579776907658093518578521258862186024833921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7985181269877186516674223533243639473375814738833158579776907658093518578521258862186024833921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6735065549275669185356615414345622702907472020443986674532755997015405400961 : Int) * 7985181269877186516674223533243639473375814738833158579776907658093518578521258862186024833921 = (6735065549275669185356615414345622702907472020443986674532755997015405400961 : Int) * 7985181269877186516674223533243639473375814738833158579776907658093518578521258862186024833921 := rfl
  have hBridge19 : (q11EdgeS004G018082P00LogP3 * (q11EdgeS004G018082P00LogY ^ 2)) = q11EdgeS004G018082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082P00LogY ^ 2) 3 q11EdgeS004G018082P00LogP3 q11EdgeS004G018082P00LogP4 q11EdgeS004G018082P00LogP3_exact hBridge19
theorem q11EdgeS004G018082P00LogP5_exact : (q11EdgeS004G018082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G018082P00LogP5 := by
  have hBridge1 : q11EdgeS004G018082P00LogP5 = N3.frac (61013688937206376474621810807488952788863413291814564583476350775150540016555352226844941935201) (2387019540739617439900798936092720284732124872860027085340103969416569753991437668195912338593499274775833098834338401) := rfl
  have hBridge2 : q11EdgeS004G018082P00LogP4 = N3.frac (6735065549275669185356615414345622702907472020443986674532755997015405400961) (7985181269877186516674223533243639473375814738833158579776907658093518578521258862186024833921) := rfl
  have hBridge3 : q11EdgeS004G018082P00LogY = N3.frac (-3009835279) (546745978609) := rfl
  have hInt4 : (546745978609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (546745978609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (298931165125113085574881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-3009835279 : Int) * (-3009835279 : Int) * (298931165125113085574881 : Int) = (9059108406713007841 : Int) * 546745978609 * 546745978609 := rfl
  have hBridge8 : (q11EdgeS004G018082P00LogY * q11EdgeS004G018082P00LogY) = N3.frac (9059108406713007841) (298931165125113085574881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082P00LogY ^ 2) = (q11EdgeS004G018082P00LogY * q11EdgeS004G018082P00LogY) := pow_two q11EdgeS004G018082P00LogY
  have hBridge10 : (q11EdgeS004G018082P00LogY ^ 2) = N3.frac (9059108406713007841) (298931165125113085574881) := hBridge9.trans hBridge8
  have hInt11 : (7985181269877186516674223533243639473375814738833158579776907658093518578521258862186024833921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (298931165125113085574881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2387019540739617439900798936092720284732124872860027085340103969416569753991437668195912338593499274775833098834338401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6735065549275669185356615414345622702907472020443986674532755997015405400961 : Int) * (9059108406713007841 : Int) * (2387019540739617439900798936092720284732124872860027085340103969416569753991437668195912338593499274775833098834338401 : Int) = (61013688937206376474621810807488952788863413291814564583476350775150540016555352226844941935201 : Int) * 7985181269877186516674223533243639473375814738833158579776907658093518578521258862186024833921 * 298931165125113085574881 := rfl
  have hBridge15 : (q11EdgeS004G018082P00LogP4 * (q11EdgeS004G018082P00LogY ^ 2)) = N3.frac (61013688937206376474621810807488952788863413291814564583476350775150540016555352226844941935201) (2387019540739617439900798936092720284732124872860027085340103969416569753991437668195912338593499274775833098834338401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2387019540739617439900798936092720284732124872860027085340103969416569753991437668195912338593499274775833098834338401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2387019540739617439900798936092720284732124872860027085340103969416569753991437668195912338593499274775833098834338401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (61013688937206376474621810807488952788863413291814564583476350775150540016555352226844941935201 : Int) * 2387019540739617439900798936092720284732124872860027085340103969416569753991437668195912338593499274775833098834338401 = (61013688937206376474621810807488952788863413291814564583476350775150540016555352226844941935201 : Int) * 2387019540739617439900798936092720284732124872860027085340103969416569753991437668195912338593499274775833098834338401 := rfl
  have hBridge19 : (q11EdgeS004G018082P00LogP4 * (q11EdgeS004G018082P00LogY ^ 2)) = q11EdgeS004G018082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082P00LogY ^ 2) 4 q11EdgeS004G018082P00LogP4 q11EdgeS004G018082P00LogP5 q11EdgeS004G018082P00LogP4_exact hBridge19
theorem q11EdgeS004G018082P00LogP6_exact : (q11EdgeS004G018082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G018082P00LogP6 := by
  have hBridge1 : q11EdgeS004G018082P00LogP6 = N3.frac (552729622375618729898610195018668108577087855397067884166487903675390410120164733509690068292018540690594026911041) (713554532489706183033332210622680485060995075214358450008111141663923479546280864260414390611177854836526438415545539237846853974060379305281) := rfl
  have hBridge2 : q11EdgeS004G018082P00LogP5 = N3.frac (61013688937206376474621810807488952788863413291814564583476350775150540016555352226844941935201) (2387019540739617439900798936092720284732124872860027085340103969416569753991437668195912338593499274775833098834338401) := rfl
  have hBridge3 : q11EdgeS004G018082P00LogY = N3.frac (-3009835279) (546745978609) := rfl
  have hInt4 : (546745978609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (546745978609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (298931165125113085574881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-3009835279 : Int) * (-3009835279 : Int) * (298931165125113085574881 : Int) = (9059108406713007841 : Int) * 546745978609 * 546745978609 := rfl
  have hBridge8 : (q11EdgeS004G018082P00LogY * q11EdgeS004G018082P00LogY) = N3.frac (9059108406713007841) (298931165125113085574881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082P00LogY ^ 2) = (q11EdgeS004G018082P00LogY * q11EdgeS004G018082P00LogY) := pow_two q11EdgeS004G018082P00LogY
  have hBridge10 : (q11EdgeS004G018082P00LogY ^ 2) = N3.frac (9059108406713007841) (298931165125113085574881) := hBridge9.trans hBridge8
  have hInt11 : (2387019540739617439900798936092720284732124872860027085340103969416569753991437668195912338593499274775833098834338401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (298931165125113085574881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (713554532489706183033332210622680485060995075214358450008111141663923479546280864260414390611177854836526438415545539237846853974060379305281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (61013688937206376474621810807488952788863413291814564583476350775150540016555352226844941935201 : Int) * (9059108406713007841 : Int) * (713554532489706183033332210622680485060995075214358450008111141663923479546280864260414390611177854836526438415545539237846853974060379305281 : Int) = (552729622375618729898610195018668108577087855397067884166487903675390410120164733509690068292018540690594026911041 : Int) * 2387019540739617439900798936092720284732124872860027085340103969416569753991437668195912338593499274775833098834338401 * 298931165125113085574881 := rfl
  have hBridge15 : (q11EdgeS004G018082P00LogP5 * (q11EdgeS004G018082P00LogY ^ 2)) = N3.frac (552729622375618729898610195018668108577087855397067884166487903675390410120164733509690068292018540690594026911041) (713554532489706183033332210622680485060995075214358450008111141663923479546280864260414390611177854836526438415545539237846853974060379305281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (713554532489706183033332210622680485060995075214358450008111141663923479546280864260414390611177854836526438415545539237846853974060379305281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (713554532489706183033332210622680485060995075214358450008111141663923479546280864260414390611177854836526438415545539237846853974060379305281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (552729622375618729898610195018668108577087855397067884166487903675390410120164733509690068292018540690594026911041 : Int) * 713554532489706183033332210622680485060995075214358450008111141663923479546280864260414390611177854836526438415545539237846853974060379305281 = (552729622375618729898610195018668108577087855397067884166487903675390410120164733509690068292018540690594026911041 : Int) * 713554532489706183033332210622680485060995075214358450008111141663923479546280864260414390611177854836526438415545539237846853974060379305281 := rfl
  have hBridge19 : (q11EdgeS004G018082P00LogP5 * (q11EdgeS004G018082P00LogY ^ 2)) = q11EdgeS004G018082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082P00LogY ^ 2) 5 q11EdgeS004G018082P00LogP5 q11EdgeS004G018082P00LogP6 q11EdgeS004G018082P00LogP5_exact hBridge19
def q11EdgeS004G018082P00LogPositive : QI := ⟨((1512141029623 : Rat) / 1099511627776), ((1512141029625 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G018082P00LogPositive_exact : logPos q11EdgeS004G018082P00LogArgument q11EdgeS004G018082P00LogK = q11EdgeS004G018082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G018082P00LogArgument q11EdgeS004G018082P00LogK q11EdgeS004G018082P00LogDown q11EdgeS004G018082P00LogUp q11EdgeS004G018082P00LogY q11EdgeS004G018082P00LogH0 q11EdgeS004G018082P00LogP6 q11EdgeS004G018082P00LogPositive
    q11EdgeS004G018082P00LogDown_exact q11EdgeS004G018082P00LogUp_exact q11EdgeS004G018082P00LogY_exact q11EdgeS004G018082P00LogH0_exact q11EdgeS004G018082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G018082P00LogDown = N3.frac (271868071665) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G018082P00LogUp = N3.frac (1087472286661) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G018082P00LogY = N3.frac (-3009835279) (546745978609) := rfl
  have hBridge7 : q11EdgeS004G018082P00LogH0 = N3.frac (751918751026483421004536278099124027793227949429486845593660586218022853828453815693329567064047106009423263349741733188) (751911155332979493568751664869206889690619334950908531882132750366219472507302865481712386656952271554387426132816596315) := rfl
  have hBridge8 : q11EdgeS004G018082P00LogP6 = N3.frac (552729622375618729898610195018668108577087855397067884166487903675390410120164733509690068292018540690594026911041) (713554532489706183033332210622680485060995075214358450008111141663923479546280864260414390611177854836526438415545539237846853974060379305281) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (271868071665 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 271868071664 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G018082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (546745978609 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 546745978608 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-3009835279 : Int) * 1 < (0 : Int) * 546745978609 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3009835278 rfl
  have hBridge16 : q11EdgeS004G018082P00LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G018082P00LogY) = N3.frac (3009835279) (546745978609) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-3009835279) (546745978609))
  have hInt18 : (546745978609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (751911155332979493568751664869206889690619334950908531882132750366219472507302865481712386656952271554387426132816596315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (411104400449553682462976350831412526893582781535031242237544147241027368631677076086948725035832363684409066868511510361761178225835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-3009835279 : Int) * (751918751026483421004536278099124027793227949429486845593660586218022853828453815693329567064047106009423263349741733188 : Int) * (411104400449553682462976350831412526893582781535031242237544147241027368631677076086948725035832363684409066868511510361761178225835 : Int) = (-2263151583781127263848062908858098557848633999481697430734225331150826371081140508495947175923165432185015044473360384087847539452 : Int) * 546745978609 * 751911155332979493568751664869206889690619334950908531882132750366219472507302865481712386656952271554387426132816596315 := rfl
  have hBridge22 : (q11EdgeS004G018082P00LogY * q11EdgeS004G018082P00LogH0) = N3.frac (-2263151583781127263848062908858098557848633999481697430734225331150826371081140508495947175923165432185015044473360384087847539452) (411104400449553682462976350831412526893582781535031242237544147241027368631677076086948725035832363684409066868511510361761178225835) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (411104400449553682462976350831412526893582781535031242237544147241027368631677076086948725035832363684409066868511510361761178225835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (411104400449553682462976350831412526893582781535031242237544147241027368631677076086948725035832363684409066868511510361761178225835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-2263151583781127263848062908858098557848633999481697430734225331150826371081140508495947175923165432185015044473360384087847539452 : Int) * (411104400449553682462976350831412526893582781535031242237544147241027368631677076086948725035832363684409066868511510361761178225835 : Int) = (-4526303167562254527696125817716197115697267998963394861468450662301652742162281016991894351846330864370030088946720768175695078904 : Int) * 1 * 411104400449553682462976350831412526893582781535031242237544147241027368631677076086948725035832363684409066868511510361761178225835 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G018082P00LogY * q11EdgeS004G018082P00LogH0)) = N3.frac (-4526303167562254527696125817716197115697267998963394861468450662301652742162281016991894351846330864370030088946720768175695078904) (411104400449553682462976350831412526893582781535031242237544147241027368631677076086948725035832363684409066868511510361761178225835) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (546745978609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (713554532489706183033332210622680485060995075214358450008111141663923479546280864260414390611177854836526438415545539237846853974060379305281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (390133071156971892261437291563098747055400557453403971197793130136678075415023726436430559014574817856745991289808817249201186186119562784519591906734129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3009835279 : Int) * (552729622375618729898610195018668108577087855397067884166487903675390410120164733509690068292018540690594026911041 : Int) * (390133071156971892261437291563098747055400557453403971197793130136678075415023726436430559014574817856745991289808817249201186186119562784519591906734129 : Int) = (1663625117174485042702009058036257336787521518256545470922180802008943820477950444209098655901236677892646925663526596415439 : Int) * 546745978609 * 713554532489706183033332210622680485060995075214358450008111141663923479546280864260414390611177854836526438415545539237846853974060379305281 := rfl
  have hBridge32 : ((-q11EdgeS004G018082P00LogY) * q11EdgeS004G018082P00LogP6) = N3.frac (1663625117174485042702009058036257336787521518256545470922180802008943820477950444209098655901236677892646925663526596415439) (390133071156971892261437291563098747055400557453403971197793130136678075415023726436430559014574817856745991289808817249201186186119562784519591906734129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (546745978609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (546745978609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (298931165125113085574881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-3009835279 : Int) * (-3009835279 : Int) * (298931165125113085574881 : Int) = (9059108406713007841 : Int) * 546745978609 * 546745978609 := rfl
  have hBridge37 : (q11EdgeS004G018082P00LogY * q11EdgeS004G018082P00LogY) = N3.frac (9059108406713007841) (298931165125113085574881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G018082P00LogY ^ 2) = (q11EdgeS004G018082P00LogY * q11EdgeS004G018082P00LogY) := pow_two q11EdgeS004G018082P00LogY
  have hBridge39 : (q11EdgeS004G018082P00LogY ^ 2) = N3.frac (9059108406713007841) (298931165125113085574881) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (298931165125113085574881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (298931165125113085574881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 298931165125113085574881 - (9059108406713007841 : Int) * 1) * (298931165125113085574881 : Int) = (298922106016706372567040 : Int) * 1 * 298931165125113085574881 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G018082P00LogY ^ 2)) = N3.frac (298922106016706372567040) (298931165125113085574881) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (390133071156971892261437291563098747055400557453403971197793130136678075415023726436430559014574817856745991289808817249201186186119562784519591906734129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (298931165125113085574881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (390121248174971418411898438421688770608919364688818442273965054499455971821040190571196950246390395508632417382538722976076250539092525278229073085071360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (298922106016706372567040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1663625117174485042702009058036257336787521518256545470922180802008943820477950444209098655901236677892646925663526596415439 : Int) * 298931165125113085574881 * (390121248174971418411898438421688770608919364688818442273965054499455971821040190571196950246390395508632417382538722976076250539092525278229073085071360 : Int) = (1663625117174485042702009058036257336787521518256545470922180802008943820477950444209098655901236677892646925663526596415439 : Int) * 390133071156971892261437291563098747055400557453403971197793130136678075415023726436430559014574817856745991289808817249201186186119562784519591906734129 * (298922106016706372567040 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G018082P00LogY) * q11EdgeS004G018082P00LogP6) / ((1 : Rat) - (q11EdgeS004G018082P00LogY ^ 2))) = N3.frac (1663625117174485042702009058036257336787521518256545470922180802008943820477950444209098655901236677892646925663526596415439) (390121248174971418411898438421688770608919364688818442273965054499455971821040190571196950246390395508632417382538722976076250539092525278229073085071360) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (390121248174971418411898438421688770608919364688818442273965054499455971821040190571196950246390395508632417382538722976076250539092525278229073085071360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (195060624087485709205949219210844385304459682344409221136982527249727985910520095285598475123195197754316208691269361488038125269546262639114536542535680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1663625117174485042702009058036257336787521518256545470922180802008943820477950444209098655901236677892646925663526596415439 : Int) * (195060624087485709205949219210844385304459682344409221136982527249727985910520095285598475123195197754316208691269361488038125269546262639114536542535680 : Int) = (1663625117174485042702009058036257336787521518256545470922180802008943820477950444209098655901236677892646925663526596415439 : Int) * 1 * 390121248174971418411898438421688770608919364688818442273965054499455971821040190571196950246390395508632417382538722976076250539092525278229073085071360 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G018082P00LogY) * q11EdgeS004G018082P00LogP6) / ((1 : Rat) - (q11EdgeS004G018082P00LogY ^ 2)))) = N3.frac (1663625117174485042702009058036257336787521518256545470922180802008943820477950444209098655901236677892646925663526596415439) (195060624087485709205949219210844385304459682344409221136982527249727985910520095285598475123195197754316208691269361488038125269546262639114536542535680) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS004G018082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G018082P00LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G018082P00LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G018082P00LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1087472286661 : Int) * 274877906944 - (271868071665 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS004G018082P00LogUp - q11EdgeS004G018082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1087472286660 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (271868071665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (1087472286660 : Int) = (1 : Int) * 1099511627776 * (271868071665 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G018082P00LogUp - q11EdgeS004G018082P00LogDown) / q11EdgeS004G018082P00LogDown) = N3.frac (1) (1087472286660) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (411104400449553682462976350831412526893582781535031242237544147241027368631677076086948725035832363684409066868511510361761178225835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (195060624087485709205949219210844385304459682344409221136982527249727985910520095285598475123195197754316208691269361488038125269546262639114536542535680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (4096273105837199893324933603427732091393653329232593643876633072244287704120922000997567977587099152840640382516656591248800630660471515421405267393249280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-4526303167562254527696125817716197115697267998963394861468450662301652742162281016991894351846330864370030088946720768175695078904 : Int) * 195060624087485709205949219210844385304459682344409221136982527249727985910520095285598475123195197754316208691269361488038125269546262639114536542535680 - (1663625117174485042702009058036257336787521518256545470922180802008943820477950444209098655901236677892646925663526596415439 : Int) * 411104400449553682462976350831412526893582781535031242237544147241027368631677076086948725035832363684409066868511510361761178225835) * (4096273105837199893324933603427732091393653329232593643876633072244287704120922000997567977587099152840640382516656591248800630660471515421405267393249280 : Int) = (-45100402510593270553187652131788605473655358290558917550730886059307574224819191084030835726771651771770866694974798956143817501393496090836915652381691 : Int) * 411104400449553682462976350831412526893582781535031242237544147241027368631677076086948725035832363684409066868511510361761178225835 * 195060624087485709205949219210844385304459682344409221136982527249727985910520095285598475123195197754316208691269361488038125269546262639114536542535680 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G018082P00LogY * q11EdgeS004G018082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G018082P00LogY) * q11EdgeS004G018082P00LogP6) / ((1 : Rat) - (q11EdgeS004G018082P00LogY ^ 2))))) = N3.frac (-45100402510593270553187652131788605473655358290558917550730886059307574224819191084030835726771651771770866694974798956143817501393496090836915652381691) (4096273105837199893324933603427732091393653329232593643876633072244287704120922000997567977587099152840640382516656591248800630660471515421405267393249280) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G018082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (4096273105837199893324933603427732091393653329232593643876633072244287704120922000997567977587099152840640382516656591248800630660471515421405267393249280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (390651045402259816486829147665761193408360798762568821323073680138043184673397255038983152159414210590423620464006098866348326746031905691280867328000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-45100402510593270553187652131788605473655358290558917550730886059307574224819191084030835726771651771770866694974798956143817501393496090836915652381691 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 4096273105837199893324933603427732091393653329232593643876633072244287704120922000997567977587099152840640382516656591248800630660471515421405267393249280) * (390651045402259816486829147665761193408360798762568821323073680138043184673397255038983152159414210590423620464006098866348326746031905691280867328000000000000000000000 : Int) = (537256231853349479977117768847272085132695696568280053281941196055057395767533275898773999880089023620699423483441424037010467322725827008166804252307797158145330258677 : Int) * 4096273105837199893324933603427732091393653329232593643876633072244287704120922000997567977587099152840640382516656591248800630660471515421405267393249280 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G018082P00LogY * q11EdgeS004G018082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G018082P00LogY) * q11EdgeS004G018082P00LogP6) / ((1 : Rat) - (q11EdgeS004G018082P00LogY ^ 2))))) + ((q11EdgeS004G018082P00LogK : Rat) * L2.lo)) = N3.frac (537256231853349479977117768847272085132695696568280053281941196055057395767533275898773999880089023620699423483441424037010467322725827008166804252307797158145330258677) (390651045402259816486829147665761193408360798762568821323073680138043184673397255038983152159414210590423620464006098866348326746031905691280867328000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (411104400449553682462976350831412526893582781535031242237544147241027368631677076086948725035832363684409066868511510361761178225835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (195060624087485709205949219210844385304459682344409221136982527249727985910520095285598475123195197754316208691269361488038125269546262639114536542535680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (4096273105837199893324933603427732091393653329232593643876633072244287704120922000997567977587099152840640382516656591248800630660471515421405267393249280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-4526303167562254527696125817716197115697267998963394861468450662301652742162281016991894351846330864370030088946720768175695078904 : Int) * 195060624087485709205949219210844385304459682344409221136982527249727985910520095285598475123195197754316208691269361488038125269546262639114536542535680 + (1663625117174485042702009058036257336787521518256545470922180802008943820477950444209098655901236677892646925663526596415439 : Int) * 411104400449553682462976350831412526893582781535031242237544147241027368631677076086948725035832363684409066868511510361761178225835) * (4096273105837199893324933603427732091393653329232593643876633072244287704120922000997567977587099152840640382516656591248800630660471515421405267393249280 : Int) = (-45100402510593270553187652061916350552326986497074537113208077914231670458044281305299242042396011311696948038192655408291877029902325212968798602933253 : Int) * 411104400449553682462976350831412526893582781535031242237544147241027368631677076086948725035832363684409066868511510361761178225835 * 195060624087485709205949219210844385304459682344409221136982527249727985910520095285598475123195197754316208691269361488038125269546262639114536542535680 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G018082P00LogY * q11EdgeS004G018082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G018082P00LogY) * q11EdgeS004G018082P00LogP6) / ((1 : Rat) - (q11EdgeS004G018082P00LogY ^ 2))))) = N3.frac (-45100402510593270553187652061916350552326986497074537113208077914231670458044281305299242042396011311696948038192655408291877029902325212968798602933253) (4096273105837199893324933603427732091393653329232593643876633072244287704120922000997567977587099152840640382516656591248800630660471515421405267393249280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (4096273105837199893324933603427732091393653329232593643876633072244287704120922000997567977587099152840640382516656591248800630660471515421405267393249280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1087472286660 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (819254621167439978664986720685546418278730665846518728775326614448857540824184400199513595517419830568128076503331318249760126132094303084281053478649856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-45100402510593270553187652061916350552326986497074537113208077914231670458044281305299242042396011311696948038192655408291877029902325212968798602933253 : Int) * 1087472286660 + (1 : Int) * 4096273105837199893324933603427732091393653329232593643876633072244287704120922000997567977587099152840640382516656591248800630660471515421405267393249280) * (819254621167439978664986720685546418278730665846518728775326614448857540824184400199513595517419830568128076503331318249760126132094303084281053478649856 : Int) = (-9020080501365297329763921553087333189871332568751373121217968920980304875286116558568546302270626933717396464102354011882958203120377836431673906275329 : Int) * 4096273105837199893324933603427732091393653329232593643876633072244287704120922000997567977587099152840640382516656591248800630660471515421405267393249280 * 1087472286660 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G018082P00LogY * q11EdgeS004G018082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G018082P00LogY) * q11EdgeS004G018082P00LogP6) / ((1 : Rat) - (q11EdgeS004G018082P00LogY ^ 2))))) + ((q11EdgeS004G018082P00LogUp - q11EdgeS004G018082P00LogDown) / q11EdgeS004G018082P00LogDown)) = N3.frac (-9020080501365297329763921553087333189871332568751373121217968920980304875286116558568546302270626933717396464102354011882958203120377836431673906275329) (819254621167439978664986720685546418278730665846518728775326614448857540824184400199513595517419830568128076503331318249760126132094303084281053478649856) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G018082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (819254621167439978664986720685546418278730665846518728775326614448857540824184400199513595517419830568128076503331318249760126132094303084281053478649856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (390651045402259816486829147665761193408360798762568821323073680138043184673397255038983152159414210590423620464006098866348326746031905691280867328000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-9020080501365297329763921553087333189871332568751373121217968920980304875286116558568546302270626933717396464102354011882958203120377836431673906275329 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 819254621167439978664986720685546418278730665846518728775326614448857540824184400199513595517419830568128076503331318249760126132094303084281053478649856) * (390651045402259816486829147665761193408360798762568821323073680138043184673397255038983152159414210590423620464006098866348326746031905691280867328000000000000000000000 : Int) = (537256231853708708484403896946525390502163294782778336298854452520289409196807060005569947872762931959740086280381009455941504009701775350602273630047320953353575587083 : Int) * 819254621167439978664986720685546418278730665846518728775326614448857540824184400199513595517419830568128076503331318249760126132094303084281053478649856 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G018082P00LogY * q11EdgeS004G018082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G018082P00LogY) * q11EdgeS004G018082P00LogP6) / ((1 : Rat) - (q11EdgeS004G018082P00LogY ^ 2))))) + ((q11EdgeS004G018082P00LogUp - q11EdgeS004G018082P00LogDown) / q11EdgeS004G018082P00LogDown)) + ((q11EdgeS004G018082P00LogK : Rat) * L2.hi)) = N3.frac (537256231853708708484403896946525390502163294782778336298854452520289409196807060005569947872762931959740086280381009455941504009701775350602273630047320953353575587083) (390651045402259816486829147665761193408360798762568821323073680138043184673397255038983152159414210590423620464006098866348326746031905691280867328000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (390651045402259816486829147665761193408360798762568821323073680138043184673397255038983152159414210590423620464006098866348326746031905691280867328000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1512141029623 : Int) * 390651045402259816486829147665761193408360798762568821323073680138043184673397255038983152159414210590423620464006098866348326746031905691280867328000000000000000000000 ≤ (537256231853349479977117768847272085132695696568280053281941196055057395767533275898773999880089023620699423483441424037010467322725827008166804252307797158145330258677 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1868934091019288325795396859955355158256724789023728576120892999106863756801301616430938244812129721884974169340322852815669482982694140523800585198969891055418212352 rfl
  have hInt115 : (537256231853349479977117768847272085132695696568280053281941196055057395767533275898773999880089023620699423483441424037010467322725827008166804252307797158145330258677 : Int) * 1099511627776 < ((1512141029623 : Int)+1) * 390651045402259816486829147665761193408360798762568821323073680138043184673397255038983152159414210590423620464006098866348326746031905691280867328000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 388782111311240528161033750805805838250104073973545092746952787138936320916595953422552213914602080868538646294665776013532657263049211550757066742801030108944581787647 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G018082P00LogY * q11EdgeS004G018082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G018082P00LogY) * q11EdgeS004G018082P00LogP6) / ((1 : Rat) - (q11EdgeS004G018082P00LogY ^ 2))))) + ((q11EdgeS004G018082P00LogK : Rat) * L2.lo))) = N3.frac (1512141029623) 1099511627776 := root129_rdn_cert (1512141029623 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (390651045402259816486829147665761193408360798762568821323073680138043184673397255038983152159414210590423620464006098866348326746031905691280867328000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1512141029625 : Int)-1) * 390651045402259816486829147665761193408360798762568821323073680138043184673397255038983152159414210590423620464006098866348326746031905691280867328000000000000000000000 < (537256231853708708484403896946525390502163294782778336298854452520289409196807060005569947872762931959740086280381009455941504009701775350602273630047320953353575587083 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6193809478472854433420926125914165062054289109885662333254247987773891909815047883376466707817561248429868804793257570566483689462780206228560657702059823484169617407 rfl
  have hInt119 : (537256231853708708484403896946525390502163294782778336298854452520289409196807060005569947872762931959740086280381009455941504009701775350602273630047320953353575587083 : Int) * 1099511627776 ≤ (1512141029625 : Int) * 390651045402259816486829147665761193408360798762568821323073680138043184673397255038983152159414210590423620464006098866348326746031905691280867328000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 384457235923786962053408221539847028346306509652683158989819432150269292763582207155606685451596649341993751659212841295781843056569125485052306670297940176515830382592 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G018082P00LogY * q11EdgeS004G018082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G018082P00LogY) * q11EdgeS004G018082P00LogP6) / ((1 : Rat) - (q11EdgeS004G018082P00LogY ^ 2))))) + ((q11EdgeS004G018082P00LogUp - q11EdgeS004G018082P00LogDown) / q11EdgeS004G018082P00LogDown)) + ((q11EdgeS004G018082P00LogK : Rat) * L2.hi))) = N3.frac (1512141029625) 1099511627776 := root129_rup_cert (1512141029625 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G018082P00LogPositive.lo = N3.frac (1512141029623) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G018082P00LogPositive.hi = N3.frac (1512141029625) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1512141029623 : Int) * 1099511627776 = (1512141029623 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G018082P00LogY * q11EdgeS004G018082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G018082P00LogY) * q11EdgeS004G018082P00LogP6) / ((1 : Rat) - (q11EdgeS004G018082P00LogY ^ 2))))) + ((q11EdgeS004G018082P00LogK : Rat) * L2.lo))) = q11EdgeS004G018082P00LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1512141029625 : Int) * 1099511627776 = (1512141029625 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G018082P00LogY * q11EdgeS004G018082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G018082P00LogY) * q11EdgeS004G018082P00LogP6) / ((1 : Rat) - (q11EdgeS004G018082P00LogY ^ 2))))) + ((q11EdgeS004G018082P00LogUp - q11EdgeS004G018082P00LogDown) / q11EdgeS004G018082P00LogDown)) + ((q11EdgeS004G018082P00LogK : Rat) * L2.hi))) = q11EdgeS004G018082P00LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G018082P00LogValue : QI := ⟨((1512141029623 : Rat) / 1099511627776), ((1512141029625 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G018082P00LogValue_exact : logI q11EdgeS004G018082P00LogArgument = q11EdgeS004G018082P00LogValue := by
  refine q11LogI082_exact q11EdgeS004G018082P00LogArgument q11EdgeS004G018082P00LogK q11EdgeS004G018082P00LogPositive q11EdgeS004G018082P00LogValue q11EdgeS004G018082P00LogK_exact q11EdgeS004G018082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G018082P00LogArgument = N3.frac (8044554467690385958315211367209087512493041) (2033403813136092531312791050808226025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2033403813136092531312791050808226025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2033403813136092531312791050808226024999999 rfl
  have hInt7 : (0 : Int) * 2033403813136092531312791050808226025000000 < (8044554467690385958315211367209087512493041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8044554467690385958315211367209087512493040 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G018082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G018082P00LogPositive.lo = N3.frac (1512141029623) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G018082P00LogPositive.hi = N3.frac (1512141029625) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G018082P00LogValue.lo = N3.frac (1512141029623) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G018082P00LogValue.hi = N3.frac (1512141029625) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1512141029623 : Int) * 1099511627776 = (1512141029623 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G018082P00LogPositive.lo = q11EdgeS004G018082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1512141029625 : Int) * 1099511627776 = (1512141029625 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G018082P00LogPositive.hi = q11EdgeS004G018082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G018082P00AtanMagnitude : Rat := ((2625074929536930704679 : Rat) / 1074027970775000000000)
def q11EdgeS004G018082P00AtanReduced : Rat := ((1074027970775000000000 : Rat) / 2625074929536930704679)
def q11EdgeS004G018082P00AtanRatio : Rat := ((-477018987986930704679 : Rat) / 6324177829848861409358)
def q11EdgeS004G018082P00AtanDown : Rat := ((-82933772275 : Rat) / 1099511627776)
def q11EdgeS004G018082P00AtanUp : Rat := ((-41466886137 : Rat) / 549755813888)
def q11EdgeS004G018082P00AtanIndex : Nat := 2
theorem q11EdgeS004G018082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G018082P00AtanArgument = q11EdgeS004G018082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS004G018082P00AtanArgument = N3.frac (2625074929536930704679) (1074027970775000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1074027970775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1074027970774999999999 rfl
  have hInt5 : (0 : Int) * 1074027970775000000000 ≤ (2625074929536930704679 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2625074929536930704679 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G018082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G018082P00AtanMagnitude = N3.frac (2625074929536930704679) (1074027970775000000000) := rfl
  have hInt8 : (1074027970775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1074027970775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2625074929536930704679 : Int) * 1074027970775000000000 = (2625074929536930704679 : Int) * 1074027970775000000000 := rfl
  have hBridge11 : q11EdgeS004G018082P00AtanArgument = q11EdgeS004G018082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G018082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS004G018082P00AtanMagnitude = q11EdgeS004G018082P00AtanReduced := by
  have hBridge1 : q11EdgeS004G018082P00AtanMagnitude = N3.frac (2625074929536930704679) (1074027970775000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1074027970775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1074027970774999999999 rfl
  have hInt5 : (1 : Int) * 1074027970775000000000 < (2625074929536930704679 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1551046958761930704678 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G018082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1074027970775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2625074929536930704679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2625074929536930704679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1074027970775000000000 * (2625074929536930704679 : Int) = (1074027970775000000000 : Int) * 1 * (2625074929536930704679 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G018082P00AtanMagnitude) = N3.frac (1074027970775000000000) (2625074929536930704679) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G018082P00AtanReduced = N3.frac (1074027970775000000000) (2625074929536930704679) := rfl
  have hInt14 : (2625074929536930704679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2625074929536930704679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1074027970775000000000 : Int) * 2625074929536930704679 = (1074027970775000000000 : Int) * 2625074929536930704679 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G018082P00AtanMagnitude) = q11EdgeS004G018082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G018082P00AtanIndex_exact : atIdx q11EdgeS004G018082P00AtanReduced = q11EdgeS004G018082P00AtanIndex := by
  have hBridge1 : q11EdgeS004G018082P00AtanReduced = N3.frac (1074027970775000000000) (2625074929536930704679) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (2625074929536930704679 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2625074929536930704678 rfl
  have hInt12 : (1 : Int) * 2625074929536930704679 ≤ (1074027970775000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5967148836663069295321 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G018082P00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (2625074929536930704679 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2625074929536930704678 rfl
  have hInt24 : (3 : Int) * 2625074929536930704679 ≤ (1074027970775000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 716998977589207885963 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G018082P00AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (2625074929536930704679 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2625074929536930704678 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (1074027970775000000000 : Int) * 8 < (5 : Int) * 2625074929536930704679 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4533150881484653523394 rfl
  have hBridge37 : q11EdgeS004G018082P00AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G018082P00AtanIndex]
theorem q11EdgeS004G018082P00AtanRatio_exact : (q11EdgeS004G018082P00AtanReduced - (q11EdgeS004G018082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS004G018082P00AtanReduced * ((q11EdgeS004G018082P00AtanIndex : Rat) / 4)) = q11EdgeS004G018082P00AtanRatio := by
  have hBridge1 : q11EdgeS004G018082P00AtanReduced = N3.frac (1074027970775000000000) (2625074929536930704679) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G018082P00AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G018082P00AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G018082P00AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G018082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2625074929536930704679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5250149859073861409358 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1074027970775000000000 : Int) * 2 - (1 : Int) * 2625074929536930704679) * (5250149859073861409358 : Int) = (-477018987986930704679 : Int) * 2625074929536930704679 * 2 := rfl
  have hBridge16 : (q11EdgeS004G018082P00AtanReduced - ((q11EdgeS004G018082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (-477018987986930704679) (5250149859073861409358) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2625074929536930704679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2625074929536930704679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1074027970775000000000 : Int) * (1 : Int) * (2625074929536930704679 : Int) = (537013985387500000000 : Int) * 2625074929536930704679 * 2 := rfl
  have hBridge22 : (q11EdgeS004G018082P00AtanReduced * ((q11EdgeS004G018082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (537013985387500000000) (2625074929536930704679) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2625074929536930704679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2625074929536930704679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 2625074929536930704679 + (537013985387500000000 : Int) * 1) * (2625074929536930704679 : Int) = (3162088914924430704679 : Int) * 1 * 2625074929536930704679 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G018082P00AtanReduced * ((q11EdgeS004G018082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (3162088914924430704679) (2625074929536930704679) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (5250149859073861409358 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2625074929536930704679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6324177829848861409358 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3162088914924430704679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-477018987986930704679 : Int) * 2625074929536930704679 * (6324177829848861409358 : Int) = (-477018987986930704679 : Int) * 5250149859073861409358 * (3162088914924430704679 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G018082P00AtanReduced - ((q11EdgeS004G018082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G018082P00AtanReduced * ((q11EdgeS004G018082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-477018987986930704679) (6324177829848861409358) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G018082P00AtanRatio = N3.frac (-477018987986930704679) (6324177829848861409358) := rfl
  have hInt35 : (6324177829848861409358 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (6324177829848861409358 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-477018987986930704679 : Int) * 6324177829848861409358 = (-477018987986930704679 : Int) * 6324177829848861409358 := rfl
  have hBridge38 : ((q11EdgeS004G018082P00AtanReduced - ((q11EdgeS004G018082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G018082P00AtanReduced * ((q11EdgeS004G018082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G018082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G018082P00AtanDown_exact : rdn q11EdgeS004G018082P00AtanRatio = q11EdgeS004G018082P00AtanDown := by
  have hBridge1 : q11EdgeS004G018082P00AtanRatio = N3.frac (-477018987986930704679) (6324177829848861409358) := rfl
  have hInt2 : 0 < (6324177829848861409358 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-82933772275 : Int) * 6324177829848861409358 ≤ (-477018987986930704679 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5718801276009896385546 rfl
  have hInt4 : (-477018987986930704679 : Int) * 1099511627776 < ((-82933772275 : Int)+1) * 6324177829848861409358 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 605376553838965023811 rfl
  have hBridge5 : (rdn q11EdgeS004G018082P00AtanRatio) = N3.frac (-82933772275) 1099511627776 := root129_rdn_cert (-82933772275 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G018082P00AtanDown = N3.frac (-82933772275) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-82933772275 : Int) * 1099511627776 = (-82933772275 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G018082P00AtanRatio) = q11EdgeS004G018082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G018082P00AtanUp_exact : rup q11EdgeS004G018082P00AtanRatio = q11EdgeS004G018082P00AtanUp := by
  have hBridge1 : q11EdgeS004G018082P00AtanRatio = N3.frac (-477018987986930704679) (6324177829848861409358) := rfl
  have hInt2 : 0 < (6324177829848861409358 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-82933772274 : Int)-1) * 6324177829848861409358 < (-477018987986930704679 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5718801276009896385545 rfl
  have hInt4 : (-477018987986930704679 : Int) * 1099511627776 ≤ (-82933772274 : Int) * 6324177829848861409358 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 605376553838965023812 rfl
  have hBridge5 : (rup q11EdgeS004G018082P00AtanRatio) = N3.frac (-82933772274) 1099511627776 := root129_rup_cert (-82933772274 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G018082P00AtanUp = N3.frac (-41466886137) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-82933772274 : Int) * 549755813888 = (-41466886137 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G018082P00AtanRatio) = q11EdgeS004G018082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G018082P00AtanH0 : Rat := ((1786117003552527580606880630488423935921204561667329897411951475976599471968451954795192126233771040085383428265392509965193 : Rat) / (693 * 2 ^ 400))
def q11EdgeS004G018082P00AtanH1 : Rat := ((491735498297296904556139272883132104387113037755997288546892337502305901869426722302675143041382431 : Rat) / (693 * 2 ^ 320))
def q11EdgeS004G018082P00AtanH2 : Rat := ((1219471081066512456701421445182599068226862723809987188177310707397285132893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G018082P00AtanH3 : Rat := ((144051387085787093269110243158512264216271129293999 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G018082P00AtanH4 : Rat := ((13236281920507066893687311 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G018082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G018082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G018082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G018082P00AtanP1 : Rat := ((6878010583761558675625 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G018082P00AtanP2 : Rat := ((47307029590336017150628399895169703969140625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G018082P00AtanP3 : Rat := ((325378250208652359290660623099303164841404652754596415244384765625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G018082P00AtanP4 : Rat := ((2237955048660927514675163309395808596263417319308545436461244403417610832202301025390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G018082P00AtanP5 : Rat := ((15392678510672473507498159437037814982926222691446024171646096679392411546969022578762108929958438873291015625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G018082P00AtanP6 : Rat := ((105871005708844379092268596813480610431758137931421573965837118675832703693303134037276422577635742249285336102204382419586181640625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G018082P00AtanH6_exact : hsum (-q11EdgeS004G018082P00AtanDown ^ 2) 6 0 = q11EdgeS004G018082P00AtanH6 := by
  have hBridge1 : q11EdgeS004G018082P00AtanDown = N3.frac (-82933772275) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-82933772275 : Int) * (-82933772275 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6878010583761558675625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G018082P00AtanDown * q11EdgeS004G018082P00AtanDown) = N3.frac (6878010583761558675625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P00AtanDown ^ 2) = (q11EdgeS004G018082P00AtanDown * q11EdgeS004G018082P00AtanDown) := pow_two q11EdgeS004G018082P00AtanDown
  have hBridge8 : (q11EdgeS004G018082P00AtanDown ^ 2) = N3.frac (6878010583761558675625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G018082P00AtanDown ^ 2)) = N3.frac (-6878010583761558675625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6878010583761558675625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G018082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G018082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G018082P00AtanH5_exact : hsum (-q11EdgeS004G018082P00AtanDown ^ 2) 5 1 = q11EdgeS004G018082P00AtanH5 := by
  have hBridge1 : q11EdgeS004G018082P00AtanDown = N3.frac (-82933772275) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-82933772275 : Int) * (-82933772275 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6878010583761558675625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G018082P00AtanDown * q11EdgeS004G018082P00AtanDown) = N3.frac (6878010583761558675625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P00AtanDown ^ 2) = (q11EdgeS004G018082P00AtanDown * q11EdgeS004G018082P00AtanDown) := pow_two q11EdgeS004G018082P00AtanDown
  have hBridge8 : (q11EdgeS004G018082P00AtanDown ^ 2) = N3.frac (6878010583761558675625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G018082P00AtanDown ^ 2)) = N3.frac (-6878010583761558675625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6878010583761558675625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G018082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G018082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-6878010583761558675625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G018082P00AtanDown ^ 2)) * q11EdgeS004G018082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G018082P00AtanDown ^ 2)) * q11EdgeS004G018082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G018082P00AtanDown ^ 2)) * q11EdgeS004G018082P00AtanH6)) = q11EdgeS004G018082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G018082P00AtanDown ^ 2) 5 0 q11EdgeS004G018082P00AtanH6 q11EdgeS004G018082P00AtanH5 q11EdgeS004G018082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c7bbead2fdbda865 : q11EdgeS004G018082P00AtanH4 = N3.frac (13236281920507066893687311) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G018082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082P00AtanH4_exact : hsum (-q11EdgeS004G018082P00AtanDown ^ 2) 4 2 = q11EdgeS004G018082P00AtanH4 := by
  have hBridge1 : q11EdgeS004G018082P00AtanDown = N3.frac (-82933772275) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-82933772275 : Int) * (-82933772275 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6878010583761558675625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G018082P00AtanDown * q11EdgeS004G018082P00AtanDown) = N3.frac (6878010583761558675625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P00AtanDown ^ 2) = (q11EdgeS004G018082P00AtanDown * q11EdgeS004G018082P00AtanDown) := pow_two q11EdgeS004G018082P00AtanDown
  have hBridge8 : (q11EdgeS004G018082P00AtanDown ^ 2) = N3.frac (6878010583761558675625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G018082P00AtanDown ^ 2)) = N3.frac (-6878010583761558675625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6878010583761558675625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G018082P00AtanH4 = N3.frac (13236281920507066893687311) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c7bbead2fdbda865
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G018082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-6878010583761558675625 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-6878010583761558675625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G018082P00AtanDown ^ 2)) * q11EdgeS004G018082P00AtanH5) = N3.frac (-6878010583761558675625) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-6878010583761558675625 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13236281920507066893687311 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G018082P00AtanDown ^ 2)) * q11EdgeS004G018082P00AtanH5)) = N3.frac (13236281920507066893687311) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13236281920507066893687311 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13236281920507066893687311 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G018082P00AtanDown ^ 2)) * q11EdgeS004G018082P00AtanH5)) = q11EdgeS004G018082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G018082P00AtanDown ^ 2) 4 1 q11EdgeS004G018082P00AtanH5 q11EdgeS004G018082P00AtanH4 q11EdgeS004G018082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c43dc8815705d797 : q11EdgeS004G018082P00AtanH3 = N3.frac (144051387085787093269110243158512264216271129293999) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G018082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082P00AtanH3_exact : hsum (-q11EdgeS004G018082P00AtanDown ^ 2) 3 3 = q11EdgeS004G018082P00AtanH3 := by
  have hBridge1 : q11EdgeS004G018082P00AtanDown = N3.frac (-82933772275) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-82933772275 : Int) * (-82933772275 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6878010583761558675625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G018082P00AtanDown * q11EdgeS004G018082P00AtanDown) = N3.frac (6878010583761558675625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P00AtanDown ^ 2) = (q11EdgeS004G018082P00AtanDown * q11EdgeS004G018082P00AtanDown) := pow_two q11EdgeS004G018082P00AtanDown
  have hBridge8 : (q11EdgeS004G018082P00AtanDown ^ 2) = N3.frac (6878010583761558675625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G018082P00AtanDown ^ 2)) = N3.frac (-6878010583761558675625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6878010583761558675625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G018082P00AtanH3 = N3.frac (144051387085787093269110243158512264216271129293999) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c43dc8815705d797
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G018082P00AtanH4 = N3.frac (13236281920507066893687311) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c7bbead2fdbda865
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-6878010583761558675625 : Int) * (13236281920507066893687311 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-91039287138899376150650754342822104238027494375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G018082P00AtanDown ^ 2)) * q11EdgeS004G018082P00AtanH4) = N3.frac (-91039287138899376150650754342822104238027494375) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-91039287138899376150650754342822104238027494375 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144051387085787093269110243158512264216271129293999 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G018082P00AtanDown ^ 2)) * q11EdgeS004G018082P00AtanH4)) = N3.frac (144051387085787093269110243158512264216271129293999) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144051387085787093269110243158512264216271129293999 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144051387085787093269110243158512264216271129293999 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G018082P00AtanDown ^ 2)) * q11EdgeS004G018082P00AtanH4)) = q11EdgeS004G018082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G018082P00AtanDown ^ 2) 3 2 q11EdgeS004G018082P00AtanH4 q11EdgeS004G018082P00AtanH3 q11EdgeS004G018082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_2bea542fc47aec18 : q11EdgeS004G018082P00AtanH2 = N3.frac (1219471081066512456701421445182599068226862723809987188177310707397285132893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G018082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082P00AtanH2_exact : hsum (-q11EdgeS004G018082P00AtanDown ^ 2) 2 4 = q11EdgeS004G018082P00AtanH2 := by
  have hBridge1 : q11EdgeS004G018082P00AtanDown = N3.frac (-82933772275) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-82933772275 : Int) * (-82933772275 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6878010583761558675625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G018082P00AtanDown * q11EdgeS004G018082P00AtanDown) = N3.frac (6878010583761558675625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P00AtanDown ^ 2) = (q11EdgeS004G018082P00AtanDown * q11EdgeS004G018082P00AtanDown) := pow_two q11EdgeS004G018082P00AtanDown
  have hBridge8 : (q11EdgeS004G018082P00AtanDown ^ 2) = N3.frac (6878010583761558675625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G018082P00AtanDown ^ 2)) = N3.frac (-6878010583761558675625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6878010583761558675625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G018082P00AtanH2 = N3.frac (1219471081066512456701421445182599068226862723809987188177310707397285132893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2bea542fc47aec18
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G018082P00AtanH3 = N3.frac (144051387085787093269110243158512264216271129293999) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c43dc8815705d797
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-6878010583761558675625 : Int) * (144051387085787093269110243158512264216271129293999 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-990786964981576739960744566448692648316723344963349960192478019700074375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G018082P00AtanDown ^ 2)) * q11EdgeS004G018082P00AtanH3) = N3.frac (-990786964981576739960744566448692648316723344963349960192478019700074375) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-990786964981576739960744566448692648316723344963349960192478019700074375 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1219471081066512456701421445182599068226862723809987188177310707397285132893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G018082P00AtanDown ^ 2)) * q11EdgeS004G018082P00AtanH3)) = N3.frac (1219471081066512456701421445182599068226862723809987188177310707397285132893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1219471081066512456701421445182599068226862723809987188177310707397285132893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1219471081066512456701421445182599068226862723809987188177310707397285132893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G018082P00AtanDown ^ 2)) * q11EdgeS004G018082P00AtanH3)) = q11EdgeS004G018082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G018082P00AtanDown ^ 2) 2 3 q11EdgeS004G018082P00AtanH3 q11EdgeS004G018082P00AtanH2 q11EdgeS004G018082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_840c7f5bc1b684e6 : q11EdgeS004G018082P00AtanH1 = N3.frac (491735498297296904556139272883132104387113037755997288546892337502305901869426722302675143041382431) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G018082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082P00AtanH1_exact : hsum (-q11EdgeS004G018082P00AtanDown ^ 2) 1 5 = q11EdgeS004G018082P00AtanH1 := by
  have hBridge1 : q11EdgeS004G018082P00AtanDown = N3.frac (-82933772275) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-82933772275 : Int) * (-82933772275 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6878010583761558675625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G018082P00AtanDown * q11EdgeS004G018082P00AtanDown) = N3.frac (6878010583761558675625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P00AtanDown ^ 2) = (q11EdgeS004G018082P00AtanDown * q11EdgeS004G018082P00AtanDown) := pow_two q11EdgeS004G018082P00AtanDown
  have hBridge8 : (q11EdgeS004G018082P00AtanDown ^ 2) = N3.frac (6878010583761558675625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G018082P00AtanDown ^ 2)) = N3.frac (-6878010583761558675625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6878010583761558675625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G018082P00AtanH1 = N3.frac (491735498297296904556139272883132104387113037755997288546892337502305901869426722302675143041382431) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_840c7f5bc1b684e6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G018082P00AtanH2 = N3.frac (1219471081066512456701421445182599068226862723809987188177310707397285132893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2bea542fc47aec18
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-6878010583761558675625 : Int) * (1219471081066512456701421445182599068226862723809987188177310707397285132893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-1677507000433324477110741242034434086111706908389501310874273904626854785901244752629099040966625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G018082P00AtanDown ^ 2)) * q11EdgeS004G018082P00AtanH2) = N3.frac (-1677507000433324477110741242034434086111706908389501310874273904626854785901244752629099040966625) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-1677507000433324477110741242034434086111706908389501310874273904626854785901244752629099040966625 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (491735498297296904556139272883132104387113037755997288546892337502305901869426722302675143041382431 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G018082P00AtanDown ^ 2)) * q11EdgeS004G018082P00AtanH2)) = N3.frac (491735498297296904556139272883132104387113037755997288546892337502305901869426722302675143041382431) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (491735498297296904556139272883132104387113037755997288546892337502305901869426722302675143041382431 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (491735498297296904556139272883132104387113037755997288546892337502305901869426722302675143041382431 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G018082P00AtanDown ^ 2)) * q11EdgeS004G018082P00AtanH2)) = q11EdgeS004G018082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G018082P00AtanDown ^ 2) 1 4 q11EdgeS004G018082P00AtanH2 q11EdgeS004G018082P00AtanH1 q11EdgeS004G018082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_cdeced4d5460ed87 : q11EdgeS004G018082P00AtanH0 = N3.frac (1786117003552527580606880630488423935921204561667329897411951475976599471968451954795192126233771040085383428265392509965193) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G018082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082P00AtanH0_exact : hsum (-q11EdgeS004G018082P00AtanDown ^ 2) 0 6 = q11EdgeS004G018082P00AtanH0 := by
  have hBridge1 : q11EdgeS004G018082P00AtanDown = N3.frac (-82933772275) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-82933772275 : Int) * (-82933772275 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6878010583761558675625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G018082P00AtanDown * q11EdgeS004G018082P00AtanDown) = N3.frac (6878010583761558675625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P00AtanDown ^ 2) = (q11EdgeS004G018082P00AtanDown * q11EdgeS004G018082P00AtanDown) := pow_two q11EdgeS004G018082P00AtanDown
  have hBridge8 : (q11EdgeS004G018082P00AtanDown ^ 2) = N3.frac (6878010583761558675625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G018082P00AtanDown ^ 2)) = N3.frac (-6878010583761558675625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6878010583761558675625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G018082P00AtanH0 = N3.frac (1786117003552527580606880630488423935921204561667329897411951475976599471968451954795192126233771040085383428265392509965193) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cdeced4d5460ed87
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G018082P00AtanH1 = N3.frac (491735498297296904556139272883132104387113037755997288546892337502305901869426722302675143041382431) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_840c7f5bc1b684e6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-6878010583761558675625 : Int) * (491735498297296904556139272883132104387113037755997288546892337502305901869426722302675143041382431 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-3382161961700072024671355709663292989281552763321996979695458106069330089218993083152103589364477099697469911721502944375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G018082P00AtanDown ^ 2)) * q11EdgeS004G018082P00AtanH1) = N3.frac (-3382161961700072024671355709663292989281552763321996979695458106069330089218993083152103589364477099697469911721502944375) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-3382161961700072024671355709663292989281552763321996979695458106069330089218993083152103589364477099697469911721502944375 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1786117003552527580606880630488423935921204561667329897411951475976599471968451954795192126233771040085383428265392509965193 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G018082P00AtanDown ^ 2)) * q11EdgeS004G018082P00AtanH1)) = N3.frac (1786117003552527580606880630488423935921204561667329897411951475976599471968451954795192126233771040085383428265392509965193) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1786117003552527580606880630488423935921204561667329897411951475976599471968451954795192126233771040085383428265392509965193 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1786117003552527580606880630488423935921204561667329897411951475976599471968451954795192126233771040085383428265392509965193 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G018082P00AtanDown ^ 2)) * q11EdgeS004G018082P00AtanH1)) = q11EdgeS004G018082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G018082P00AtanDown ^ 2) 0 5 q11EdgeS004G018082P00AtanH1 q11EdgeS004G018082P00AtanH0 q11EdgeS004G018082P00AtanH1_exact hBridge33
theorem q11EdgeS004G018082P00AtanP0_exact : (q11EdgeS004G018082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G018082P00AtanP0 := by
  have hBridge1 : q11EdgeS004G018082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G018082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e94fb3b9f90e5755 : q11EdgeS004G018082P00AtanP1 = N3.frac (6878010583761558675625) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G018082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082P00AtanP1_exact : (q11EdgeS004G018082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G018082P00AtanP1 := by
  have hBridge1 : q11EdgeS004G018082P00AtanP1 = N3.frac (6878010583761558675625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e94fb3b9f90e5755
  have hBridge2 : q11EdgeS004G018082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G018082P00AtanDown = N3.frac (-82933772275) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-82933772275 : Int) * (-82933772275 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6878010583761558675625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G018082P00AtanDown * q11EdgeS004G018082P00AtanDown) = N3.frac (6878010583761558675625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082P00AtanDown ^ 2) = (q11EdgeS004G018082P00AtanDown * q11EdgeS004G018082P00AtanDown) := pow_two q11EdgeS004G018082P00AtanDown
  have hBridge10 : (q11EdgeS004G018082P00AtanDown ^ 2) = N3.frac (6878010583761558675625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (6878010583761558675625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6878010583761558675625 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G018082P00AtanP0 * (q11EdgeS004G018082P00AtanDown ^ 2)) = N3.frac (6878010583761558675625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6878010583761558675625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (6878010583761558675625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G018082P00AtanP0 * (q11EdgeS004G018082P00AtanDown ^ 2)) = q11EdgeS004G018082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082P00AtanDown ^ 2) 0 q11EdgeS004G018082P00AtanP0 q11EdgeS004G018082P00AtanP1 q11EdgeS004G018082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b61b95156acf5d1f : q11EdgeS004G018082P00AtanP2 = N3.frac (47307029590336017150628399895169703969140625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G018082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082P00AtanP2_exact : (q11EdgeS004G018082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G018082P00AtanP2 := by
  have hBridge1 : q11EdgeS004G018082P00AtanP2 = N3.frac (47307029590336017150628399895169703969140625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b61b95156acf5d1f
  have hBridge2 : q11EdgeS004G018082P00AtanP1 = N3.frac (6878010583761558675625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e94fb3b9f90e5755
  have hBridge3 : q11EdgeS004G018082P00AtanDown = N3.frac (-82933772275) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-82933772275 : Int) * (-82933772275 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6878010583761558675625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G018082P00AtanDown * q11EdgeS004G018082P00AtanDown) = N3.frac (6878010583761558675625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082P00AtanDown ^ 2) = (q11EdgeS004G018082P00AtanDown * q11EdgeS004G018082P00AtanDown) := pow_two q11EdgeS004G018082P00AtanDown
  have hBridge10 : (q11EdgeS004G018082P00AtanDown ^ 2) = N3.frac (6878010583761558675625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6878010583761558675625 : Int) * (6878010583761558675625 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (47307029590336017150628399895169703969140625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G018082P00AtanP1 * (q11EdgeS004G018082P00AtanDown ^ 2)) = N3.frac (47307029590336017150628399895169703969140625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (47307029590336017150628399895169703969140625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (47307029590336017150628399895169703969140625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G018082P00AtanP1 * (q11EdgeS004G018082P00AtanDown ^ 2)) = q11EdgeS004G018082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082P00AtanDown ^ 2) 1 q11EdgeS004G018082P00AtanP1 q11EdgeS004G018082P00AtanP2 q11EdgeS004G018082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_4fc996afab0f33c4 : q11EdgeS004G018082P00AtanP3 = N3.frac (325378250208652359290660623099303164841404652754596415244384765625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G018082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082P00AtanP3_exact : (q11EdgeS004G018082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G018082P00AtanP3 := by
  have hBridge1 : q11EdgeS004G018082P00AtanP3 = N3.frac (325378250208652359290660623099303164841404652754596415244384765625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4fc996afab0f33c4
  have hBridge2 : q11EdgeS004G018082P00AtanP2 = N3.frac (47307029590336017150628399895169703969140625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b61b95156acf5d1f
  have hBridge3 : q11EdgeS004G018082P00AtanDown = N3.frac (-82933772275) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-82933772275 : Int) * (-82933772275 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6878010583761558675625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G018082P00AtanDown * q11EdgeS004G018082P00AtanDown) = N3.frac (6878010583761558675625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082P00AtanDown ^ 2) = (q11EdgeS004G018082P00AtanDown * q11EdgeS004G018082P00AtanDown) := pow_two q11EdgeS004G018082P00AtanDown
  have hBridge10 : (q11EdgeS004G018082P00AtanDown ^ 2) = N3.frac (6878010583761558675625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (47307029590336017150628399895169703969140625 : Int) * (6878010583761558675625 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (325378250208652359290660623099303164841404652754596415244384765625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G018082P00AtanP2 * (q11EdgeS004G018082P00AtanDown ^ 2)) = N3.frac (325378250208652359290660623099303164841404652754596415244384765625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (325378250208652359290660623099303164841404652754596415244384765625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (325378250208652359290660623099303164841404652754596415244384765625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G018082P00AtanP2 * (q11EdgeS004G018082P00AtanDown ^ 2)) = q11EdgeS004G018082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082P00AtanDown ^ 2) 2 q11EdgeS004G018082P00AtanP2 q11EdgeS004G018082P00AtanP3 q11EdgeS004G018082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_0c1bb663c78b23a5 : q11EdgeS004G018082P00AtanP4 = N3.frac (2237955048660927514675163309395808596263417319308545436461244403417610832202301025390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G018082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082P00AtanP4_exact : (q11EdgeS004G018082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G018082P00AtanP4 := by
  have hBridge1 : q11EdgeS004G018082P00AtanP4 = N3.frac (2237955048660927514675163309395808596263417319308545436461244403417610832202301025390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0c1bb663c78b23a5
  have hBridge2 : q11EdgeS004G018082P00AtanP3 = N3.frac (325378250208652359290660623099303164841404652754596415244384765625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4fc996afab0f33c4
  have hBridge3 : q11EdgeS004G018082P00AtanDown = N3.frac (-82933772275) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-82933772275 : Int) * (-82933772275 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6878010583761558675625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G018082P00AtanDown * q11EdgeS004G018082P00AtanDown) = N3.frac (6878010583761558675625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082P00AtanDown ^ 2) = (q11EdgeS004G018082P00AtanDown * q11EdgeS004G018082P00AtanDown) := pow_two q11EdgeS004G018082P00AtanDown
  have hBridge10 : (q11EdgeS004G018082P00AtanDown ^ 2) = N3.frac (6878010583761558675625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (325378250208652359290660623099303164841404652754596415244384765625 : Int) * (6878010583761558675625 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (2237955048660927514675163309395808596263417319308545436461244403417610832202301025390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G018082P00AtanP3 * (q11EdgeS004G018082P00AtanDown ^ 2)) = N3.frac (2237955048660927514675163309395808596263417319308545436461244403417610832202301025390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2237955048660927514675163309395808596263417319308545436461244403417610832202301025390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (2237955048660927514675163309395808596263417319308545436461244403417610832202301025390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G018082P00AtanP3 * (q11EdgeS004G018082P00AtanDown ^ 2)) = q11EdgeS004G018082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082P00AtanDown ^ 2) 3 q11EdgeS004G018082P00AtanP3 q11EdgeS004G018082P00AtanP4 q11EdgeS004G018082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_3dc676db23bac70e : q11EdgeS004G018082P00AtanP5 = N3.frac (15392678510672473507498159437037814982926222691446024171646096679392411546969022578762108929958438873291015625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G018082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082P00AtanP5_exact : (q11EdgeS004G018082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G018082P00AtanP5 := by
  have hBridge1 : q11EdgeS004G018082P00AtanP5 = N3.frac (15392678510672473507498159437037814982926222691446024171646096679392411546969022578762108929958438873291015625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3dc676db23bac70e
  have hBridge2 : q11EdgeS004G018082P00AtanP4 = N3.frac (2237955048660927514675163309395808596263417319308545436461244403417610832202301025390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0c1bb663c78b23a5
  have hBridge3 : q11EdgeS004G018082P00AtanDown = N3.frac (-82933772275) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-82933772275 : Int) * (-82933772275 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6878010583761558675625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G018082P00AtanDown * q11EdgeS004G018082P00AtanDown) = N3.frac (6878010583761558675625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082P00AtanDown ^ 2) = (q11EdgeS004G018082P00AtanDown * q11EdgeS004G018082P00AtanDown) := pow_two q11EdgeS004G018082P00AtanDown
  have hBridge10 : (q11EdgeS004G018082P00AtanDown ^ 2) = N3.frac (6878010583761558675625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2237955048660927514675163309395808596263417319308545436461244403417610832202301025390625 : Int) * (6878010583761558675625 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (15392678510672473507498159437037814982926222691446024171646096679392411546969022578762108929958438873291015625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G018082P00AtanP4 * (q11EdgeS004G018082P00AtanDown ^ 2)) = N3.frac (15392678510672473507498159437037814982926222691446024171646096679392411546969022578762108929958438873291015625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15392678510672473507498159437037814982926222691446024171646096679392411546969022578762108929958438873291015625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (15392678510672473507498159437037814982926222691446024171646096679392411546969022578762108929958438873291015625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G018082P00AtanP4 * (q11EdgeS004G018082P00AtanDown ^ 2)) = q11EdgeS004G018082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082P00AtanDown ^ 2) 4 q11EdgeS004G018082P00AtanP4 q11EdgeS004G018082P00AtanP5 q11EdgeS004G018082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_419ec5d584d52d1a : q11EdgeS004G018082P00AtanP6 = N3.frac (105871005708844379092268596813480610431758137931421573965837118675832703693303134037276422577635742249285336102204382419586181640625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G018082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082P00AtanP6_exact : (q11EdgeS004G018082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G018082P00AtanP6 := by
  have hBridge1 : q11EdgeS004G018082P00AtanP6 = N3.frac (105871005708844379092268596813480610431758137931421573965837118675832703693303134037276422577635742249285336102204382419586181640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_419ec5d584d52d1a
  have hBridge2 : q11EdgeS004G018082P00AtanP5 = N3.frac (15392678510672473507498159437037814982926222691446024171646096679392411546969022578762108929958438873291015625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3dc676db23bac70e
  have hBridge3 : q11EdgeS004G018082P00AtanDown = N3.frac (-82933772275) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-82933772275 : Int) * (-82933772275 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6878010583761558675625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G018082P00AtanDown * q11EdgeS004G018082P00AtanDown) = N3.frac (6878010583761558675625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082P00AtanDown ^ 2) = (q11EdgeS004G018082P00AtanDown * q11EdgeS004G018082P00AtanDown) := pow_two q11EdgeS004G018082P00AtanDown
  have hBridge10 : (q11EdgeS004G018082P00AtanDown ^ 2) = N3.frac (6878010583761558675625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15392678510672473507498159437037814982926222691446024171646096679392411546969022578762108929958438873291015625 : Int) * (6878010583761558675625 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (105871005708844379092268596813480610431758137931421573965837118675832703693303134037276422577635742249285336102204382419586181640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G018082P00AtanP5 * (q11EdgeS004G018082P00AtanDown ^ 2)) = N3.frac (105871005708844379092268596813480610431758137931421573965837118675832703693303134037276422577635742249285336102204382419586181640625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (105871005708844379092268596813480610431758137931421573965837118675832703693303134037276422577635742249285336102204382419586181640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (105871005708844379092268596813480610431758137931421573965837118675832703693303134037276422577635742249285336102204382419586181640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G018082P00AtanP5 * (q11EdgeS004G018082P00AtanDown ^ 2)) = q11EdgeS004G018082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082P00AtanDown ^ 2) 5 q11EdgeS004G018082P00AtanP5 q11EdgeS004G018082P00AtanP6 q11EdgeS004G018082P00AtanP5_exact hBridge19
def q11EdgeS004G018082P00AtanSeries : QI := ⟨((-2328007259303668906951894321373177970364452588283320806066037280317492855491592959839699506296363912033751879758083016031081752061344602221115654861873524242975 : Rat) / (9009 * 2 ^ 520)), ((-2328007259275532904791414663581442134883866482528480079268257586796256835983665200773306418061064817631363766078642469691293725078312860546412289053369956828641 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS004G018082P00AtanShifted : QI := ⟨((5726398062021774763533066043087072335654274304709222162707413198484459121018377115982946023360721727864380269554886137959890973387113714232892758911243520029885421838411632213 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1145279612407038210972242227291482361774802660424600366545786558996087260559699699903122099522390187179891108955227722394709065708010384295527562803237959056291772068949314031 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS004G018082P00AtanPositive : QI := ⟨((3486994983285061175022351498281597329611083902361784945031769906338436170277240630618599090017587283117444256244342896487336777383936034785893191592485029772405211877479888401 : Rat) / (859165191650390625 * 2 ^ 520)), ((17434974916438722166513627524744666976542530574169503997086168448670162959887461966463605097768689906284655007097377132829769087415881352873516108727926127878643089656366100907 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G018082P00AtanValue : QI := ⟨((325024978985 : Rat) / 274877906944), ((650049957971 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_60ab6b837b88bf82 : q11EdgeS004G018082P00AtanSeries.lo = N3.frac (-2328007259303668906951894321373177970364452588283320806066037280317492855491592959839699506296363912033751879758083016031081752061344602221115654861873524242975) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G018082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_314c7a99369f9743 : q11EdgeS004G018082P00AtanSeries.hi = N3.frac (-2328007259275532904791414663581442134883866482528480079268257586796256835983665200773306418061064817631363766078642469691293725078312860546412289053369956828641) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G018082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082P00AtanSeries_exact : atser q11EdgeS004G018082P00AtanRatio = q11EdgeS004G018082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G018082P00AtanRatio q11EdgeS004G018082P00AtanDown q11EdgeS004G018082P00AtanUp q11EdgeS004G018082P00AtanH0 q11EdgeS004G018082P00AtanP6 q11EdgeS004G018082P00AtanSeries
    q11EdgeS004G018082P00AtanDown_exact q11EdgeS004G018082P00AtanUp_exact q11EdgeS004G018082P00AtanH0_exact q11EdgeS004G018082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G018082P00AtanDown = N3.frac (-82933772275) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G018082P00AtanUp = N3.frac (-41466886137) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G018082P00AtanH0 = N3.frac (1786117003552527580606880630488423935921204561667329897411951475976599471968451954795192126233771040085383428265392509965193) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cdeced4d5460ed87
  have hBridge7 : q11EdgeS004G018082P00AtanP6 = N3.frac (105871005708844379092268596813480610431758137931421573965837118675832703693303134037276422577635742249285336102204382419586181640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_419ec5d584d52d1a
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-82933772275 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82933772274 rfl
  have hBridge11 : q11EdgeS004G018082P00AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (-82933772275 : Int) * (1786117003552527580606880630488423935921204561667329897411951475976599471968451954795192126233771040085383428265392509965193 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (-148129420829130688370707744507035372725348371461009532019261895571993433837116840403263058061944620852931085795820860684943984438424075 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G018082P00AtanDown * q11EdgeS004G018082P00AtanH0) = N3.frac (-148129420829130688370707744507035372725348371461009532019261895571993433837116840403263058061944620852931085795820860684943984438424075) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G018082P00AtanDown) = N3.frac (82933772275) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-82933772275) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (82933772275 : Int) * (105871005708844379092268596813480610431758137931421573965837118675832703693303134037276422577635742249285336102204382419586181640625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (8780281877982524689051975021262991595675418839082556382304804230003658994097953560791284191280311155602826345797054377092973887920379638671875 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G018082P00AtanDown) * q11EdgeS004G018082P00AtanP6) = N3.frac (8780281877982524689051975021262991595675418839082556382304804230003658994097953560791284191280311155602826345797054377092973887920379638671875) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (8780281877982524689051975021262991595675418839082556382304804230003658994097953560791284191280311155602826345797054377092973887920379638671875 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (8780281877982524689051975021262991595675418839082556382304804230003658994097953560791284191280311155602826345797054377092973887920379638671875 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G018082P00AtanDown) * q11EdgeS004G018082P00AtanP6) / (13 : Rat)) = N3.frac (8780281877982524689051975021262991595675418839082556382304804230003658994097953560791284191280311155602826345797054377092973887920379638671875) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt33 : ((-148129420829130688370707744507035372725348371461009532019261895571993433837116840403263058061944620852931085795820860684943984438424075 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (8780281877982524689051975021262991595675418839082556382304804230003658994097953560791284191280311155602826345797054377092973887920379638671875 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-2328007259303668906951894321373177970364452588283320806066037280317492855491592959839699506296363912033751879758083016031081752061344602221115654861873524242975 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G018082P00AtanDown * q11EdgeS004G018082P00AtanH0) - (((-q11EdgeS004G018082P00AtanDown) * q11EdgeS004G018082P00AtanP6) / (13 : Rat))) = N3.frac (-2328007259303668906951894321373177970364452588283320806066037280317492855491592959839699506296363912033751879758083016031081752061344602221115654861873524242975) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt38 : ((-148129420829130688370707744507035372725348371461009532019261895571993433837116840403263058061944620852931085795820860684943984438424075 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (8780281877982524689051975021262991595675418839082556382304804230003658994097953560791284191280311155602826345797054377092973887920379638671875 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-2328007259303656737481211437593958944327073117776969199935526311894346981032930174768333686532728655313862765246821350513766477343977951359306997215694325024225 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G018082P00AtanDown * q11EdgeS004G018082P00AtanH0) + (((-q11EdgeS004G018082P00AtanDown) * q11EdgeS004G018082P00AtanP6) / (13 : Rat))) = N3.frac (-2328007259303656737481211437593958944327073117776969199935526311894346981032930174768333686532728655313862765246821350513766477343977951359306997215694325024225) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-41466886137 : Int) * 1099511627776 - (-82933772275 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G018082P00AtanUp - q11EdgeS004G018082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt48 : ((-2328007259303656737481211437593958944327073117776969199935526311894346981032930174768333686532728655313862765246821350513766477343977951359306997215694325024225 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-2328007259275532904791414663581442134883866482528480079268257586796256835983665200773306418061064817631363766078642469691293725078312860546412289053369956828641 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G018082P00AtanDown * q11EdgeS004G018082P00AtanH0) + (((-q11EdgeS004G018082P00AtanDown) * q11EdgeS004G018082P00AtanP6) / (13 : Rat))) + (q11EdgeS004G018082P00AtanUp - q11EdgeS004G018082P00AtanDown)) = N3.frac (-2328007259275532904791414663581442134883866482528480079268257586796256835983665200773306418061064817631363766078642469691293725078312860546412289053369956828641) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G018082P00AtanSeries.lo = N3.frac (-2328007259303668906951894321373177970364452588283320806066037280317492855491592959839699506296363912033751879758083016031081752061344602221115654861873524242975) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_60ab6b837b88bf82
  have hBridge53 : q11EdgeS004G018082P00AtanSeries.hi = N3.frac (-2328007259275532904791414663581442134883866482528480079268257586796256835983665200773306418061064817631363766078642469691293725078312860546412289053369956828641) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_314c7a99369f9743
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt56 : (-2328007259303668906951894321373177970364452588283320806066037280317492855491592959839699506296363912033751879758083016031081752061344602221115654861873524242975 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (-2328007259303668906951894321373177970364452588283320806066037280317492855491592959839699506296363912033751879758083016031081752061344602221115654861873524242975 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G018082P00AtanDown * q11EdgeS004G018082P00AtanH0) - (((-q11EdgeS004G018082P00AtanDown) * q11EdgeS004G018082P00AtanP6) / (13 : Rat))) = q11EdgeS004G018082P00AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt60 : (-2328007259275532904791414663581442134883866482528480079268257586796256835983665200773306418061064817631363766078642469691293725078312860546412289053369956828641 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (-2328007259275532904791414663581442134883866482528480079268257586796256835983665200773306418061064817631363766078642469691293725078312860546412289053369956828641 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G018082P00AtanDown * q11EdgeS004G018082P00AtanH0) + (((-q11EdgeS004G018082P00AtanDown) * q11EdgeS004G018082P00AtanP6) / (13 : Rat))) + (q11EdgeS004G018082P00AtanUp - q11EdgeS004G018082P00AtanDown)) = q11EdgeS004G018082P00AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_ec407653f7c4ad62 : q11EdgeS004G018082P00AtanShifted.lo = N3.frac (5726398062021774763533066043087072335654274304709222162707413198484459121018377115982946023360721727864380269554886137959890973387113714232892758911243520029885421838411632213) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G018082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5b33e2065df62623 : q11EdgeS004G018082P00AtanShifted.hi = N3.frac (1145279612407038210972242227291482361774802660424600366545786558996087260559699699903122099522390187179891108955227722394709065708010384295527562803237959056291772068949314031) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G018082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082P00AtanShifted_exact : atanS q11EdgeS004G018082P00AtanReduced = q11EdgeS004G018082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G018082P00AtanReduced q11EdgeS004G018082P00AtanRatio q11EdgeS004G018082P00AtanIndex q11EdgeS004G018082P00AtanSeries q11EdgeS004G018082P00AtanShifted
    q11EdgeS004G018082P00AtanIndex_exact q11EdgeS004G018082P00AtanRatio_exact q11EdgeS004G018082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G018082P00AtanSeries.lo = N3.frac (-2328007259303668906951894321373177970364452588283320806066037280317492855491592959839699506296363912033751879758083016031081752061344602221115654861873524242975) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_60ab6b837b88bf82
  have hBridge9 : q11EdgeS004G018082P00AtanSeries.hi = N3.frac (-2328007259275532904791414663581442134883866482528480079268257586796256835983665200773306418061064817631363766078642469691293725078312860546412289053369956828641) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_314c7a99369f9743
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (-2328007259303668906951894321373177970364452588283320806066037280317492855491592959839699506296363912033751879758083016031081752061344602221115654861873524242975 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (5726398062021774763533066043087072335654274304709222162707413198484459121018377115982946023360721727864380269554886137959890973387113714232892758911243520029885421838411632213 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G018082P00AtanSeries.lo) = N3.frac (5726398062021774763533066043087072335654274304709222162707413198484459121018377115982946023360721727864380269554886137959890973387113714232892758911243520029885421838411632213) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (-2328007259275532904791414663581442134883866482528480079268257586796256835983665200773306418061064817631363766078642469691293725078312860546412289053369956828641 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (1145279612407038210972242227291482361774802660424600366545786558996087260559699699903122099522390187179891108955227722394709065708010384295527562803237959056291772068949314031 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G018082P00AtanSeries.hi) = N3.frac (1145279612407038210972242227291482361774802660424600366545786558996087260559699699903122099522390187179891108955227722394709065708010384295527562803237959056291772068949314031) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G018082P00AtanShifted.lo = N3.frac (5726398062021774763533066043087072335654274304709222162707413198484459121018377115982946023360721727864380269554886137959890973387113714232892758911243520029885421838411632213) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ec407653f7c4ad62
  have hBridge21 : q11EdgeS004G018082P00AtanShifted.hi = N3.frac (1145279612407038210972242227291482361774802660424600366545786558996087260559699699903122099522390187179891108955227722394709065708010384295527562803237959056291772068949314031) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5b33e2065df62623
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (5726398062021774763533066043087072335654274304709222162707413198484459121018377115982946023360721727864380269554886137959890973387113714232892758911243520029885421838411632213 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (5726398062021774763533066043087072335654274304709222162707413198484459121018377115982946023360721727864380269554886137959890973387113714232892758911243520029885421838411632213 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G018082P00AtanSeries.lo) = q11EdgeS004G018082P00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (1145279612407038210972242227291482361774802660424600366545786558996087260559699699903122099522390187179891108955227722394709065708010384295527562803237959056291772068949314031 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (1145279612407038210972242227291482361774802660424600366545786558996087260559699699903122099522390187179891108955227722394709065708010384295527562803237959056291772068949314031 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G018082P00AtanSeries.hi) = q11EdgeS004G018082P00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G018082P00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_a5afc739721895b5 : q11EdgeS004G018082P00AtanPositive.lo = N3.frac (3486994983285061175022351498281597329611083902361784945031769906338436170277240630618599090017587283117444256244342896487336777383936034785893191592485029772405211877479888401) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G018082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_276a5af6c366f743 : q11EdgeS004G018082P00AtanPositive.hi = N3.frac (17434974916438722166513627524744666976542530574169503997086168448670162959887461966463605097768689906284655007097377132829769087415881352873516108727926127878643089656366100907) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G018082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082P00AtanPositive_exact : atanP q11EdgeS004G018082P00AtanMagnitude = q11EdgeS004G018082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G018082P00AtanMagnitude q11EdgeS004G018082P00AtanReduced q11EdgeS004G018082P00AtanShifted q11EdgeS004G018082P00AtanPositive
    q11EdgeS004G018082P00AtanReduced_exact q11EdgeS004G018082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G018082P00AtanMagnitude = N3.frac (2625074929536930704679) (1074027970775000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1074027970775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1074027970774999999999 rfl
  have hInt7 : (1 : Int) * 1074027970775000000000 < (2625074929536930704679 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1551046958761930704678 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G018082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G018082P00AtanShifted.lo = N3.frac (5726398062021774763533066043087072335654274304709222162707413198484459121018377115982946023360721727864380269554886137959890973387113714232892758911243520029885421838411632213) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ec407653f7c4ad62
  have hBridge24 : q11EdgeS004G018082P00AtanShifted.hi = N3.frac (1145279612407038210972242227291482361774802660424600366545786558996087260559699699903122099522390187179891108955227722394709065708010384295527562803237959056291772068949314031) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5b33e2065df62623
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) - (1145279612407038210972242227291482361774802660424600366545786558996087260559699699903122099522390187179891108955227722394709065708010384295527562803237959056291772068949314031 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (3486994983285061175022351498281597329611083902361784945031769906338436170277240630618599090017587283117444256244342896487336777383936034785893191592485029772405211877479888401 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G018082P00AtanShifted.hi) = N3.frac (3486994983285061175022351498281597329611083902361784945031769906338436170277240630618599090017587283117444256244342896487336777383936034785893191592485029772405211877479888401) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (5726398062021774763533066043087072335654274304709222162707413198484459121018377115982946023360721727864380269554886137959890973387113714232892758911243520029885421838411632213 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (17434974916438722166513627524744666976542530574169503997086168448670162959887461966463605097768689906284655007097377132829769087415881352873516108727926127878643089656366100907 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G018082P00AtanShifted.lo) = N3.frac (17434974916438722166513627524744666976542530574169503997086168448670162959887461966463605097768689906284655007097377132829769087415881352873516108727926127878643089656366100907) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G018082P00AtanPositive.lo = N3.frac (3486994983285061175022351498281597329611083902361784945031769906338436170277240630618599090017587283117444256244342896487336777383936034785893191592485029772405211877479888401) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a5afc739721895b5
  have hBridge46 : q11EdgeS004G018082P00AtanPositive.hi = N3.frac (17434974916438722166513627524744666976542530574169503997086168448670162959887461966463605097768689906284655007097377132829769087415881352873516108727926127878643089656366100907) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_276a5af6c366f743
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (3486994983285061175022351498281597329611083902361784945031769906338436170277240630618599090017587283117444256244342896487336777383936034785893191592485029772405211877479888401 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (3486994983285061175022351498281597329611083902361784945031769906338436170277240630618599090017587283117444256244342896487336777383936034785893191592485029772405211877479888401 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G018082P00AtanShifted.hi) = q11EdgeS004G018082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (17434974916438722166513627524744666976542530574169503997086168448670162959887461966463605097768689906284655007097377132829769087415881352873516108727926127878643089656366100907 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (17434974916438722166513627524744666976542530574169503997086168448670162959887461966463605097768689906284655007097377132829769087415881352873516108727926127878643089656366100907 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G018082P00AtanShifted.lo) = q11EdgeS004G018082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G018082P00AtanValue_exact : atanI q11EdgeS004G018082P00AtanArgument = q11EdgeS004G018082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G018082P00AtanArgument q11EdgeS004G018082P00AtanMagnitude q11EdgeS004G018082P00AtanPositive q11EdgeS004G018082P00AtanValue
    q11EdgeS004G018082P00AtanMagnitude_exact q11EdgeS004G018082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G018082P00AtanArgument = N3.frac (2625074929536930704679) (1074027970775000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1074027970775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1074027970774999999999 rfl
  have hInt7 : (0 : Int) * 1074027970775000000000 ≤ (2625074929536930704679 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2625074929536930704679 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G018082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G018082P00AtanPositive.lo = N3.frac (3486994983285061175022351498281597329611083902361784945031769906338436170277240630618599090017587283117444256244342896487336777383936034785893191592485029772405211877479888401) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a5afc739721895b5
  have hBridge10 : q11EdgeS004G018082P00AtanPositive.hi = N3.frac (17434974916438722166513627524744666976542530574169503997086168448670162959887461966463605097768689906284655007097377132829769087415881352873516108727926127878643089656366100907) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_276a5af6c366f743
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1300099915940 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (3486994983285061175022351498281597329611083902361784945031769906338436170277240630618599090017587283117444256244342896487336777383936034785893191592485029772405211877479888401 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1651829872639814577296226315851252210967395256066719612458301613674698836259787368097414081473874931385912445048179684488486973109376288601978603027633222074081172486331826176 rfl
  have hInt13 : (3486994983285061175022351498281597329611083902361784945031769906338436170277240630618599090017587283117444256244342896487336777383936034785893191592485029772405211877479888401 : Int) * 1099511627776 < ((1300099915940 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1297167726013819633398656282020731865264577563213477456387195579843108100921183938396923944702532123791321368682339183483716853312811861999765067477635616325918827513668173823 rfl
  have hBridge14 : (rdn q11EdgeS004G018082P00AtanPositive.lo) = N3.frac (1300099915940) 1099511627776 := root129_rdn_cert (1300099915940 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1300099915942 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (17434974916438722166513627524744666976542530574169503997086168448670162959887461966463605097768689906284655007097377132829769087415881352873516108727926127878643089656366100907 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 8265529767918175157415491212918208285454272515023975888002532970808185129579287186970514019416768824473804872935819134814896898578778788355368565294032622205000089241839992831 rfl
  have hInt17 : (17434974916438722166513627524744666976542530574169503997086168448670162959887461966463605097768689906284655007097377132829769087415881352873516108727926127878643089656366100907 : Int) * 1099511627776 ≤ (1300099915942 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 6479458225349995896058921776441712095705591581377009456224952996780849556325569345501176111465266451412364195716775205046122233532161964653349787232311569794999910758160007168 rfl
  have hBridge18 : (rup q11EdgeS004G018082P00AtanPositive.hi) = N3.frac (1300099915942) 1099511627776 := root129_rup_cert (1300099915942 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G018082P00AtanValue.lo = N3.frac (325024978985) (274877906944) := rfl
  have hBridge20 : q11EdgeS004G018082P00AtanValue.hi = N3.frac (650049957971) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1300099915940 : Int) * 274877906944 = (325024978985 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G018082P00AtanPositive.lo) = q11EdgeS004G018082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1300099915942 : Int) * 549755813888 = (650049957971 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G018082P00AtanPositive.hi) = q11EdgeS004G018082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G018082P00 : EV := ⟨⟨((346980225517 : Rat) / 1099511627776), ((346980225521 : Rat) / 1099511627776)⟩, ⟨((1512141029623 : Rat) / 2199023255552), ((1512141029625 : Rat) / 2199023255552)⟩, ⟨((325024978985 : Rat) / 274877906944), ((650049957971 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G018082P00AtU_exact : edge q11EdgeS004G018082P00U q11EdgeS004G018082Y = q11EdgeS004G018082P00 := by
  refine q11Edge082_exact q11EdgeS004G018082P00U q11EdgeS004G018082Y q11EdgeS004G018082P00LogArgument q11EdgeS004G018082P00AtanArgument q11EdgeS004G018082P00LogValue q11EdgeS004G018082P00AtanValue q11EdgeS004G018082P00
    q11EdgeS004G018082P00LogArgument_exact q11EdgeS004G018082P00AtanArgument_exact q11EdgeS004G018082P00LogValue_exact q11EdgeS004G018082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G018082P00U = N3.frac (2625074929536930704679) (1425974688813266605000) := rfl
  have hBridge5 : q11EdgeS004G018082Y = N3.frac (214805594155000000) (285194937762653321) := rfl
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
  have hInt17 : 0 < (1425974688813266605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1425974688813266604999 rfl
  have hInt18 : (0 : Int) * 1425974688813266605000 ≤ (2625074929536930704679 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2625074929536930704679 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G018082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (285194937762653321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 285194937762653320 rfl
  have hInt22 : (0 : Int) * 285194937762653321 ≤ (214805594155000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 214805594155000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G018082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G018082P00LogValue.lo = N3.frac (1512141029623) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G018082P00LogValue.hi = N3.frac (1512141029625) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1512141029623 : Int) * (2199023255552 : Int) = (1512141029623 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082P00LogValue.lo) = N3.frac (1512141029623) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1512141029625 : Int) * (2199023255552 : Int) = (1512141029625 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082P00LogValue.hi) = N3.frac (1512141029625) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G018082P00AtanValue.lo = N3.frac (325024978985) (274877906944) := rfl
  have hBridge37 : q11EdgeS004G018082P00AtanValue.hi = N3.frac (650049957971) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1512141029623 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-686882225929 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082P00LogValue.lo) - (1 : Rat)) = N3.frac (-686882225929) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1425974688813266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (3135751502528899645134822440960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2625074929536930704679 : Int) * (-686882225929 : Int) * (3135751502528899645134822440960000 : Int) = (-1803117310830739791640538055421791 : Int) * 1425974688813266605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G018082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082P00LogValue.lo) - (1 : Rat))) = N3.frac (-1803117310830739791640538055421791) (3135751502528899645134822440960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (285194937762653321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1224902930675351423880790016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (214805594155000000 : Int) * (325024978985 : Int) * (1224902930675351423880790016 : Int) = (1090893495720145528635546875 : Int) * 285194937762653321 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS004G018082Y * q11EdgeS004G018082P00AtanValue.lo) = N3.frac (1090893495720145528635546875) (1224902930675351423880790016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (3135751502528899645134822440960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1224902930675351423880790016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (3135751502528899645134822440960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1803117310830739791640538055421791 : Int) * 1224902930675351423880790016 + (1090893495720145528635546875 : Int) * 3135751502528899645134822440960000) * (3135751502528899645134822440960000 : Int) = (989570038212832761666461944578209 : Int) * 3135751502528899645134822440960000 * 1224902930675351423880790016 := rfl
  have hBridge57 : ((q11EdgeS004G018082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G018082Y * q11EdgeS004G018082P00AtanValue.lo)) = N3.frac (989570038212832761666461944578209) (3135751502528899645134822440960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1512141029625 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-686882225927 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082P00LogValue.hi) - (1 : Rat)) = N3.frac (-686882225927) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1425974688813266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (3135751502528899645134822440960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2625074929536930704679 : Int) * (-686882225927 : Int) * (3135751502528899645134822440960000 : Int) = (-1803117310825489641781464194012433 : Int) * 1425974688813266605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G018082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082P00LogValue.hi) - (1 : Rat))) = N3.frac (-1803117310825489641781464194012433) (3135751502528899645134822440960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (285194937762653321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2449805861350702847761580032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (214805594155000000 : Int) * (650049957971 : Int) * (2449805861350702847761580032 : Int) = (2181786991443647394679765625 : Int) * 285194937762653321 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G018082Y * q11EdgeS004G018082P00AtanValue.hi) = N3.frac (2181786991443647394679765625) (2449805861350702847761580032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (3135751502528899645134822440960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2449805861350702847761580032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (3135751502528899645134822440960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1803117310825489641781464194012433 : Int) * 2449805861350702847761580032 + (2181786991443647394679765625 : Int) * 3135751502528899645134822440960000) * (3135751502528899645134822440960000 : Int) = (989570038222379023408635805987567 : Int) * 3135751502528899645134822440960000 * 2449805861350702847761580032 := rfl
  have hBridge77 : ((q11EdgeS004G018082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G018082Y * q11EdgeS004G018082P00AtanValue.hi)) = N3.frac (989570038222379023408635805987567) (3135751502528899645134822440960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (3135751502528899645134822440960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (346980225517 : Int) * 3135751502528899645134822440960000 ≤ (989570038212832761666461944578209 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1001077033211064635891657352413184 rfl
  have hInt80 : (989570038212832761666461944578209 : Int) * 1099511627776 < ((346980225517 : Int)+1) * 3135751502528899645134822440960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2134674469317835009243165088546815 rfl
  have hBridge81 : (rdn ((q11EdgeS004G018082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G018082Y * q11EdgeS004G018082P00AtanValue.lo))) = N3.frac (346980225517) 1099511627776 := root129_rdn_cert (346980225517 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (3135751502528899645134822440960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((346980225521 : Int)-1) * 3135751502528899645134822440960000 < (989570038222379023408635805987567 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2090048312937701687489834088660991 rfl
  have hInt84 : (989570038222379023408635805987567 : Int) * 1099511627776 ≤ (346980225521 : Int) * 3135751502528899645134822440960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1045703189591197957644988352299008 rfl
  have hBridge85 : (rup ((q11EdgeS004G018082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G018082Y * q11EdgeS004G018082P00AtanValue.hi))) = N3.frac (346980225521) 1099511627776 := root129_rup_cert (346980225521 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G018082P00.g.lo = N3.frac (346980225517) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (346980225517 : Int) * 1099511627776 = (346980225517 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G018082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G018082Y * q11EdgeS004G018082P00AtanValue.lo))) = q11EdgeS004G018082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G018082P00.g.hi = N3.frac (346980225521) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (346980225521 : Int) * 1099511627776 = (346980225521 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G018082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G018082Y * q11EdgeS004G018082P00AtanValue.hi))) = q11EdgeS004G018082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G018082P00.l.lo = N3.frac (1512141029623) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1512141029623 : Int) * 2199023255552 = (1512141029623 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082P00LogValue.lo) = q11EdgeS004G018082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G018082P00.l.hi = N3.frac (1512141029625) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1512141029625 : Int) * 2199023255552 = (1512141029625 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082P00LogValue.hi) = q11EdgeS004G018082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G018082P00.a.lo = N3.frac (325024978985) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (325024978985 : Int) * 274877906944 = (325024978985 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS004G018082P00AtanValue.lo = q11EdgeS004G018082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G018082P00.a.hi = N3.frac (650049957971) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (650049957971 : Int) * 549755813888 = (650049957971 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G018082P00AtanValue.hi = q11EdgeS004G018082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G018082P00_exact : edge (q11EdgeS004G018082X - pinnedEdge 0) q11EdgeS004G018082Y = q11EdgeS004G018082P00 := by
  rw [q11EdgeS004G018082P00U_exact]
  exact q11EdgeS004G018082P00AtU_exact

end Li2Lean.P0.Q11Data
end
