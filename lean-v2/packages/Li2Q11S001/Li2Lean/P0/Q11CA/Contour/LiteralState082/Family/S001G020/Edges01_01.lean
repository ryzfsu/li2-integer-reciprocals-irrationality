/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G020.Coordinates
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
def q11EdgeS001G020082P01U : Rat := ((5075668744496811148183 : Rat) / 2505390813981700022500)
def q11EdgeS001G020082P01LogArgument : Rat := ((25833088122865417889233857301262910784201489 : Rat) / 6276983130783885404950521519176500506250000)
def q11EdgeS001G020082P01AtanArgument : Rat := ((5075668744496811148183 : Rat) / 265847548425000000000)
theorem q11EdgeS001G020082P01U_exact : q11EdgeS001G020082X - pinnedEdge 1 = q11EdgeS001G020082P01U := by
  have hBridge1 : q11EdgeS001G020082X = N3.frac (12030380599479897313241) (5010781627963400045000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5010781627963400045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2505390813981700022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12030380599479897313241 : Int) * 32 - (12 : Int) * 5010781627963400045000) * (2505390813981700022500 : Int) = (5075668744496811148183 : Int) * 5010781627963400045000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G020082X - pinnedEdge 1) = N3.frac (5075668744496811148183) (2505390813981700022500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G020082P01U = N3.frac (5075668744496811148183) (2505390813981700022500) := rfl
  have hInt9 : (2505390813981700022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2505390813981700022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5075668744496811148183 : Int) * 2505390813981700022500 = (5075668744496811148183 : Int) * 2505390813981700022500 := rfl
  have hBridge12 : (q11EdgeS001G020082X - pinnedEdge 1) = q11EdgeS001G020082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G020082P01LogArgument_exact : q11EdgeS001G020082P01U ^ 2 + q11EdgeS001G020082Y ^ 2 = q11EdgeS001G020082P01LogArgument := by
  have hBridge1 : q11EdgeS001G020082P01U = N3.frac (5075668744496811148183) (2505390813981700022500) := rfl
  have hInt2 : (2505390813981700022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2505390813981700022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6276983130783885404950521519176500506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5075668744496811148183 : Int) * (5075668744496811148183 : Int) * (6276983130783885404950521519176500506250000 : Int) = (25762413203861835169253232301262910784201489 : Int) * 2505390813981700022500 * 2505390813981700022500 := rfl
  have hBridge6 : (q11EdgeS001G020082P01U * q11EdgeS001G020082P01U) = N3.frac (25762413203861835169253232301262910784201489) (6276983130783885404950521519176500506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P01U ^ 2) = (q11EdgeS001G020082P01U * q11EdgeS001G020082P01U) := pow_two q11EdgeS001G020082P01U
  have hBridge8 : (q11EdgeS001G020082P01U ^ 2) = N3.frac (25762413203861835169253232301262910784201489) (6276983130783885404950521519176500506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082Y = N3.frac (106339019370000000) (1002156325592680009) := rfl
  have hInt10 : (1002156325592680009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1002156325592680009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1004317300925421664792083443068240081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (106339019370000000 : Int) * (106339019370000000 : Int) * (1004317300925421664792083443068240081 : Int) = (11307987040573235196900000000000000 : Int) * 1002156325592680009 * 1002156325592680009 := rfl
  have hBridge14 : (q11EdgeS001G020082Y * q11EdgeS001G020082Y) = N3.frac (11307987040573235196900000000000000) (1004317300925421664792083443068240081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G020082Y ^ 2) = (q11EdgeS001G020082Y * q11EdgeS001G020082Y) := pow_two q11EdgeS001G020082Y
  have hBridge16 : (q11EdgeS001G020082Y ^ 2) = N3.frac (11307987040573235196900000000000000) (1004317300925421664792083443068240081) := hBridge15.trans hBridge14
  have hInt17 : (6276983130783885404950521519176500506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1004317300925421664792083443068240081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6276983130783885404950521519176500506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((25762413203861835169253232301262910784201489 : Int) * 1004317300925421664792083443068240081 + (11307987040573235196900000000000000 : Int) * 6276983130783885404950521519176500506250000) * (6276983130783885404950521519176500506250000 : Int) = (25833088122865417889233857301262910784201489 : Int) * 6276983130783885404950521519176500506250000 * 1004317300925421664792083443068240081 := rfl
  have hBridge21 : ((q11EdgeS001G020082P01U ^ 2) + (q11EdgeS001G020082Y ^ 2)) = N3.frac (25833088122865417889233857301262910784201489) (6276983130783885404950521519176500506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G020082P01LogArgument = N3.frac (25833088122865417889233857301262910784201489) (6276983130783885404950521519176500506250000) := rfl
  have hInt23 : (6276983130783885404950521519176500506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6276983130783885404950521519176500506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25833088122865417889233857301262910784201489 : Int) * 6276983130783885404950521519176500506250000 = (25833088122865417889233857301262910784201489 : Int) * 6276983130783885404950521519176500506250000 := rfl
  have hBridge26 : ((q11EdgeS001G020082P01U ^ 2) + (q11EdgeS001G020082Y ^ 2)) = q11EdgeS001G020082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G020082P01AtanArgument_exact : q11EdgeS001G020082P01U / q11EdgeS001G020082Y = q11EdgeS001G020082P01AtanArgument := by
  have hBridge1 : q11EdgeS001G020082P01U = N3.frac (5075668744496811148183) (2505390813981700022500) := rfl
  have hBridge2 : q11EdgeS001G020082Y = N3.frac (106339019370000000) (1002156325592680009) := rfl
  have hInt3 : (2505390813981700022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1002156325592680009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (265847548425000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (106339019370000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5075668744496811148183 : Int) * 1002156325592680009 * (265847548425000000000 : Int) = (5075668744496811148183 : Int) * 2505390813981700022500 * (106339019370000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G020082P01U / q11EdgeS001G020082Y) = N3.frac (5075668744496811148183) (265847548425000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G020082P01AtanArgument = N3.frac (5075668744496811148183) (265847548425000000000) := rfl
  have hInt10 : (265847548425000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (265847548425000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5075668744496811148183 : Int) * 265847548425000000000 = (5075668744496811148183 : Int) * 265847548425000000000 := rfl
  have hBridge13 : (q11EdgeS001G020082P01U / q11EdgeS001G020082Y) = q11EdgeS001G020082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G020082P01LogK : Int := 2
def q11EdgeS001G020082P01LogDown : Rat := ((1131267209925 : Rat) / 1099511627776)
def q11EdgeS001G020082P01LogUp : Rat := ((565633604963 : Rat) / 549755813888)
def q11EdgeS001G020082P01LogY : Rat := ((31755582149 : Rat) / 2230778837701)
theorem q11EdgeS001G020082P01LogK_exact : logRed q11EdgeS001G020082P01LogArgument = q11EdgeS001G020082P01LogK := by
  have hBridge1 : q11EdgeS001G020082P01LogArgument = N3.frac (25833088122865417889233857301262910784201489) (6276983130783885404950521519176500506250000) := rfl
  have hInt2 : (6276983130783885404950521519176500506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-568783656514928110544435523272986886530591 : Int) * 25833088122865417889233857301262910784201489 + (2340844003472859324070367914174578432549281 : Int) * 6276983130783885404950521519176500506250000 = 1 := rfl
  have hBridge4 : q11EdgeS001G020082P01LogArgument.num = (25833088122865417889233857301262910784201489 : Int) ∧ q11EdgeS001G020082P01LogArgument.den = (6276983130783885404950521519176500506250000 : Nat) := N3.canonical hInt2 (-568783656514928110544435523272986886530591) (2340844003472859324070367914174578432549281) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 25833088122865417889233857301262910784201489 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (25833088122865417889233857301262910784201489 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 25833088122865417889233857301262910784201489 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 6276983130783885404950521519176500506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6276983130783885404950521519176500506250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6276983130783885404950521519176500506250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (6276983130783885404950521519176500506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25107932523135541619802086076706002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (25833088122865417889233857301262910784201489 : Int) * 1 * (25107932523135541619802086076706002025000000 : Int) = (25833088122865417889233857301262910784201489 : Int) * 6276983130783885404950521519176500506250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G020082P01LogArgument / pow2z (2 : Int)) = N3.frac (25833088122865417889233857301262910784201489) (25107932523135541619802086076706002025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (25107932523135541619802086076706002025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25107932523135541619802086076706002024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (25833088122865417889233857301262910784201489 : Int) * 3 ≤ (4 : Int) * 25107932523135541619802086076706002025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22932465723945912811506772403035275747395533 rfl
  have hBridge42 : (q11EdgeS001G020082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (25107932523135541619802086076706002025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25107932523135541619802086076706002024999999 rfl
  have hInt45 : (2 : Int) * 25107932523135541619802086076706002025000000 ≤ (25833088122865417889233857301262910784201489 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27283399322325170428097399750376728302604467 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G020082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 142 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G020082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G020082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 25833088122865417889233857301262910784201489 : Int) - (Nat.log2 6276983130783885404950521519176500506250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G020082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS001G020082P01LogDown_exact : rdn (q11EdgeS001G020082P01LogArgument / pow2z q11EdgeS001G020082P01LogK) = q11EdgeS001G020082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G020082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G020082P01LogK]
  have hBridge8 : pow2z q11EdgeS001G020082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082P01LogArgument = N3.frac (25833088122865417889233857301262910784201489) (6276983130783885404950521519176500506250000) := rfl
  have hInt10 : (6276983130783885404950521519176500506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25107932523135541619802086076706002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25833088122865417889233857301262910784201489 : Int) * 1 * (25107932523135541619802086076706002025000000 : Int) = (25833088122865417889233857301262910784201489 : Int) * 6276983130783885404950521519176500506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G020082P01LogArgument / pow2z q11EdgeS001G020082P01LogK) = N3.frac (25833088122865417889233857301262910784201489) (25107932523135541619802086076706002025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25107932523135541619802086076706002025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1131267209925 : Int) * 25107932523135541619802086076706002025000000 ≤ (25833088122865417889233857301262910784201489 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19898227932767460152997011550093736627958464 rfl
  have hInt18 : (25833088122865417889233857301262910784201489 : Int) * 1099511627776 < ((1131267209925 : Int)+1) * 25107932523135541619802086076706002025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5209704590368081466805074526612265397041535 rfl
  have hBridge19 : (rdn (q11EdgeS001G020082P01LogArgument / pow2z q11EdgeS001G020082P01LogK)) = N3.frac (1131267209925) 1099511627776 := root129_rdn_cert (1131267209925 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G020082P01LogDown = N3.frac (1131267209925) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1131267209925 : Int) * 1099511627776 = (1131267209925 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G020082P01LogArgument / pow2z q11EdgeS001G020082P01LogK)) = q11EdgeS001G020082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G020082P01LogUp_exact : rup (q11EdgeS001G020082P01LogArgument / pow2z q11EdgeS001G020082P01LogK) = q11EdgeS001G020082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G020082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G020082P01LogK]
  have hBridge8 : pow2z q11EdgeS001G020082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082P01LogArgument = N3.frac (25833088122865417889233857301262910784201489) (6276983130783885404950521519176500506250000) := rfl
  have hInt10 : (6276983130783885404950521519176500506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25107932523135541619802086076706002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25833088122865417889233857301262910784201489 : Int) * 1 * (25107932523135541619802086076706002025000000 : Int) = (25833088122865417889233857301262910784201489 : Int) * 6276983130783885404950521519176500506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G020082P01LogArgument / pow2z q11EdgeS001G020082P01LogK) = N3.frac (25833088122865417889233857301262910784201489) (25107932523135541619802086076706002025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25107932523135541619802086076706002025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1131267209926 : Int)-1) * 25107932523135541619802086076706002025000000 < (25833088122865417889233857301262910784201489 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19898227932767460152997011550093736627958463 rfl
  have hInt18 : (25833088122865417889233857301262910784201489 : Int) * 1099511627776 ≤ (1131267209926 : Int) * 25107932523135541619802086076706002025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5209704590368081466805074526612265397041536 rfl
  have hBridge19 : (rup (q11EdgeS001G020082P01LogArgument / pow2z q11EdgeS001G020082P01LogK)) = N3.frac (1131267209926) 1099511627776 := root129_rup_cert (1131267209926 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G020082P01LogUp = N3.frac (565633604963) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1131267209926 : Int) * 549755813888 = (565633604963 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G020082P01LogArgument / pow2z q11EdgeS001G020082P01LogK)) = q11EdgeS001G020082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G020082P01LogY_exact : logCoordinate q11EdgeS001G020082P01LogDown = q11EdgeS001G020082P01LogY := by
  have hBridge1 : q11EdgeS001G020082P01LogDown = N3.frac (1131267209925) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1131267209925 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (31755582149 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G020082P01LogDown - (1 : Rat)) = N3.frac (31755582149) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1131267209925 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2230778837701 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G020082P01LogDown + (1 : Rat)) = N3.frac (2230778837701) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2230778837701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2230778837701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31755582149 : Int) * 1099511627776 * (2230778837701 : Int) = (31755582149 : Int) * 1099511627776 * (2230778837701 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G020082P01LogDown - (1 : Rat)) / (q11EdgeS001G020082P01LogDown + (1 : Rat))) = N3.frac (31755582149) (2230778837701) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G020082P01LogDown = ((q11EdgeS001G020082P01LogDown - (1 : Rat)) / (q11EdgeS001G020082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G020082P01LogDown = N3.frac (31755582149) (2230778837701) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G020082P01LogY = N3.frac (31755582149) (2230778837701) := rfl
  have hInt23 : (2230778837701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2230778837701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (31755582149 : Int) * 2230778837701 = (31755582149 : Int) * 2230778837701 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G020082P01LogDown = q11EdgeS001G020082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G020082P01LogH0 : Rat := ((10575422715966312185667555418318502504738427363701469006573436910794329002694476572137922803296486124840579549557878730503607308 : Rat) / 10574708339602590618244703250584493861796940351440283771598783679130987940702798049493773833070356577658663108124421673769558465)
def q11EdgeS001G020082P01LogH1 : Rat := ((708413647733283753951260794820583409262762217169277701194449811914601451822106308663672964461832506243 : Rat) / 2124982540760682845593311532745575717492228959872715478793530450961206187112781657264029032355656847465)
def q11EdgeS001G020082P01LogH2 : Rat := ((85415206796988806582883381504882550878789575316424469954923614757546552955488 : Rat) / 427014216706749056983201461838214164512611095104871987609183533360929983536465)
def q11EdgeS001G020082P01LogH3 : Rat := ((2452052210177231604372258177811779165274577228019839 : Rat) / 17161660180455463219614500363976883845259140797925093)
def q11EdgeS001G020082P01LogH4 : Rat := ((54749192203059466475743220 : Rat) / 492661048050727825397574699)
def q11EdgeS001G020082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G020082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G020082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G020082P01LogP1 : Rat := ((1008416997621887458201 : Rat) / 4976374222734624498965401)
def q11EdgeS001G020082P01LogP2 : Rat := ((1016904841092741775528774895461700522156401 : Rat) / 24764300404697638123541847567066210454919395090801)
def q11EdgeS001G020082P01LogP3 : Rat := ((1025464126721905226634632265264114491540466288816715701272094601 : Rat) / 123236426177993955839307781194289802168141730188996244620254987982952376201)
def q11EdgeS001G020082P01LogP4 : Rat := ((1034095455837854402004894088916774052186861864031437228166109596865283330707105272801 : Rat) / 613270574534107603345833054183427335495592773412039099218912107059511165111913898200296979034821601)
def q11EdgeS001G020082P01LogP5 : Rat := ((1042799434830446249561213797308846695952458824527522693330483421424876411711160833713987188709738589691001 : Rat) / 3051863878673186325611746969865654794169391154816820713304122273919477039163866680950584078808183716496006669011377106427001)
def q11EdgeS001G020082P01LogP6 : Rat := ((1051576675193519701092577350703330426630480468512846071379211382914199282414390736667490717596642412678991442662096073893349201 : Rat) / 15187216737124153966158090852074022233427757961328493037701158118987264721669177844609604018942746978768512974896455843460374698536102653192231192401)
theorem q11EdgeS001G020082P01LogH6_exact : hsum (q11EdgeS001G020082P01LogY ^ 2) 6 0 = q11EdgeS001G020082P01LogH6 := by
  have hBridge1 : q11EdgeS001G020082P01LogY = N3.frac (31755582149) (2230778837701) := rfl
  have hInt2 : (2230778837701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2230778837701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4976374222734624498965401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (31755582149 : Int) * (31755582149 : Int) * (4976374222734624498965401 : Int) = (1008416997621887458201 : Int) * 2230778837701 * 2230778837701 := rfl
  have hBridge6 : (q11EdgeS001G020082P01LogY * q11EdgeS001G020082P01LogY) = N3.frac (1008416997621887458201) (4976374222734624498965401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P01LogY ^ 2) = (q11EdgeS001G020082P01LogY * q11EdgeS001G020082P01LogY) := pow_two q11EdgeS001G020082P01LogY
  have hBridge8 : (q11EdgeS001G020082P01LogY ^ 2) = N3.frac (1008416997621887458201) (4976374222734624498965401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G020082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G020082P01LogH5_exact : hsum (q11EdgeS001G020082P01LogY ^ 2) 5 1 = q11EdgeS001G020082P01LogH5 := by
  have hBridge1 : q11EdgeS001G020082P01LogY = N3.frac (31755582149) (2230778837701) := rfl
  have hInt2 : (2230778837701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2230778837701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4976374222734624498965401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (31755582149 : Int) * (31755582149 : Int) * (4976374222734624498965401 : Int) = (1008416997621887458201 : Int) * 2230778837701 * 2230778837701 := rfl
  have hBridge6 : (q11EdgeS001G020082P01LogY * q11EdgeS001G020082P01LogY) = N3.frac (1008416997621887458201) (4976374222734624498965401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P01LogY ^ 2) = (q11EdgeS001G020082P01LogY * q11EdgeS001G020082P01LogY) := pow_two q11EdgeS001G020082P01LogY
  have hBridge8 : (q11EdgeS001G020082P01LogY ^ 2) = N3.frac (1008416997621887458201) (4976374222734624498965401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G020082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4976374222734624498965401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1008416997621887458201 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4976374222734624498965401 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G020082P01LogY ^ 2) * q11EdgeS001G020082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G020082P01LogY ^ 2) * q11EdgeS001G020082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G020082P01LogY ^ 2) * q11EdgeS001G020082P01LogH6)) = q11EdgeS001G020082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G020082P01LogY ^ 2) 5 0 q11EdgeS001G020082P01LogH6 q11EdgeS001G020082P01LogH5 q11EdgeS001G020082P01LogH6_exact hBridge32
theorem q11EdgeS001G020082P01LogH4_exact : hsum (q11EdgeS001G020082P01LogY ^ 2) 4 2 = q11EdgeS001G020082P01LogH4 := by
  have hBridge1 : q11EdgeS001G020082P01LogY = N3.frac (31755582149) (2230778837701) := rfl
  have hInt2 : (2230778837701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2230778837701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4976374222734624498965401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (31755582149 : Int) * (31755582149 : Int) * (4976374222734624498965401 : Int) = (1008416997621887458201 : Int) * 2230778837701 * 2230778837701 := rfl
  have hBridge6 : (q11EdgeS001G020082P01LogY * q11EdgeS001G020082P01LogY) = N3.frac (1008416997621887458201) (4976374222734624498965401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P01LogY ^ 2) = (q11EdgeS001G020082P01LogY * q11EdgeS001G020082P01LogY) := pow_two q11EdgeS001G020082P01LogY
  have hBridge8 : (q11EdgeS001G020082P01LogY ^ 2) = N3.frac (1008416997621887458201) (4976374222734624498965401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082P01LogH4 = N3.frac (54749192203059466475743220) (492661048050727825397574699) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G020082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4976374222734624498965401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54740116450080869488619411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1008416997621887458201 : Int) * (1 : Int) * (54740116450080869488619411 : Int) = (1008416997621887458201 : Int) * 4976374222734624498965401 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G020082P01LogY ^ 2) * q11EdgeS001G020082P01LogH5) = N3.frac (1008416997621887458201) (54740116450080869488619411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54740116450080869488619411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (492661048050727825397574699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 54740116450080869488619411 + (1008416997621887458201 : Int) * 9) * (492661048050727825397574699 : Int) = (54749192203059466475743220 : Int) * 9 * 54740116450080869488619411 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G020082P01LogY ^ 2) * q11EdgeS001G020082P01LogH5)) = N3.frac (54749192203059466475743220) (492661048050727825397574699) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (492661048050727825397574699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (492661048050727825397574699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (54749192203059466475743220 : Int) * 492661048050727825397574699 = (54749192203059466475743220 : Int) * 492661048050727825397574699 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G020082P01LogY ^ 2) * q11EdgeS001G020082P01LogH5)) = q11EdgeS001G020082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G020082P01LogY ^ 2) 4 1 q11EdgeS001G020082P01LogH5 q11EdgeS001G020082P01LogH4 q11EdgeS001G020082P01LogH5_exact hBridge32
theorem q11EdgeS001G020082P01LogH3_exact : hsum (q11EdgeS001G020082P01LogY ^ 2) 3 3 = q11EdgeS001G020082P01LogH3 := by
  have hBridge1 : q11EdgeS001G020082P01LogY = N3.frac (31755582149) (2230778837701) := rfl
  have hInt2 : (2230778837701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2230778837701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4976374222734624498965401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (31755582149 : Int) * (31755582149 : Int) * (4976374222734624498965401 : Int) = (1008416997621887458201 : Int) * 2230778837701 * 2230778837701 := rfl
  have hBridge6 : (q11EdgeS001G020082P01LogY * q11EdgeS001G020082P01LogY) = N3.frac (1008416997621887458201) (4976374222734624498965401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P01LogY ^ 2) = (q11EdgeS001G020082P01LogY * q11EdgeS001G020082P01LogY) := pow_two q11EdgeS001G020082P01LogY
  have hBridge8 : (q11EdgeS001G020082P01LogY ^ 2) = N3.frac (1008416997621887458201) (4976374222734624498965401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082P01LogH3 = N3.frac (2452052210177231604372258177811779165274577228019839) (17161660180455463219614500363976883845259140797925093) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G020082P01LogH4 = N3.frac (54749192203059466475743220) (492661048050727825397574699) := rfl
  have hInt19 : (4976374222734624498965401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (492661048050727825397574699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2451665740065066174230642909139554835037020113989299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1008416997621887458201 : Int) * (54749192203059466475743220 : Int) * (2451665740065066174230642909139554835037020113989299 : Int) = (55210016023632877373609810317761462508159147220 : Int) * 4976374222734624498965401 * 492661048050727825397574699 := rfl
  have hBridge23 : ((q11EdgeS001G020082P01LogY ^ 2) * q11EdgeS001G020082P01LogH4) = N3.frac (55210016023632877373609810317761462508159147220) (2451665740065066174230642909139554835037020113989299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2451665740065066174230642909139554835037020113989299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17161660180455463219614500363976883845259140797925093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2451665740065066174230642909139554835037020113989299 + (55210016023632877373609810317761462508159147220 : Int) * 7) * (17161660180455463219614500363976883845259140797925093 : Int) = (2452052210177231604372258177811779165274577228019839 : Int) * 7 * 2451665740065066174230642909139554835037020113989299 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G020082P01LogY ^ 2) * q11EdgeS001G020082P01LogH4)) = N3.frac (2452052210177231604372258177811779165274577228019839) (17161660180455463219614500363976883845259140797925093) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17161660180455463219614500363976883845259140797925093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17161660180455463219614500363976883845259140797925093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2452052210177231604372258177811779165274577228019839 : Int) * 17161660180455463219614500363976883845259140797925093 = (2452052210177231604372258177811779165274577228019839 : Int) * 17161660180455463219614500363976883845259140797925093 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G020082P01LogY ^ 2) * q11EdgeS001G020082P01LogH4)) = q11EdgeS001G020082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G020082P01LogY ^ 2) 3 2 q11EdgeS001G020082P01LogH4 q11EdgeS001G020082P01LogH3 q11EdgeS001G020082P01LogH4_exact hBridge32
theorem q11EdgeS001G020082P01LogH2_exact : hsum (q11EdgeS001G020082P01LogY ^ 2) 2 4 = q11EdgeS001G020082P01LogH2 := by
  have hBridge1 : q11EdgeS001G020082P01LogY = N3.frac (31755582149) (2230778837701) := rfl
  have hInt2 : (2230778837701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2230778837701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4976374222734624498965401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (31755582149 : Int) * (31755582149 : Int) * (4976374222734624498965401 : Int) = (1008416997621887458201 : Int) * 2230778837701 * 2230778837701 := rfl
  have hBridge6 : (q11EdgeS001G020082P01LogY * q11EdgeS001G020082P01LogY) = N3.frac (1008416997621887458201) (4976374222734624498965401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P01LogY ^ 2) = (q11EdgeS001G020082P01LogY * q11EdgeS001G020082P01LogY) := pow_two q11EdgeS001G020082P01LogY
  have hBridge8 : (q11EdgeS001G020082P01LogY ^ 2) = N3.frac (1008416997621887458201) (4976374222734624498965401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082P01LogH2 = N3.frac (85415206796988806582883381504882550878789575316424469954923614757546552955488) (427014216706749056983201461838214164512611095104871987609183533360929983536465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G020082P01LogH3 = N3.frac (2452052210177231604372258177811779165274577228019839) (17161660180455463219614500363976883845259140797925093) := rfl
  have hInt19 : (4976374222734624498965401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17161660180455463219614500363976883845259140797925093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (85402843341349811396640292367642832902522219020974397521836706672185996707293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1008416997621887458201 : Int) * (2452052210177231604372258177811779165274577228019839 : Int) * (85402843341349811396640292367642832902522219020974397521836706672185996707293 : Int) = (2472691127799037248617827447943595253471259090014486617381617072111249639 : Int) * 4976374222734624498965401 * 17161660180455463219614500363976883845259140797925093 := rfl
  have hBridge23 : ((q11EdgeS001G020082P01LogY ^ 2) * q11EdgeS001G020082P01LogH3) = N3.frac (2472691127799037248617827447943595253471259090014486617381617072111249639) (85402843341349811396640292367642832902522219020974397521836706672185996707293) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (85402843341349811396640292367642832902522219020974397521836706672185996707293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (427014216706749056983201461838214164512611095104871987609183533360929983536465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 85402843341349811396640292367642832902522219020974397521836706672185996707293 + (2472691127799037248617827447943595253471259090014486617381617072111249639 : Int) * 5) * (427014216706749056983201461838214164512611095104871987609183533360929983536465 : Int) = (85415206796988806582883381504882550878789575316424469954923614757546552955488 : Int) * 5 * 85402843341349811396640292367642832902522219020974397521836706672185996707293 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G020082P01LogY ^ 2) * q11EdgeS001G020082P01LogH3)) = N3.frac (85415206796988806582883381504882550878789575316424469954923614757546552955488) (427014216706749056983201461838214164512611095104871987609183533360929983536465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (427014216706749056983201461838214164512611095104871987609183533360929983536465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (427014216706749056983201461838214164512611095104871987609183533360929983536465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (85415206796988806582883381504882550878789575316424469954923614757546552955488 : Int) * 427014216706749056983201461838214164512611095104871987609183533360929983536465 = (85415206796988806582883381504882550878789575316424469954923614757546552955488 : Int) * 427014216706749056983201461838214164512611095104871987609183533360929983536465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G020082P01LogY ^ 2) * q11EdgeS001G020082P01LogH3)) = q11EdgeS001G020082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G020082P01LogY ^ 2) 2 3 q11EdgeS001G020082P01LogH3 q11EdgeS001G020082P01LogH2 q11EdgeS001G020082P01LogH3_exact hBridge32
theorem q11EdgeS001G020082P01LogH1_exact : hsum (q11EdgeS001G020082P01LogY ^ 2) 1 5 = q11EdgeS001G020082P01LogH1 := by
  have hBridge1 : q11EdgeS001G020082P01LogY = N3.frac (31755582149) (2230778837701) := rfl
  have hInt2 : (2230778837701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2230778837701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4976374222734624498965401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (31755582149 : Int) * (31755582149 : Int) * (4976374222734624498965401 : Int) = (1008416997621887458201 : Int) * 2230778837701 * 2230778837701 := rfl
  have hBridge6 : (q11EdgeS001G020082P01LogY * q11EdgeS001G020082P01LogY) = N3.frac (1008416997621887458201) (4976374222734624498965401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P01LogY ^ 2) = (q11EdgeS001G020082P01LogY * q11EdgeS001G020082P01LogY) := pow_two q11EdgeS001G020082P01LogY
  have hBridge8 : (q11EdgeS001G020082P01LogY ^ 2) = N3.frac (1008416997621887458201) (4976374222734624498965401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082P01LogH1 = N3.frac (708413647733283753951260794820583409262762217169277701194449811914601451822106308663672964461832506243) (2124982540760682845593311532745575717492228959872715478793530450961206187112781657264029032355656847465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G020082P01LogH2 = N3.frac (85415206796988806582883381504882550878789575316424469954923614757546552955488) (427014216706749056983201461838214164512611095104871987609183533360929983536465) := rfl
  have hInt19 : (4976374222734624498965401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (427014216706749056983201461838214164512611095104871987609183533360929983536465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2124982540760682845593311532745575717492228959872715478793530450961206187112781657264029032355656847465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1008416997621887458201 : Int) * (85415206796988806582883381504882550878789575316424469954923614757546552955488 : Int) * (2124982540760682845593311532745575717492228959872715478793530450961206187112781657264029032355656847465 : Int) = (86134146389472086823617238724836765352563878372541596606328260866056117845756242329953676613557088 : Int) * 4976374222734624498965401 * 427014216706749056983201461838214164512611095104871987609183533360929983536465 := rfl
  have hBridge23 : ((q11EdgeS001G020082P01LogY ^ 2) * q11EdgeS001G020082P01LogH2) = N3.frac (86134146389472086823617238724836765352563878372541596606328260866056117845756242329953676613557088) (2124982540760682845593311532745575717492228959872715478793530450961206187112781657264029032355656847465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2124982540760682845593311532745575717492228959872715478793530450961206187112781657264029032355656847465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2124982540760682845593311532745575717492228959872715478793530450961206187112781657264029032355656847465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2124982540760682845593311532745575717492228959872715478793530450961206187112781657264029032355656847465 + (86134146389472086823617238724836765352563878372541596606328260866056117845756242329953676613557088 : Int) * 3) * (2124982540760682845593311532745575717492228959872715478793530450961206187112781657264029032355656847465 : Int) = (708413647733283753951260794820583409262762217169277701194449811914601451822106308663672964461832506243 : Int) * 3 * 2124982540760682845593311532745575717492228959872715478793530450961206187112781657264029032355656847465 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G020082P01LogY ^ 2) * q11EdgeS001G020082P01LogH2)) = N3.frac (708413647733283753951260794820583409262762217169277701194449811914601451822106308663672964461832506243) (2124982540760682845593311532745575717492228959872715478793530450961206187112781657264029032355656847465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2124982540760682845593311532745575717492228959872715478793530450961206187112781657264029032355656847465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2124982540760682845593311532745575717492228959872715478793530450961206187112781657264029032355656847465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (708413647733283753951260794820583409262762217169277701194449811914601451822106308663672964461832506243 : Int) * 2124982540760682845593311532745575717492228959872715478793530450961206187112781657264029032355656847465 = (708413647733283753951260794820583409262762217169277701194449811914601451822106308663672964461832506243 : Int) * 2124982540760682845593311532745575717492228959872715478793530450961206187112781657264029032355656847465 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G020082P01LogY ^ 2) * q11EdgeS001G020082P01LogH2)) = q11EdgeS001G020082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G020082P01LogY ^ 2) 1 4 q11EdgeS001G020082P01LogH2 q11EdgeS001G020082P01LogH1 q11EdgeS001G020082P01LogH2_exact hBridge32
theorem q11EdgeS001G020082P01LogH0_exact : hsum (q11EdgeS001G020082P01LogY ^ 2) 0 6 = q11EdgeS001G020082P01LogH0 := by
  have hBridge1 : q11EdgeS001G020082P01LogY = N3.frac (31755582149) (2230778837701) := rfl
  have hInt2 : (2230778837701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2230778837701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4976374222734624498965401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (31755582149 : Int) * (31755582149 : Int) * (4976374222734624498965401 : Int) = (1008416997621887458201 : Int) * 2230778837701 * 2230778837701 := rfl
  have hBridge6 : (q11EdgeS001G020082P01LogY * q11EdgeS001G020082P01LogY) = N3.frac (1008416997621887458201) (4976374222734624498965401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P01LogY ^ 2) = (q11EdgeS001G020082P01LogY * q11EdgeS001G020082P01LogY) := pow_two q11EdgeS001G020082P01LogY
  have hBridge8 : (q11EdgeS001G020082P01LogY ^ 2) = N3.frac (1008416997621887458201) (4976374222734624498965401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082P01LogH0 = N3.frac (10575422715966312185667555418318502504738427363701469006573436910794329002694476572137922803296486124840579549557878730503607308) (10574708339602590618244703250584493861796940351440283771598783679130987940702798049493773833070356577658663108124421673769558465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G020082P01LogH1 = N3.frac (708413647733283753951260794820583409262762217169277701194449811914601451822106308663672964461832506243) (2124982540760682845593311532745575717492228959872715478793530450961206187112781657264029032355656847465) := rfl
  have hInt19 : (4976374222734624498965401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2124982540760682845593311532745575717492228959872715478793530450961206187112781657264029032355656847465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10574708339602590618244703250584493861796940351440283771598783679130987940702798049493773833070356577658663108124421673769558465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1008416997621887458201 : Int) * (708413647733283753951260794820583409262762217169277701194449811914601451822106308663672964461832506243 : Int) * (10574708339602590618244703250584493861796940351440283771598783679130987940702798049493773833070356577658663108124421673769558465 : Int) = (714376363721567422852167734008642941487012261185234974653231663341061991678522644148970226129547181916441433457056734048843 : Int) * 4976374222734624498965401 * 2124982540760682845593311532745575717492228959872715478793530450961206187112781657264029032355656847465 := rfl
  have hBridge23 : ((q11EdgeS001G020082P01LogY ^ 2) * q11EdgeS001G020082P01LogH1) = N3.frac (714376363721567422852167734008642941487012261185234974653231663341061991678522644148970226129547181916441433457056734048843) (10574708339602590618244703250584493861796940351440283771598783679130987940702798049493773833070356577658663108124421673769558465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10574708339602590618244703250584493861796940351440283771598783679130987940702798049493773833070356577658663108124421673769558465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10574708339602590618244703250584493861796940351440283771598783679130987940702798049493773833070356577658663108124421673769558465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10574708339602590618244703250584493861796940351440283771598783679130987940702798049493773833070356577658663108124421673769558465 + (714376363721567422852167734008642941487012261185234974653231663341061991678522644148970226129547181916441433457056734048843 : Int) * 1) * (10574708339602590618244703250584493861796940351440283771598783679130987940702798049493773833070356577658663108124421673769558465 : Int) = (10575422715966312185667555418318502504738427363701469006573436910794329002694476572137922803296486124840579549557878730503607308 : Int) * 1 * 10574708339602590618244703250584493861796940351440283771598783679130987940702798049493773833070356577658663108124421673769558465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G020082P01LogY ^ 2) * q11EdgeS001G020082P01LogH1)) = N3.frac (10575422715966312185667555418318502504738427363701469006573436910794329002694476572137922803296486124840579549557878730503607308) (10574708339602590618244703250584493861796940351440283771598783679130987940702798049493773833070356577658663108124421673769558465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10574708339602590618244703250584493861796940351440283771598783679130987940702798049493773833070356577658663108124421673769558465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10574708339602590618244703250584493861796940351440283771598783679130987940702798049493773833070356577658663108124421673769558465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10575422715966312185667555418318502504738427363701469006573436910794329002694476572137922803296486124840579549557878730503607308 : Int) * 10574708339602590618244703250584493861796940351440283771598783679130987940702798049493773833070356577658663108124421673769558465 = (10575422715966312185667555418318502504738427363701469006573436910794329002694476572137922803296486124840579549557878730503607308 : Int) * 10574708339602590618244703250584493861796940351440283771598783679130987940702798049493773833070356577658663108124421673769558465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G020082P01LogY ^ 2) * q11EdgeS001G020082P01LogH1)) = q11EdgeS001G020082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G020082P01LogY ^ 2) 0 5 q11EdgeS001G020082P01LogH1 q11EdgeS001G020082P01LogH0 q11EdgeS001G020082P01LogH1_exact hBridge32
theorem q11EdgeS001G020082P01LogP0_exact : (q11EdgeS001G020082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G020082P01LogP0 := by
  have hBridge1 : q11EdgeS001G020082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G020082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G020082P01LogP1_exact : (q11EdgeS001G020082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G020082P01LogP1 := by
  have hBridge1 : q11EdgeS001G020082P01LogP1 = N3.frac (1008416997621887458201) (4976374222734624498965401) := rfl
  have hBridge2 : q11EdgeS001G020082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G020082P01LogY = N3.frac (31755582149) (2230778837701) := rfl
  have hInt4 : (2230778837701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2230778837701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4976374222734624498965401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (31755582149 : Int) * (31755582149 : Int) * (4976374222734624498965401 : Int) = (1008416997621887458201 : Int) * 2230778837701 * 2230778837701 := rfl
  have hBridge8 : (q11EdgeS001G020082P01LogY * q11EdgeS001G020082P01LogY) = N3.frac (1008416997621887458201) (4976374222734624498965401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082P01LogY ^ 2) = (q11EdgeS001G020082P01LogY * q11EdgeS001G020082P01LogY) := pow_two q11EdgeS001G020082P01LogY
  have hBridge10 : (q11EdgeS001G020082P01LogY ^ 2) = N3.frac (1008416997621887458201) (4976374222734624498965401) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4976374222734624498965401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4976374222734624498965401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1008416997621887458201 : Int) * (4976374222734624498965401 : Int) = (1008416997621887458201 : Int) * 1 * 4976374222734624498965401 := rfl
  have hBridge15 : (q11EdgeS001G020082P01LogP0 * (q11EdgeS001G020082P01LogY ^ 2)) = N3.frac (1008416997621887458201) (4976374222734624498965401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4976374222734624498965401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4976374222734624498965401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1008416997621887458201 : Int) * 4976374222734624498965401 = (1008416997621887458201 : Int) * 4976374222734624498965401 := rfl
  have hBridge19 : (q11EdgeS001G020082P01LogP0 * (q11EdgeS001G020082P01LogY ^ 2)) = q11EdgeS001G020082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082P01LogY ^ 2) 0 q11EdgeS001G020082P01LogP0 q11EdgeS001G020082P01LogP1 q11EdgeS001G020082P01LogP0_exact hBridge19
theorem q11EdgeS001G020082P01LogP2_exact : (q11EdgeS001G020082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G020082P01LogP2 := by
  have hBridge1 : q11EdgeS001G020082P01LogP2 = N3.frac (1016904841092741775528774895461700522156401) (24764300404697638123541847567066210454919395090801) := rfl
  have hBridge2 : q11EdgeS001G020082P01LogP1 = N3.frac (1008416997621887458201) (4976374222734624498965401) := rfl
  have hBridge3 : q11EdgeS001G020082P01LogY = N3.frac (31755582149) (2230778837701) := rfl
  have hInt4 : (2230778837701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2230778837701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4976374222734624498965401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (31755582149 : Int) * (31755582149 : Int) * (4976374222734624498965401 : Int) = (1008416997621887458201 : Int) * 2230778837701 * 2230778837701 := rfl
  have hBridge8 : (q11EdgeS001G020082P01LogY * q11EdgeS001G020082P01LogY) = N3.frac (1008416997621887458201) (4976374222734624498965401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082P01LogY ^ 2) = (q11EdgeS001G020082P01LogY * q11EdgeS001G020082P01LogY) := pow_two q11EdgeS001G020082P01LogY
  have hBridge10 : (q11EdgeS001G020082P01LogY ^ 2) = N3.frac (1008416997621887458201) (4976374222734624498965401) := hBridge9.trans hBridge8
  have hInt11 : (4976374222734624498965401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4976374222734624498965401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (24764300404697638123541847567066210454919395090801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1008416997621887458201 : Int) * (1008416997621887458201 : Int) * (24764300404697638123541847567066210454919395090801 : Int) = (1016904841092741775528774895461700522156401 : Int) * 4976374222734624498965401 * 4976374222734624498965401 := rfl
  have hBridge15 : (q11EdgeS001G020082P01LogP1 * (q11EdgeS001G020082P01LogY ^ 2)) = N3.frac (1016904841092741775528774895461700522156401) (24764300404697638123541847567066210454919395090801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (24764300404697638123541847567066210454919395090801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (24764300404697638123541847567066210454919395090801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1016904841092741775528774895461700522156401 : Int) * 24764300404697638123541847567066210454919395090801 = (1016904841092741775528774895461700522156401 : Int) * 24764300404697638123541847567066210454919395090801 := rfl
  have hBridge19 : (q11EdgeS001G020082P01LogP1 * (q11EdgeS001G020082P01LogY ^ 2)) = q11EdgeS001G020082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082P01LogY ^ 2) 1 q11EdgeS001G020082P01LogP1 q11EdgeS001G020082P01LogP2 q11EdgeS001G020082P01LogP1_exact hBridge19
theorem q11EdgeS001G020082P01LogP3_exact : (q11EdgeS001G020082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G020082P01LogP3 := by
  have hBridge1 : q11EdgeS001G020082P01LogP3 = N3.frac (1025464126721905226634632265264114491540466288816715701272094601) (123236426177993955839307781194289802168141730188996244620254987982952376201) := rfl
  have hBridge2 : q11EdgeS001G020082P01LogP2 = N3.frac (1016904841092741775528774895461700522156401) (24764300404697638123541847567066210454919395090801) := rfl
  have hBridge3 : q11EdgeS001G020082P01LogY = N3.frac (31755582149) (2230778837701) := rfl
  have hInt4 : (2230778837701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2230778837701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4976374222734624498965401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (31755582149 : Int) * (31755582149 : Int) * (4976374222734624498965401 : Int) = (1008416997621887458201 : Int) * 2230778837701 * 2230778837701 := rfl
  have hBridge8 : (q11EdgeS001G020082P01LogY * q11EdgeS001G020082P01LogY) = N3.frac (1008416997621887458201) (4976374222734624498965401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082P01LogY ^ 2) = (q11EdgeS001G020082P01LogY * q11EdgeS001G020082P01LogY) := pow_two q11EdgeS001G020082P01LogY
  have hBridge10 : (q11EdgeS001G020082P01LogY ^ 2) = N3.frac (1008416997621887458201) (4976374222734624498965401) := hBridge9.trans hBridge8
  have hInt11 : (24764300404697638123541847567066210454919395090801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4976374222734624498965401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (123236426177993955839307781194289802168141730188996244620254987982952376201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1016904841092741775528774895461700522156401 : Int) * (1008416997621887458201 : Int) * (123236426177993955839307781194289802168141730188996244620254987982952376201 : Int) = (1025464126721905226634632265264114491540466288816715701272094601 : Int) * 24764300404697638123541847567066210454919395090801 * 4976374222734624498965401 := rfl
  have hBridge15 : (q11EdgeS001G020082P01LogP2 * (q11EdgeS001G020082P01LogY ^ 2)) = N3.frac (1025464126721905226634632265264114491540466288816715701272094601) (123236426177993955839307781194289802168141730188996244620254987982952376201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (123236426177993955839307781194289802168141730188996244620254987982952376201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (123236426177993955839307781194289802168141730188996244620254987982952376201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1025464126721905226634632265264114491540466288816715701272094601 : Int) * 123236426177993955839307781194289802168141730188996244620254987982952376201 = (1025464126721905226634632265264114491540466288816715701272094601 : Int) * 123236426177993955839307781194289802168141730188996244620254987982952376201 := rfl
  have hBridge19 : (q11EdgeS001G020082P01LogP2 * (q11EdgeS001G020082P01LogY ^ 2)) = q11EdgeS001G020082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082P01LogY ^ 2) 2 q11EdgeS001G020082P01LogP2 q11EdgeS001G020082P01LogP3 q11EdgeS001G020082P01LogP2_exact hBridge19
theorem q11EdgeS001G020082P01LogP4_exact : (q11EdgeS001G020082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G020082P01LogP4 := by
  have hBridge1 : q11EdgeS001G020082P01LogP4 = N3.frac (1034095455837854402004894088916774052186861864031437228166109596865283330707105272801) (613270574534107603345833054183427335495592773412039099218912107059511165111913898200296979034821601) := rfl
  have hBridge2 : q11EdgeS001G020082P01LogP3 = N3.frac (1025464126721905226634632265264114491540466288816715701272094601) (123236426177993955839307781194289802168141730188996244620254987982952376201) := rfl
  have hBridge3 : q11EdgeS001G020082P01LogY = N3.frac (31755582149) (2230778837701) := rfl
  have hInt4 : (2230778837701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2230778837701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4976374222734624498965401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (31755582149 : Int) * (31755582149 : Int) * (4976374222734624498965401 : Int) = (1008416997621887458201 : Int) * 2230778837701 * 2230778837701 := rfl
  have hBridge8 : (q11EdgeS001G020082P01LogY * q11EdgeS001G020082P01LogY) = N3.frac (1008416997621887458201) (4976374222734624498965401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082P01LogY ^ 2) = (q11EdgeS001G020082P01LogY * q11EdgeS001G020082P01LogY) := pow_two q11EdgeS001G020082P01LogY
  have hBridge10 : (q11EdgeS001G020082P01LogY ^ 2) = N3.frac (1008416997621887458201) (4976374222734624498965401) := hBridge9.trans hBridge8
  have hInt11 : (123236426177993955839307781194289802168141730188996244620254987982952376201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4976374222734624498965401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (613270574534107603345833054183427335495592773412039099218912107059511165111913898200296979034821601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1025464126721905226634632265264114491540466288816715701272094601 : Int) * (1008416997621887458201 : Int) * (613270574534107603345833054183427335495592773412039099218912107059511165111913898200296979034821601 : Int) = (1034095455837854402004894088916774052186861864031437228166109596865283330707105272801 : Int) * 123236426177993955839307781194289802168141730188996244620254987982952376201 * 4976374222734624498965401 := rfl
  have hBridge15 : (q11EdgeS001G020082P01LogP3 * (q11EdgeS001G020082P01LogY ^ 2)) = N3.frac (1034095455837854402004894088916774052186861864031437228166109596865283330707105272801) (613270574534107603345833054183427335495592773412039099218912107059511165111913898200296979034821601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (613270574534107603345833054183427335495592773412039099218912107059511165111913898200296979034821601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (613270574534107603345833054183427335495592773412039099218912107059511165111913898200296979034821601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1034095455837854402004894088916774052186861864031437228166109596865283330707105272801 : Int) * 613270574534107603345833054183427335495592773412039099218912107059511165111913898200296979034821601 = (1034095455837854402004894088916774052186861864031437228166109596865283330707105272801 : Int) * 613270574534107603345833054183427335495592773412039099218912107059511165111913898200296979034821601 := rfl
  have hBridge19 : (q11EdgeS001G020082P01LogP3 * (q11EdgeS001G020082P01LogY ^ 2)) = q11EdgeS001G020082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082P01LogY ^ 2) 3 q11EdgeS001G020082P01LogP3 q11EdgeS001G020082P01LogP4 q11EdgeS001G020082P01LogP3_exact hBridge19
theorem q11EdgeS001G020082P01LogP5_exact : (q11EdgeS001G020082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G020082P01LogP5 := by
  have hBridge1 : q11EdgeS001G020082P01LogP5 = N3.frac (1042799434830446249561213797308846695952458824527522693330483421424876411711160833713987188709738589691001) (3051863878673186325611746969865654794169391154816820713304122273919477039163866680950584078808183716496006669011377106427001) := rfl
  have hBridge2 : q11EdgeS001G020082P01LogP4 = N3.frac (1034095455837854402004894088916774052186861864031437228166109596865283330707105272801) (613270574534107603345833054183427335495592773412039099218912107059511165111913898200296979034821601) := rfl
  have hBridge3 : q11EdgeS001G020082P01LogY = N3.frac (31755582149) (2230778837701) := rfl
  have hInt4 : (2230778837701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2230778837701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4976374222734624498965401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (31755582149 : Int) * (31755582149 : Int) * (4976374222734624498965401 : Int) = (1008416997621887458201 : Int) * 2230778837701 * 2230778837701 := rfl
  have hBridge8 : (q11EdgeS001G020082P01LogY * q11EdgeS001G020082P01LogY) = N3.frac (1008416997621887458201) (4976374222734624498965401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082P01LogY ^ 2) = (q11EdgeS001G020082P01LogY * q11EdgeS001G020082P01LogY) := pow_two q11EdgeS001G020082P01LogY
  have hBridge10 : (q11EdgeS001G020082P01LogY ^ 2) = N3.frac (1008416997621887458201) (4976374222734624498965401) := hBridge9.trans hBridge8
  have hInt11 : (613270574534107603345833054183427335495592773412039099218912107059511165111913898200296979034821601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4976374222734624498965401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3051863878673186325611746969865654794169391154816820713304122273919477039163866680950584078808183716496006669011377106427001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1034095455837854402004894088916774052186861864031437228166109596865283330707105272801 : Int) * (1008416997621887458201 : Int) * (3051863878673186325611746969865654794169391154816820713304122273919477039163866680950584078808183716496006669011377106427001 : Int) = (1042799434830446249561213797308846695952458824527522693330483421424876411711160833713987188709738589691001 : Int) * 613270574534107603345833054183427335495592773412039099218912107059511165111913898200296979034821601 * 4976374222734624498965401 := rfl
  have hBridge15 : (q11EdgeS001G020082P01LogP4 * (q11EdgeS001G020082P01LogY ^ 2)) = N3.frac (1042799434830446249561213797308846695952458824527522693330483421424876411711160833713987188709738589691001) (3051863878673186325611746969865654794169391154816820713304122273919477039163866680950584078808183716496006669011377106427001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3051863878673186325611746969865654794169391154816820713304122273919477039163866680950584078808183716496006669011377106427001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3051863878673186325611746969865654794169391154816820713304122273919477039163866680950584078808183716496006669011377106427001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1042799434830446249561213797308846695952458824527522693330483421424876411711160833713987188709738589691001 : Int) * 3051863878673186325611746969865654794169391154816820713304122273919477039163866680950584078808183716496006669011377106427001 = (1042799434830446249561213797308846695952458824527522693330483421424876411711160833713987188709738589691001 : Int) * 3051863878673186325611746969865654794169391154816820713304122273919477039163866680950584078808183716496006669011377106427001 := rfl
  have hBridge19 : (q11EdgeS001G020082P01LogP4 * (q11EdgeS001G020082P01LogY ^ 2)) = q11EdgeS001G020082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082P01LogY ^ 2) 4 q11EdgeS001G020082P01LogP4 q11EdgeS001G020082P01LogP5 q11EdgeS001G020082P01LogP4_exact hBridge19
theorem q11EdgeS001G020082P01LogP6_exact : (q11EdgeS001G020082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G020082P01LogP6 := by
  have hBridge1 : q11EdgeS001G020082P01LogP6 = N3.frac (1051576675193519701092577350703330426630480468512846071379211382914199282414390736667490717596642412678991442662096073893349201) (15187216737124153966158090852074022233427757961328493037701158118987264721669177844609604018942746978768512974896455843460374698536102653192231192401) := rfl
  have hBridge2 : q11EdgeS001G020082P01LogP5 = N3.frac (1042799434830446249561213797308846695952458824527522693330483421424876411711160833713987188709738589691001) (3051863878673186325611746969865654794169391154816820713304122273919477039163866680950584078808183716496006669011377106427001) := rfl
  have hBridge3 : q11EdgeS001G020082P01LogY = N3.frac (31755582149) (2230778837701) := rfl
  have hInt4 : (2230778837701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2230778837701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4976374222734624498965401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (31755582149 : Int) * (31755582149 : Int) * (4976374222734624498965401 : Int) = (1008416997621887458201 : Int) * 2230778837701 * 2230778837701 := rfl
  have hBridge8 : (q11EdgeS001G020082P01LogY * q11EdgeS001G020082P01LogY) = N3.frac (1008416997621887458201) (4976374222734624498965401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082P01LogY ^ 2) = (q11EdgeS001G020082P01LogY * q11EdgeS001G020082P01LogY) := pow_two q11EdgeS001G020082P01LogY
  have hBridge10 : (q11EdgeS001G020082P01LogY ^ 2) = N3.frac (1008416997621887458201) (4976374222734624498965401) := hBridge9.trans hBridge8
  have hInt11 : (3051863878673186325611746969865654794169391154816820713304122273919477039163866680950584078808183716496006669011377106427001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4976374222734624498965401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15187216737124153966158090852074022233427757961328493037701158118987264721669177844609604018942746978768512974896455843460374698536102653192231192401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1042799434830446249561213797308846695952458824527522693330483421424876411711160833713987188709738589691001 : Int) * (1008416997621887458201 : Int) * (15187216737124153966158090852074022233427757961328493037701158118987264721669177844609604018942746978768512974896455843460374698536102653192231192401 : Int) = (1051576675193519701092577350703330426630480468512846071379211382914199282414390736667490717596642412678991442662096073893349201 : Int) * 3051863878673186325611746969865654794169391154816820713304122273919477039163866680950584078808183716496006669011377106427001 * 4976374222734624498965401 := rfl
  have hBridge15 : (q11EdgeS001G020082P01LogP5 * (q11EdgeS001G020082P01LogY ^ 2)) = N3.frac (1051576675193519701092577350703330426630480468512846071379211382914199282414390736667490717596642412678991442662096073893349201) (15187216737124153966158090852074022233427757961328493037701158118987264721669177844609604018942746978768512974896455843460374698536102653192231192401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15187216737124153966158090852074022233427757961328493037701158118987264721669177844609604018942746978768512974896455843460374698536102653192231192401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15187216737124153966158090852074022233427757961328493037701158118987264721669177844609604018942746978768512974896455843460374698536102653192231192401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1051576675193519701092577350703330426630480468512846071379211382914199282414390736667490717596642412678991442662096073893349201 : Int) * 15187216737124153966158090852074022233427757961328493037701158118987264721669177844609604018942746978768512974896455843460374698536102653192231192401 = (1051576675193519701092577350703330426630480468512846071379211382914199282414390736667490717596642412678991442662096073893349201 : Int) * 15187216737124153966158090852074022233427757961328493037701158118987264721669177844609604018942746978768512974896455843460374698536102653192231192401 := rfl
  have hBridge19 : (q11EdgeS001G020082P01LogP5 * (q11EdgeS001G020082P01LogY ^ 2)) = q11EdgeS001G020082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082P01LogY ^ 2) 5 q11EdgeS001G020082P01LogP5 q11EdgeS001G020082P01LogP6 q11EdgeS001G020082P01LogP5_exact hBridge19
def q11EdgeS001G020082P01LogPositive : QI := ⟨((194444052423 : Rat) / 137438953472), ((777776209693 : Rat) / 549755813888)⟩
theorem q11EdgeS001G020082P01LogPositive_exact : logPos q11EdgeS001G020082P01LogArgument q11EdgeS001G020082P01LogK = q11EdgeS001G020082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G020082P01LogArgument q11EdgeS001G020082P01LogK q11EdgeS001G020082P01LogDown q11EdgeS001G020082P01LogUp q11EdgeS001G020082P01LogY q11EdgeS001G020082P01LogH0 q11EdgeS001G020082P01LogP6 q11EdgeS001G020082P01LogPositive
    q11EdgeS001G020082P01LogDown_exact q11EdgeS001G020082P01LogUp_exact q11EdgeS001G020082P01LogY_exact q11EdgeS001G020082P01LogH0_exact q11EdgeS001G020082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G020082P01LogDown = N3.frac (1131267209925) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G020082P01LogUp = N3.frac (565633604963) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G020082P01LogY = N3.frac (31755582149) (2230778837701) := rfl
  have hBridge7 : q11EdgeS001G020082P01LogH0 = N3.frac (10575422715966312185667555418318502504738427363701469006573436910794329002694476572137922803296486124840579549557878730503607308) (10574708339602590618244703250584493861796940351440283771598783679130987940702798049493773833070356577658663108124421673769558465) := rfl
  have hBridge8 : q11EdgeS001G020082P01LogP6 = N3.frac (1051576675193519701092577350703330426630480468512846071379211382914199282414390736667490717596642412678991442662096073893349201) (15187216737124153966158090852074022233427757961328493037701158118987264721669177844609604018942746978768512974896455843460374698536102653192231192401) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1131267209925 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1131267209924 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G020082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2230778837701 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2230778837700 rfl
  have hInt15 : (0 : Int) * 2230778837701 ≤ (31755582149 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31755582149 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G020082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2230778837701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10574708339602590618244703250584493861796940351440283771598783679130987940702798049493773833070356577658663108124421673769558465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (23589835578845738687616446122138533765912747524463982693316747210237153808092835341928250662772857642467012632255325471504468631868665688965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (31755582149 : Int) * (10575422715966312185667555418318502504738427363701469006573436910794329002694476572137922803296486124840579549557878730503607308 : Int) * (23589835578845738687616446122138533765912747524463982693316747210237153808092835341928250662772857642467012632255325471504468631868665688965 : Int) = (335828704817268920528545796490423265735883391905091499750220196821998099488397693135081732138301933140413693414754634656687134010030744892 : Int) * 2230778837701 * 10574708339602590618244703250584493861796940351440283771598783679130987940702798049493773833070356577658663108124421673769558465 := rfl
  have hBridge21 : (q11EdgeS001G020082P01LogY * q11EdgeS001G020082P01LogH0) = N3.frac (335828704817268920528545796490423265735883391905091499750220196821998099488397693135081732138301933140413693414754634656687134010030744892) (23589835578845738687616446122138533765912747524463982693316747210237153808092835341928250662772857642467012632255325471504468631868665688965) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (23589835578845738687616446122138533765912747524463982693316747210237153808092835341928250662772857642467012632255325471504468631868665688965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (23589835578845738687616446122138533765912747524463982693316747210237153808092835341928250662772857642467012632255325471504468631868665688965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (335828704817268920528545796490423265735883391905091499750220196821998099488397693135081732138301933140413693414754634656687134010030744892 : Int) * (23589835578845738687616446122138533765912747524463982693316747210237153808092835341928250662772857642467012632255325471504468631868665688965 : Int) = (671657409634537841057091592980846531471766783810182999500440393643996198976795386270163464276603866280827386829509269313374268020061489784 : Int) * 1 * 23589835578845738687616446122138533765912747524463982693316747210237153808092835341928250662772857642467012632255325471504468631868665688965 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G020082P01LogY * q11EdgeS001G020082P01LogH0)) = N3.frac (671657409634537841057091592980846531471766783810182999500440393643996198976795386270163464276603866280827386829509269313374268020061489784) (23589835578845738687616446122138533765912747524463982693316747210237153808092835341928250662772857642467012632255325471504468631868665688965) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2230778837701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (15187216737124153966158090852074022233427757961328493037701158118987264721669177844609604018942746978768512974896455843460374698536102653192231192401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (33879321700754993841959115199406848043102006014122725004496860281656029855026369820834472841478959492161352698475653557298804271850315342874587796707180083510101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (31755582149 : Int) * (1051576675193519701092577350703330426630480468512846071379211382914199282414390736667490717596642412678991442662096073893349201 : Int) * (33879321700754993841959115199406848043102006014122725004496860281656029855026369820834472841478959492161352698475653557298804271850315342874587796707180083510101 : Int) = (33393429495080105340495265114396392290755439785199691281474464800967750331267036098029127980335137982405271923924215123050624817099012949 : Int) * 2230778837701 * 15187216737124153966158090852074022233427757961328493037701158118987264721669177844609604018942746978768512974896455843460374698536102653192231192401 := rfl
  have hBridge31 : (q11EdgeS001G020082P01LogY * q11EdgeS001G020082P01LogP6) = N3.frac (33393429495080105340495265114396392290755439785199691281474464800967750331267036098029127980335137982405271923924215123050624817099012949) (33879321700754993841959115199406848043102006014122725004496860281656029855026369820834472841478959492161352698475653557298804271850315342874587796707180083510101) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2230778837701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2230778837701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (4976374222734624498965401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (31755582149 : Int) * (31755582149 : Int) * (4976374222734624498965401 : Int) = (1008416997621887458201 : Int) * 2230778837701 * 2230778837701 := rfl
  have hBridge36 : (q11EdgeS001G020082P01LogY * q11EdgeS001G020082P01LogY) = N3.frac (1008416997621887458201) (4976374222734624498965401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G020082P01LogY ^ 2) = (q11EdgeS001G020082P01LogY * q11EdgeS001G020082P01LogY) := pow_two q11EdgeS001G020082P01LogY
  have hBridge38 : (q11EdgeS001G020082P01LogY ^ 2) = N3.frac (1008416997621887458201) (4976374222734624498965401) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (4976374222734624498965401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4976374222734624498965401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 4976374222734624498965401 - (1008416997621887458201 : Int) * 1) * (4976374222734624498965401 : Int) = (4975365805737002611507200 : Int) * 1 * 4976374222734624498965401 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G020082P01LogY ^ 2)) = N3.frac (4975365805737002611507200) (4976374222734624498965401) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (33879321700754993841959115199406848043102006014122725004496860281656029855026369820834472841478959492161352698475653557298804271850315342874587796707180083510101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (4976374222734624498965401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (33872456364198337680510018290418616794423129699611694804105233266517883972101768454987185598813144875906313364967986311015948523500142302699883911619655447347200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4975365805737002611507200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (33393429495080105340495265114396392290755439785199691281474464800967750331267036098029127980335137982405271923924215123050624817099012949 : Int) * 4976374222734624498965401 * (33872456364198337680510018290418616794423129699611694804105233266517883972101768454987185598813144875906313364967986311015948523500142302699883911619655447347200 : Int) = (33393429495080105340495265114396392290755439785199691281474464800967750331267036098029127980335137982405271923924215123050624817099012949 : Int) * 33879321700754993841959115199406848043102006014122725004496860281656029855026369820834472841478959492161352698475653557298804271850315342874587796707180083510101 * (4975365805737002611507200 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G020082P01LogY * q11EdgeS001G020082P01LogP6) / ((1 : Rat) - (q11EdgeS001G020082P01LogY ^ 2))) = N3.frac (33393429495080105340495265114396392290755439785199691281474464800967750331267036098029127980335137982405271923924215123050624817099012949) (33872456364198337680510018290418616794423129699611694804105233266517883972101768454987185598813144875906313364967986311015948523500142302699883911619655447347200) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (33872456364198337680510018290418616794423129699611694804105233266517883972101768454987185598813144875906313364967986311015948523500142302699883911619655447347200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (16936228182099168840255009145209308397211564849805847402052616633258941986050884227493592799406572437953156682483993155507974261750071151349941955809827723673600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (33393429495080105340495265114396392290755439785199691281474464800967750331267036098029127980335137982405271923924215123050624817099012949 : Int) * (16936228182099168840255009145209308397211564849805847402052616633258941986050884227493592799406572437953156682483993155507974261750071151349941955809827723673600 : Int) = (33393429495080105340495265114396392290755439785199691281474464800967750331267036098029127980335137982405271923924215123050624817099012949 : Int) * 1 * 33872456364198337680510018290418616794423129699611694804105233266517883972101768454987185598813144875906313364967986311015948523500142302699883911619655447347200 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G020082P01LogY * q11EdgeS001G020082P01LogP6) / ((1 : Rat) - (q11EdgeS001G020082P01LogY ^ 2)))) = N3.frac (33393429495080105340495265114396392290755439785199691281474464800967750331267036098029127980335137982405271923924215123050624817099012949) (16936228182099168840255009145209308397211564849805847402052616633258941986050884227493592799406572437953156682483993155507974261750071151349941955809827723673600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS001G020082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G020082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G020082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G020082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((565633604963 : Int) * 1099511627776 - (1131267209925 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS001G020082P01LogUp - q11EdgeS001G020082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1131267209925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1131267209925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1131267209925 : Int) = (1 : Int) * 1099511627776 * (1131267209925 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G020082P01LogUp - q11EdgeS001G020082P01LogDown) / q11EdgeS001G020082P01LogDown) = N3.frac (1) (1131267209925) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (23589835578845738687616446122138533765912747524463982693316747210237153808092835341928250662772857642467012632255325471504468631868665688965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (16936228182099168840255009145209308397211564849805847402052616633258941986050884227493592799406572437953156682483993155507974261750071151349941955809827723673600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3912268710064908002098907112543350239755871480305150749874154442282815598777754256551019936662918233167179193653802418922342054464266435961836591792070204168601600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((671657409634537841057091592980846531471766783810182999500440393643996198976795386270163464276603866280827386829509269313374268020061489784 : Int) * 16936228182099168840255009145209308397211564849805847402052616633258941986050884227493592799406572437953156682483993155507974261750071151349941955809827723673600 - (33393429495080105340495265114396392290755439785199691281474464800967750331267036098029127980335137982405271923924215123050624817099012949 : Int) * 23589835578845738687616446122138533765912747524463982693316747210237153808092835341928250662772857642467012632255325471504468631868665688965) * (3912268710064908002098907112543350239755871480305150749874154442282815598777754256551019936662918233167179193653802418922342054464266435961836591792070204168601600 : Int) = (111391376968852346210418757693583268152822172318721349757396859784917589373021983535515856187575096724971698347496739509245702922402410320153674746038350582756941 : Int) * 23589835578845738687616446122138533765912747524463982693316747210237153808092835341928250662772857642467012632255325471504468631868665688965 * 16936228182099168840255009145209308397211564849805847402052616633258941986050884227493592799406572437953156682483993155507974261750071151349941955809827723673600 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G020082P01LogY * q11EdgeS001G020082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G020082P01LogY * q11EdgeS001G020082P01LogP6) / ((1 : Rat) - (q11EdgeS001G020082P01LogY ^ 2))))) = N3.frac (111391376968852346210418757693583268152822172318721349757396859784917589373021983535515856187575096724971698347496739509245702922402410320153674746038350582756941) (3912268710064908002098907112543350239755871480305150749874154442282815598777754256551019936662918233167179193653802418922342054464266435961836591792070204168601600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G020082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (3912268710064908002098907112543350239755871480305150749874154442282815598777754256551019936662918233167179193653802418922342054464266435961836591792070204168601600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (74620603753374252359369413615099911494367055517294898030741776319176017737917981272716902478464474356978973267627762201735344971928909987675411067811397632000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((111391376968852346210418757693583268152822172318721349757396859784917589373021983535515856187575096724971698347496739509245702922402410320153674746038350582756941 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 3912268710064908002098907112543350239755871480305150749874154442282815598777754256551019936662918233167179193653802418922342054464266435961836591792070204168601600) * (74620603753374252359369413615099911494367055517294898030741776319176017737917981272716902478464474356978973267627762201735344971928909987675411067811397632000000000000000000000 : Int) = (105570744112350894359559757170756122935720275230453645599777503763671042344460260380121523190167144391424257976933384635444101095221243797187026758158958056162734492632369466713 : Int) * 3912268710064908002098907112543350239755871480305150749874154442282815598777754256551019936662918233167179193653802418922342054464266435961836591792070204168601600 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G020082P01LogY * q11EdgeS001G020082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G020082P01LogY * q11EdgeS001G020082P01LogP6) / ((1 : Rat) - (q11EdgeS001G020082P01LogY ^ 2))))) + ((q11EdgeS001G020082P01LogK : Rat) * L2.lo)) = N3.frac (105570744112350894359559757170756122935720275230453645599777503763671042344460260380121523190167144391424257976933384635444101095221243797187026758158958056162734492632369466713) (74620603753374252359369413615099911494367055517294898030741776319176017737917981272716902478464474356978973267627762201735344971928909987675411067811397632000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (23589835578845738687616446122138533765912747524463982693316747210237153808092835341928250662772857642467012632255325471504468631868665688965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (16936228182099168840255009145209308397211564849805847402052616633258941986050884227493592799406572437953156682483993155507974261750071151349941955809827723673600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3912268710064908002098907112543350239755871480305150749874154442282815598777754256551019936662918233167179193653802418922342054464266435961836591792070204168601600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((671657409634537841057091592980846531471766783810182999500440393643996198976795386270163464276603866280827386829509269313374268020061489784 : Int) * 16936228182099168840255009145209308397211564849805847402052616633258941986050884227493592799406572437953156682483993155507974261750071151349941955809827723673600 + (33393429495080105340495265114396392290755439785199691281474464800967750331267036098029127980335137982405271923924215123050624817099012949 : Int) * 23589835578845738687616446122138533765912747524463982693316747210237153808092835341928250662772857642467012632255325471504468631868665688965) * (3912268710064908002098907112543350239755871480305150749874154442282815598777754256551019936662918233167179193653802418922342054464266435961836591792070204168601600 : Int) = (111391376968852346210434185458009995161489481131204200890635188798098351630394024738253903288228142095648987804623654342993574158031263307540524134703850326739379 : Int) * 23589835578845738687616446122138533765912747524463982693316747210237153808092835341928250662772857642467012632255325471504468631868665688965 * 16936228182099168840255009145209308397211564849805847402052616633258941986050884227493592799406572437953156682483993155507974261750071151349941955809827723673600 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G020082P01LogY * q11EdgeS001G020082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G020082P01LogY * q11EdgeS001G020082P01LogP6) / ((1 : Rat) - (q11EdgeS001G020082P01LogY ^ 2))))) = N3.frac (111391376968852346210434185458009995161489481131204200890635188798098351630394024738253903288228142095648987804623654342993574158031263307540524134703850326739379) (3912268710064908002098907112543350239755871480305150749874154442282815598777754256551019936662918233167179193653802418922342054464266435961836591792070204168601600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (3912268710064908002098907112543350239755871480305150749874154442282815598777754256551019936662918233167179193653802418922342054464266435961836591792070204168601600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1131267209925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3912268710064908002098907112543350239755871480305150749874154442282815598777754256551019936662918233167179193653802418922342054464266435961836591792070204168601600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((111391376968852346210434185458009995161489481131204200890635188798098351630394024738253903288228142095648987804623654342993574158031263307540524134703850326739379 : Int) * 1131267209925 + (1 : Int) * 3912268710064908002098907112543350239755871480305150749874154442282815598777754256551019936662918233167179193653802418922342054464266435961836591792070204168601600) * (3912268710064908002098907112543350239755871480305150749874154442282815598777754256551019936662918233167179193653802418922342054464266435961836591792070204168601600 : Int) = (111391376972310652679269502436092968048062913420688556140370109863833363539925939388191160689418365086159059211586324594150241810193737042085037244080259349498291 : Int) * 3912268710064908002098907112543350239755871480305150749874154442282815598777754256551019936662918233167179193653802418922342054464266435961836591792070204168601600 * 1131267209925 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G020082P01LogY * q11EdgeS001G020082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G020082P01LogY * q11EdgeS001G020082P01LogP6) / ((1 : Rat) - (q11EdgeS001G020082P01LogY ^ 2))))) + ((q11EdgeS001G020082P01LogUp - q11EdgeS001G020082P01LogDown) / q11EdgeS001G020082P01LogDown)) = N3.frac (111391376972310652679269502436092968048062913420688556140370109863833363539925939388191160689418365086159059211586324594150241810193737042085037244080259349498291) (3912268710064908002098907112543350239755871480305150749874154442282815598777754256551019936662918233167179193653802418922342054464266435961836591792070204168601600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G020082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (3912268710064908002098907112543350239755871480305150749874154442282815598777754256551019936662918233167179193653802418922342054464266435961836591792070204168601600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (74620603753374252359369413615099911494367055517294898030741776319176017737917981272716902478464474356978973267627762201735344971928909987675411067811397632000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((111391376972310652679269502436092968048062913420688556140370109863833363539925939388191160689418365086159059211586324594150241810193737042085037244080259349498291 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 3912268710064908002098907112543350239755871480305150749874154442282815598777754256551019936662918233167179193653802418922342054464266435961836591792070204168601600) * (74620603753374252359369413615099911494367055517294898030741776319176017737917981272716902478464474356978973267627762201735344971928909987675411067811397632000000000000000000000 : Int) = (105570744112416856320861089304290354424891085077847709680253978392873428736417586596575856222763709196918364283723076971550189681553544585299210264303871570083805033701097730727 : Int) * 3912268710064908002098907112543350239755871480305150749874154442282815598777754256551019936662918233167179193653802418922342054464266435961836591792070204168601600 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G020082P01LogY * q11EdgeS001G020082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G020082P01LogY * q11EdgeS001G020082P01LogP6) / ((1 : Rat) - (q11EdgeS001G020082P01LogY ^ 2))))) + ((q11EdgeS001G020082P01LogUp - q11EdgeS001G020082P01LogDown) / q11EdgeS001G020082P01LogDown)) + ((q11EdgeS001G020082P01LogK : Rat) * L2.hi)) = N3.frac (105570744112416856320861089304290354424891085077847709680253978392873428736417586596575856222763709196918364283723076971550189681553544585299210264303871570083805033701097730727) (74620603753374252359369413615099911494367055517294898030741776319176017737917981272716902478464474356978973267627762201735344971928909987675411067811397632000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (74620603753374252359369413615099911494367055517294898030741776319176017737917981272716902478464474356978973267627762201735344971928909987675411067811397632000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1555552419384 : Int) * 74620603753374252359369413615099911494367055517294898030741776319176017737917981272716902478464474356978973267627762201735344971928909987675411067811397632000000000000000000000 ≤ (105570744112350894359559757170756122935720275230453645599777503763671042344460260380121523190167144391424257976933384635444101095221243797187026758158958056162734492632369466713 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38390572139704063983296033825623535970497113604835625163901595983309582960235314227410284036045231556352781999009385513938645718003692152273789019548531657518031493451678220288 rfl
  have hInt114 : (105570744112350894359559757170756122935720275230453645599777503763671042344460260380121523190167144391424257976933384635444101095221243797187026758158958056162734492632369466713 : Int) * 1099511627776 < ((1555552419384 : Int)+1) * 74620603753374252359369413615099911494367055517294898030741776319176017737917981272716902478464474356978973267627762201735344971928909987675411067811397632000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36230031613670188376073379789476375523869941912459272866840180335866434777682667045306618442419242800626191268618376687796699253925217835401622048262865974481968506548321779711 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G020082P01LogY * q11EdgeS001G020082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G020082P01LogY * q11EdgeS001G020082P01LogP6) / ((1 : Rat) - (q11EdgeS001G020082P01LogY ^ 2))))) + ((q11EdgeS001G020082P01LogK : Rat) * L2.lo))) = N3.frac (1555552419384) 1099511627776 := root129_rdn_cert (1555552419384 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (74620603753374252359369413615099911494367055517294898030741776319176017737917981272716902478464474356978973267627762201735344971928909987675411067811397632000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1555552419386 : Int)-1) * 74620603753374252359369413615099911494367055517294898030741776319176017737917981272716902478464474356978973267627762201735344971928909987675411067811397632000000000000000000000 < (105570744112416856320861089304290354424891085077847709680253978392873428736417586596575856222763709196918364283723076971550189681553544585299210264303871570083805033701097730727 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36295911828055025003364480685917276288547606932282008361441706028844868204660360793348818752278410552096070101619182294886045930549339103611134185833441020516503749703501873151 rfl
  have hInt118 : (105570744112416856320861089304290354424891085077847709680253978392873428736417586596575856222763709196918364283723076971550189681553544585299210264303871570083805033701097730727 : Int) * 1099511627776 ≤ (1555552419386 : Int) * 74620603753374252359369413615099911494367055517294898030741776319176017737917981272716902478464474356978973267627762201735344971928909987675411067811397632000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38324691925319227356004932929182635205819448585012889669300070290331149533257620479368083726186063804882903166008579906849299041379570884064276881977956611483496250296498126848 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G020082P01LogY * q11EdgeS001G020082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G020082P01LogY * q11EdgeS001G020082P01LogP6) / ((1 : Rat) - (q11EdgeS001G020082P01LogY ^ 2))))) + ((q11EdgeS001G020082P01LogUp - q11EdgeS001G020082P01LogDown) / q11EdgeS001G020082P01LogDown)) + ((q11EdgeS001G020082P01LogK : Rat) * L2.hi))) = N3.frac (1555552419386) 1099511627776 := root129_rup_cert (1555552419386 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G020082P01LogPositive.lo = N3.frac (194444052423) (137438953472) := rfl
  have hBridge121 : q11EdgeS001G020082P01LogPositive.hi = N3.frac (777776209693) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1555552419384 : Int) * 137438953472 = (194444052423 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G020082P01LogY * q11EdgeS001G020082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G020082P01LogY * q11EdgeS001G020082P01LogP6) / ((1 : Rat) - (q11EdgeS001G020082P01LogY ^ 2))))) + ((q11EdgeS001G020082P01LogK : Rat) * L2.lo))) = q11EdgeS001G020082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1555552419386 : Int) * 549755813888 = (777776209693 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G020082P01LogY * q11EdgeS001G020082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G020082P01LogY * q11EdgeS001G020082P01LogP6) / ((1 : Rat) - (q11EdgeS001G020082P01LogY ^ 2))))) + ((q11EdgeS001G020082P01LogUp - q11EdgeS001G020082P01LogDown) / q11EdgeS001G020082P01LogDown)) + ((q11EdgeS001G020082P01LogK : Rat) * L2.hi))) = q11EdgeS001G020082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G020082P01LogValue : QI := ⟨((194444052423 : Rat) / 137438953472), ((777776209693 : Rat) / 549755813888)⟩
theorem q11EdgeS001G020082P01LogValue_exact : logI q11EdgeS001G020082P01LogArgument = q11EdgeS001G020082P01LogValue := by
  refine q11LogI082_exact q11EdgeS001G020082P01LogArgument q11EdgeS001G020082P01LogK q11EdgeS001G020082P01LogPositive q11EdgeS001G020082P01LogValue q11EdgeS001G020082P01LogK_exact q11EdgeS001G020082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G020082P01LogArgument = N3.frac (25833088122865417889233857301262910784201489) (6276983130783885404950521519176500506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6276983130783885404950521519176500506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6276983130783885404950521519176500506249999 rfl
  have hInt7 : (0 : Int) * 6276983130783885404950521519176500506250000 < (25833088122865417889233857301262910784201489 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25833088122865417889233857301262910784201488 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G020082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G020082P01LogPositive.lo = N3.frac (194444052423) (137438953472) := rfl
  have hBridge10 : q11EdgeS001G020082P01LogPositive.hi = N3.frac (777776209693) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G020082P01LogValue.lo = N3.frac (194444052423) (137438953472) := rfl
  have hBridge12 : q11EdgeS001G020082P01LogValue.hi = N3.frac (777776209693) (549755813888) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (194444052423 : Int) * 137438953472 = (194444052423 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS001G020082P01LogPositive.lo = q11EdgeS001G020082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (777776209693 : Int) * 549755813888 = (777776209693 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G020082P01LogPositive.hi = q11EdgeS001G020082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G020082P01AtanMagnitude : Rat := ((5075668744496811148183 : Rat) / 265847548425000000000)
def q11EdgeS001G020082P01AtanReduced : Rat := ((265847548425000000000 : Rat) / 5075668744496811148183)
def q11EdgeS001G020082P01AtanRatio : Rat := ((265847548425000000000 : Rat) / 5075668744496811148183)
def q11EdgeS001G020082P01AtanDown : Rat := ((28794478661 : Rat) / 549755813888)
def q11EdgeS001G020082P01AtanUp : Rat := ((57588957323 : Rat) / 1099511627776)
def q11EdgeS001G020082P01AtanIndex : Nat := 0
theorem q11EdgeS001G020082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G020082P01AtanArgument = q11EdgeS001G020082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS001G020082P01AtanArgument = N3.frac (5075668744496811148183) (265847548425000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (265847548425000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 265847548424999999999 rfl
  have hInt5 : (0 : Int) * 265847548425000000000 ≤ (5075668744496811148183 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5075668744496811148183 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G020082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G020082P01AtanMagnitude = N3.frac (5075668744496811148183) (265847548425000000000) := rfl
  have hInt8 : (265847548425000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (265847548425000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5075668744496811148183 : Int) * 265847548425000000000 = (5075668744496811148183 : Int) * 265847548425000000000 := rfl
  have hBridge11 : q11EdgeS001G020082P01AtanArgument = q11EdgeS001G020082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G020082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS001G020082P01AtanMagnitude = q11EdgeS001G020082P01AtanReduced := by
  have hBridge1 : q11EdgeS001G020082P01AtanMagnitude = N3.frac (5075668744496811148183) (265847548425000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (265847548425000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 265847548424999999999 rfl
  have hInt5 : (1 : Int) * 265847548425000000000 < (5075668744496811148183 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4809821196071811148182 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G020082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (265847548425000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5075668744496811148183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5075668744496811148183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 265847548425000000000 * (5075668744496811148183 : Int) = (265847548425000000000 : Int) * 1 * (5075668744496811148183 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G020082P01AtanMagnitude) = N3.frac (265847548425000000000) (5075668744496811148183) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G020082P01AtanReduced = N3.frac (265847548425000000000) (5075668744496811148183) := rfl
  have hInt14 : (5075668744496811148183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5075668744496811148183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (265847548425000000000 : Int) * 5075668744496811148183 = (265847548425000000000 : Int) * 5075668744496811148183 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G020082P01AtanMagnitude) = q11EdgeS001G020082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G020082P01AtanIndex_exact : atIdx q11EdgeS001G020082P01AtanReduced = q11EdgeS001G020082P01AtanIndex := by
  have hBridge1 : q11EdgeS001G020082P01AtanReduced = N3.frac (265847548425000000000) (5075668744496811148183) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (5075668744496811148183 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5075668744496811148182 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (265847548425000000000 : Int) * 8 < (1 : Int) * 5075668744496811148183 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2948888357096811148182 rfl
  have hBridge13 : q11EdgeS001G020082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G020082P01AtanIndex]
theorem q11EdgeS001G020082P01AtanRatio_exact : (q11EdgeS001G020082P01AtanReduced - (q11EdgeS001G020082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS001G020082P01AtanReduced * ((q11EdgeS001G020082P01AtanIndex : Rat) / 4)) = q11EdgeS001G020082P01AtanRatio := by
  have hBridge1 : q11EdgeS001G020082P01AtanReduced = N3.frac (265847548425000000000) (5075668744496811148183) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G020082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G020082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G020082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G020082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5075668744496811148183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5075668744496811148183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((265847548425000000000 : Int) * 1 - (0 : Int) * 5075668744496811148183) * (5075668744496811148183 : Int) = (265847548425000000000 : Int) * 5075668744496811148183 * 1 := rfl
  have hBridge16 : (q11EdgeS001G020082P01AtanReduced - ((q11EdgeS001G020082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (265847548425000000000) (5075668744496811148183) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5075668744496811148183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (265847548425000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5075668744496811148183 * 1 := rfl
  have hBridge22 : (q11EdgeS001G020082P01AtanReduced * ((q11EdgeS001G020082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G020082P01AtanReduced * ((q11EdgeS001G020082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (5075668744496811148183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5075668744496811148183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (265847548425000000000 : Int) * 1 * (5075668744496811148183 : Int) = (265847548425000000000 : Int) * 5075668744496811148183 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G020082P01AtanReduced - ((q11EdgeS001G020082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G020082P01AtanReduced * ((q11EdgeS001G020082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (265847548425000000000) (5075668744496811148183) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G020082P01AtanRatio = N3.frac (265847548425000000000) (5075668744496811148183) := rfl
  have hInt35 : (5075668744496811148183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (5075668744496811148183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (265847548425000000000 : Int) * 5075668744496811148183 = (265847548425000000000 : Int) * 5075668744496811148183 := rfl
  have hBridge38 : ((q11EdgeS001G020082P01AtanReduced - ((q11EdgeS001G020082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G020082P01AtanReduced * ((q11EdgeS001G020082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G020082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G020082P01AtanDown_exact : rdn q11EdgeS001G020082P01AtanRatio = q11EdgeS001G020082P01AtanDown := by
  have hBridge1 : q11EdgeS001G020082P01AtanRatio = N3.frac (265847548425000000000) (5075668744496811148183) := rfl
  have hInt2 : 0 < (5075668744496811148183 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (57588957322 : Int) * 5075668744496811148183 ≤ (265847548425000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1594555474995395154074 rfl
  have hInt4 : (265847548425000000000 : Int) * 1099511627776 < ((57588957322 : Int)+1) * 5075668744496811148183 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3481113269501415994108 rfl
  have hBridge5 : (rdn q11EdgeS001G020082P01AtanRatio) = N3.frac (57588957322) 1099511627776 := root129_rdn_cert (57588957322 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G020082P01AtanDown = N3.frac (28794478661) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (57588957322 : Int) * 549755813888 = (28794478661 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G020082P01AtanRatio) = q11EdgeS001G020082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G020082P01AtanUp_exact : rup q11EdgeS001G020082P01AtanRatio = q11EdgeS001G020082P01AtanUp := by
  have hBridge1 : q11EdgeS001G020082P01AtanRatio = N3.frac (265847548425000000000) (5075668744496811148183) := rfl
  have hInt2 : 0 < (5075668744496811148183 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((57588957323 : Int)-1) * 5075668744496811148183 < (265847548425000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1594555474995395154073 rfl
  have hInt4 : (265847548425000000000 : Int) * 1099511627776 ≤ (57588957323 : Int) * 5075668744496811148183 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3481113269501415994109 rfl
  have hBridge5 : (rup q11EdgeS001G020082P01AtanRatio) = N3.frac (57588957323) 1099511627776 := root129_rup_cert (57588957323 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G020082P01AtanUp = N3.frac (57588957323) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (57588957323 : Int) * 1099511627776 = (57588957323 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G020082P01AtanRatio) = q11EdgeS001G020082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G020082P01AtanH0 : Rat := ((8729811794172421355380075047531443063415933275697181239361711416917138909570961165483253218272063092665873808361024910877 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS001G020082P01AtanH1 : Rat := ((9621141312069030206463785715046562380578682465977440389281967516551245655608503957538158373276123 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS001G020082P01AtanH2 : Rat := ((19094231761210516659428389632472759178976996339137520087655919624460043117 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS001G020082P01AtanH3 : Rat := ((9023789510257655541114537517290878871767100193999 : Rat) / (693 * 2 ^ 156))
def q11EdgeS001G020082P01AtanH4 : Rat := ((3317083905928001171265695 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G020082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G020082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G020082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G020082P01AtanP1 : Rat := ((829122001358784352921 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G020082P01AtanP2 : Rat := ((687443293137196002371425641742940681232241 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G020082P01AtanP3 : Rat := ((569974359026585414113507361091796035620586942569837516107725961 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G020082P01AtanP4 : Rat := ((472578281279312792332120047595511033132698655339821116456248422412788334446177882081 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G020082P01AtanP5 : Rat := ((391825050372998355136621398695042688209207555612193297640843241575631186688071568522550030405093825908601 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G020082P01AtanP6 : Rat := ((324870769947766889736898607003742647509400119833113376053269422094156820634327381522652401613782858185825368061510634673373521 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G020082P01AtanH6_exact : hsum (-q11EdgeS001G020082P01AtanDown ^ 2) 6 0 = q11EdgeS001G020082P01AtanH6 := by
  have hBridge1 : q11EdgeS001G020082P01AtanDown = N3.frac (28794478661) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28794478661 : Int) * (28794478661 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (829122001358784352921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G020082P01AtanDown * q11EdgeS001G020082P01AtanDown) = N3.frac (829122001358784352921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P01AtanDown ^ 2) = (q11EdgeS001G020082P01AtanDown * q11EdgeS001G020082P01AtanDown) := pow_two q11EdgeS001G020082P01AtanDown
  have hBridge8 : (q11EdgeS001G020082P01AtanDown ^ 2) = N3.frac (829122001358784352921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G020082P01AtanDown ^ 2)) = N3.frac (-829122001358784352921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (829122001358784352921) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G020082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G020082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G020082P01AtanH5_exact : hsum (-q11EdgeS001G020082P01AtanDown ^ 2) 5 1 = q11EdgeS001G020082P01AtanH5 := by
  have hBridge1 : q11EdgeS001G020082P01AtanDown = N3.frac (28794478661) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28794478661 : Int) * (28794478661 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (829122001358784352921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G020082P01AtanDown * q11EdgeS001G020082P01AtanDown) = N3.frac (829122001358784352921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P01AtanDown ^ 2) = (q11EdgeS001G020082P01AtanDown * q11EdgeS001G020082P01AtanDown) := pow_two q11EdgeS001G020082P01AtanDown
  have hBridge8 : (q11EdgeS001G020082P01AtanDown ^ 2) = N3.frac (829122001358784352921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G020082P01AtanDown ^ 2)) = N3.frac (-829122001358784352921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (829122001358784352921) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G020082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G020082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-829122001358784352921 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G020082P01AtanDown ^ 2)) * q11EdgeS001G020082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G020082P01AtanDown ^ 2)) * q11EdgeS001G020082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G020082P01AtanDown ^ 2)) * q11EdgeS001G020082P01AtanH6)) = q11EdgeS001G020082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G020082P01AtanDown ^ 2) 5 0 q11EdgeS001G020082P01AtanH6 q11EdgeS001G020082P01AtanH5 q11EdgeS001G020082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_6b51f1180aa6fed1 : q11EdgeS001G020082P01AtanH4 = N3.frac (3317083905928001171265695) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G020082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082P01AtanH4_exact : hsum (-q11EdgeS001G020082P01AtanDown ^ 2) 4 2 = q11EdgeS001G020082P01AtanH4 := by
  have hBridge1 : q11EdgeS001G020082P01AtanDown = N3.frac (28794478661) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28794478661 : Int) * (28794478661 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (829122001358784352921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G020082P01AtanDown * q11EdgeS001G020082P01AtanDown) = N3.frac (829122001358784352921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P01AtanDown ^ 2) = (q11EdgeS001G020082P01AtanDown * q11EdgeS001G020082P01AtanDown) := pow_two q11EdgeS001G020082P01AtanDown
  have hBridge8 : (q11EdgeS001G020082P01AtanDown ^ 2) = N3.frac (829122001358784352921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G020082P01AtanDown ^ 2)) = N3.frac (-829122001358784352921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (829122001358784352921) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G020082P01AtanH4 = N3.frac (3317083905928001171265695) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_6b51f1180aa6fed1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G020082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-829122001358784352921 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-829122001358784352921 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G020082P01AtanDown ^ 2)) * q11EdgeS001G020082P01AtanH5) = N3.frac (-829122001358784352921) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-829122001358784352921 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3317083905928001171265695 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G020082P01AtanDown ^ 2)) * q11EdgeS001G020082P01AtanH5)) = N3.frac (3317083905928001171265695) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3317083905928001171265695 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3317083905928001171265695 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G020082P01AtanDown ^ 2)) * q11EdgeS001G020082P01AtanH5)) = q11EdgeS001G020082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G020082P01AtanDown ^ 2) 4 1 q11EdgeS001G020082P01AtanH5 q11EdgeS001G020082P01AtanH4 q11EdgeS001G020082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_00139f6242b302d4 : q11EdgeS001G020082P01AtanH3 = N3.frac (9023789510257655541114537517290878871767100193999) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G020082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082P01AtanH3_exact : hsum (-q11EdgeS001G020082P01AtanDown ^ 2) 3 3 = q11EdgeS001G020082P01AtanH3 := by
  have hBridge1 : q11EdgeS001G020082P01AtanDown = N3.frac (28794478661) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28794478661 : Int) * (28794478661 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (829122001358784352921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G020082P01AtanDown * q11EdgeS001G020082P01AtanDown) = N3.frac (829122001358784352921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P01AtanDown ^ 2) = (q11EdgeS001G020082P01AtanDown * q11EdgeS001G020082P01AtanDown) := pow_two q11EdgeS001G020082P01AtanDown
  have hBridge8 : (q11EdgeS001G020082P01AtanDown ^ 2) = N3.frac (829122001358784352921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G020082P01AtanDown ^ 2)) = N3.frac (-829122001358784352921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (829122001358784352921) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G020082P01AtanH3 = N3.frac (9023789510257655541114537517290878871767100193999) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_00139f6242b302d4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G020082P01AtanH4 = N3.frac (3317083905928001171265695) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_6b51f1180aa6fed1
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-829122001358784352921 : Int) * (3317083905928001171265695 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-2750267246758037895823197877303187479140345095 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G020082P01AtanDown ^ 2)) * q11EdgeS001G020082P01AtanH4) = N3.frac (-2750267246758037895823197877303187479140345095) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-2750267246758037895823197877303187479140345095 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9023789510257655541114537517290878871767100193999 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G020082P01AtanDown ^ 2)) * q11EdgeS001G020082P01AtanH4)) = N3.frac (9023789510257655541114537517290878871767100193999) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9023789510257655541114537517290878871767100193999 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9023789510257655541114537517290878871767100193999 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G020082P01AtanDown ^ 2)) * q11EdgeS001G020082P01AtanH4)) = q11EdgeS001G020082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G020082P01AtanDown ^ 2) 3 2 q11EdgeS001G020082P01AtanH4 q11EdgeS001G020082P01AtanH3 q11EdgeS001G020082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_22da6ecfebfd34b8 : q11EdgeS001G020082P01AtanH2 = N3.frac (19094231761210516659428389632472759178976996339137520087655919624460043117) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G020082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082P01AtanH2_exact : hsum (-q11EdgeS001G020082P01AtanDown ^ 2) 2 4 = q11EdgeS001G020082P01AtanH2 := by
  have hBridge1 : q11EdgeS001G020082P01AtanDown = N3.frac (28794478661) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28794478661 : Int) * (28794478661 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (829122001358784352921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G020082P01AtanDown * q11EdgeS001G020082P01AtanDown) = N3.frac (829122001358784352921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P01AtanDown ^ 2) = (q11EdgeS001G020082P01AtanDown * q11EdgeS001G020082P01AtanDown) := pow_two q11EdgeS001G020082P01AtanDown
  have hBridge8 : (q11EdgeS001G020082P01AtanDown ^ 2) = N3.frac (829122001358784352921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G020082P01AtanDown ^ 2)) = N3.frac (-829122001358784352921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (829122001358784352921) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G020082P01AtanH2 = N3.frac (19094231761210516659428389632472759178976996339137520087655919624460043117) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_22da6ecfebfd34b8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G020082P01AtanH3 = N3.frac (9023789510257655541114537517290878871767100193999) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_00139f6242b302d4
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-829122001358784352921 : Int) * (9023789510257655541114537517290878871767100193999 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-7481822418585231868150723551831075043495546343758288650919504782321079 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G020082P01AtanDown ^ 2)) * q11EdgeS001G020082P01AtanH3) = N3.frac (-7481822418585231868150723551831075043495546343758288650919504782321079) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-7481822418585231868150723551831075043495546343758288650919504782321079 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19094231761210516659428389632472759178976996339137520087655919624460043117 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G020082P01AtanDown ^ 2)) * q11EdgeS001G020082P01AtanH3)) = N3.frac (19094231761210516659428389632472759178976996339137520087655919624460043117) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19094231761210516659428389632472759178976996339137520087655919624460043117 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19094231761210516659428389632472759178976996339137520087655919624460043117 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G020082P01AtanDown ^ 2)) * q11EdgeS001G020082P01AtanH3)) = q11EdgeS001G020082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G020082P01AtanDown ^ 2) 2 3 q11EdgeS001G020082P01AtanH3 q11EdgeS001G020082P01AtanH2 q11EdgeS001G020082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_97b14dcbc3644197 : q11EdgeS001G020082P01AtanH1 = N3.frac (9621141312069030206463785715046562380578682465977440389281967516551245655608503957538158373276123) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G020082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082P01AtanH1_exact : hsum (-q11EdgeS001G020082P01AtanDown ^ 2) 1 5 = q11EdgeS001G020082P01AtanH1 := by
  have hBridge1 : q11EdgeS001G020082P01AtanDown = N3.frac (28794478661) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28794478661 : Int) * (28794478661 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (829122001358784352921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G020082P01AtanDown * q11EdgeS001G020082P01AtanDown) = N3.frac (829122001358784352921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P01AtanDown ^ 2) = (q11EdgeS001G020082P01AtanDown * q11EdgeS001G020082P01AtanDown) := pow_two q11EdgeS001G020082P01AtanDown
  have hBridge8 : (q11EdgeS001G020082P01AtanDown ^ 2) = N3.frac (829122001358784352921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G020082P01AtanDown ^ 2)) = N3.frac (-829122001358784352921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (829122001358784352921) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G020082P01AtanH1 = N3.frac (9621141312069030206463785715046562380578682465977440389281967516551245655608503957538158373276123) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_97b14dcbc3644197
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G020082P01AtanH2 = N3.frac (19094231761210516659428389632472759178976996339137520087655919624460043117) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_22da6ecfebfd34b8
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-829122001358784352921 : Int) * (19094231761210516659428389632472759178976996339137520087655919624460043117 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-15831447652263329341878623335596573976488328248864100127536612490409747815870399010752604894757 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G020082P01AtanDown ^ 2)) * q11EdgeS001G020082P01AtanH2) = N3.frac (-15831447652263329341878623335596573976488328248864100127536612490409747815870399010752604894757) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-15831447652263329341878623335596573976488328248864100127536612490409747815870399010752604894757 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9621141312069030206463785715046562380578682465977440389281967516551245655608503957538158373276123 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G020082P01AtanDown ^ 2)) * q11EdgeS001G020082P01AtanH2)) = N3.frac (9621141312069030206463785715046562380578682465977440389281967516551245655608503957538158373276123) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9621141312069030206463785715046562380578682465977440389281967516551245655608503957538158373276123 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9621141312069030206463785715046562380578682465977440389281967516551245655608503957538158373276123 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G020082P01AtanDown ^ 2)) * q11EdgeS001G020082P01AtanH2)) = q11EdgeS001G020082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G020082P01AtanDown ^ 2) 1 4 q11EdgeS001G020082P01AtanH2 q11EdgeS001G020082P01AtanH1 q11EdgeS001G020082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_8351d3af20f34478 : q11EdgeS001G020082P01AtanH0 = N3.frac (8729811794172421355380075047531443063415933275697181239361711416917138909570961165483253218272063092665873808361024910877) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G020082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082P01AtanH0_exact : hsum (-q11EdgeS001G020082P01AtanDown ^ 2) 0 6 = q11EdgeS001G020082P01AtanH0 := by
  have hBridge1 : q11EdgeS001G020082P01AtanDown = N3.frac (28794478661) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28794478661 : Int) * (28794478661 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (829122001358784352921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G020082P01AtanDown * q11EdgeS001G020082P01AtanDown) = N3.frac (829122001358784352921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P01AtanDown ^ 2) = (q11EdgeS001G020082P01AtanDown * q11EdgeS001G020082P01AtanDown) := pow_two q11EdgeS001G020082P01AtanDown
  have hBridge8 : (q11EdgeS001G020082P01AtanDown ^ 2) = N3.frac (829122001358784352921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G020082P01AtanDown ^ 2)) = N3.frac (-829122001358784352921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (829122001358784352921) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G020082P01AtanH0 = N3.frac (8729811794172421355380075047531443063415933275697181239361711416917138909570961165483253218272063092665873808361024910877) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_8351d3af20f34478
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G020082P01AtanH1 = N3.frac (9621141312069030206463785715046562380578682465977440389281967516551245655608503957538158373276123) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_97b14dcbc3644197
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-829122001358784352921 : Int) * (9621141312069030206463785715046562380578682465977440389281967516551245655608503957538158373276123 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-7977099940018354734924885076404733998549704921236213722502128408392350476260259703974466411215799839404014769414605283 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G020082P01AtanDown ^ 2)) * q11EdgeS001G020082P01AtanH1) = N3.frac (-7977099940018354734924885076404733998549704921236213722502128408392350476260259703974466411215799839404014769414605283) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-7977099940018354734924885076404733998549704921236213722502128408392350476260259703974466411215799839404014769414605283 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8729811794172421355380075047531443063415933275697181239361711416917138909570961165483253218272063092665873808361024910877 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G020082P01AtanDown ^ 2)) * q11EdgeS001G020082P01AtanH1)) = N3.frac (8729811794172421355380075047531443063415933275697181239361711416917138909570961165483253218272063092665873808361024910877) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8729811794172421355380075047531443063415933275697181239361711416917138909570961165483253218272063092665873808361024910877 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8729811794172421355380075047531443063415933275697181239361711416917138909570961165483253218272063092665873808361024910877 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G020082P01AtanDown ^ 2)) * q11EdgeS001G020082P01AtanH1)) = q11EdgeS001G020082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G020082P01AtanDown ^ 2) 0 5 q11EdgeS001G020082P01AtanH1 q11EdgeS001G020082P01AtanH0 q11EdgeS001G020082P01AtanH1_exact hBridge33
theorem q11EdgeS001G020082P01AtanP0_exact : (q11EdgeS001G020082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G020082P01AtanP0 := by
  have hBridge1 : q11EdgeS001G020082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G020082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a3cbcbf9fc71b8a4 : q11EdgeS001G020082P01AtanP1 = N3.frac (829122001358784352921) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G020082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082P01AtanP1_exact : (q11EdgeS001G020082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G020082P01AtanP1 := by
  have hBridge1 : q11EdgeS001G020082P01AtanP1 = N3.frac (829122001358784352921) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a3cbcbf9fc71b8a4
  have hBridge2 : q11EdgeS001G020082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G020082P01AtanDown = N3.frac (28794478661) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28794478661 : Int) * (28794478661 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (829122001358784352921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G020082P01AtanDown * q11EdgeS001G020082P01AtanDown) = N3.frac (829122001358784352921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082P01AtanDown ^ 2) = (q11EdgeS001G020082P01AtanDown * q11EdgeS001G020082P01AtanDown) := pow_two q11EdgeS001G020082P01AtanDown
  have hBridge10 : (q11EdgeS001G020082P01AtanDown ^ 2) = N3.frac (829122001358784352921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (829122001358784352921 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (829122001358784352921 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G020082P01AtanP0 * (q11EdgeS001G020082P01AtanDown ^ 2)) = N3.frac (829122001358784352921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (829122001358784352921 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (829122001358784352921 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G020082P01AtanP0 * (q11EdgeS001G020082P01AtanDown ^ 2)) = q11EdgeS001G020082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082P01AtanDown ^ 2) 0 q11EdgeS001G020082P01AtanP0 q11EdgeS001G020082P01AtanP1 q11EdgeS001G020082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_8b3521dda3ce3e6a : q11EdgeS001G020082P01AtanP2 = N3.frac (687443293137196002371425641742940681232241) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G020082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082P01AtanP2_exact : (q11EdgeS001G020082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G020082P01AtanP2 := by
  have hBridge1 : q11EdgeS001G020082P01AtanP2 = N3.frac (687443293137196002371425641742940681232241) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_8b3521dda3ce3e6a
  have hBridge2 : q11EdgeS001G020082P01AtanP1 = N3.frac (829122001358784352921) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a3cbcbf9fc71b8a4
  have hBridge3 : q11EdgeS001G020082P01AtanDown = N3.frac (28794478661) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28794478661 : Int) * (28794478661 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (829122001358784352921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G020082P01AtanDown * q11EdgeS001G020082P01AtanDown) = N3.frac (829122001358784352921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082P01AtanDown ^ 2) = (q11EdgeS001G020082P01AtanDown * q11EdgeS001G020082P01AtanDown) := pow_two q11EdgeS001G020082P01AtanDown
  have hBridge10 : (q11EdgeS001G020082P01AtanDown ^ 2) = N3.frac (829122001358784352921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (829122001358784352921 : Int) * (829122001358784352921 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (687443293137196002371425641742940681232241 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G020082P01AtanP1 * (q11EdgeS001G020082P01AtanDown ^ 2)) = N3.frac (687443293137196002371425641742940681232241) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (687443293137196002371425641742940681232241 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (687443293137196002371425641742940681232241 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G020082P01AtanP1 * (q11EdgeS001G020082P01AtanDown ^ 2)) = q11EdgeS001G020082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082P01AtanDown ^ 2) 1 q11EdgeS001G020082P01AtanP1 q11EdgeS001G020082P01AtanP2 q11EdgeS001G020082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_83edf0586b1dd699 : q11EdgeS001G020082P01AtanP3 = N3.frac (569974359026585414113507361091796035620586942569837516107725961) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G020082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082P01AtanP3_exact : (q11EdgeS001G020082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G020082P01AtanP3 := by
  have hBridge1 : q11EdgeS001G020082P01AtanP3 = N3.frac (569974359026585414113507361091796035620586942569837516107725961) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_83edf0586b1dd699
  have hBridge2 : q11EdgeS001G020082P01AtanP2 = N3.frac (687443293137196002371425641742940681232241) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_8b3521dda3ce3e6a
  have hBridge3 : q11EdgeS001G020082P01AtanDown = N3.frac (28794478661) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28794478661 : Int) * (28794478661 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (829122001358784352921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G020082P01AtanDown * q11EdgeS001G020082P01AtanDown) = N3.frac (829122001358784352921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082P01AtanDown ^ 2) = (q11EdgeS001G020082P01AtanDown * q11EdgeS001G020082P01AtanDown) := pow_two q11EdgeS001G020082P01AtanDown
  have hBridge10 : (q11EdgeS001G020082P01AtanDown ^ 2) = N3.frac (829122001358784352921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (687443293137196002371425641742940681232241 : Int) * (829122001358784352921 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (569974359026585414113507361091796035620586942569837516107725961 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G020082P01AtanP2 * (q11EdgeS001G020082P01AtanDown ^ 2)) = N3.frac (569974359026585414113507361091796035620586942569837516107725961) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (569974359026585414113507361091796035620586942569837516107725961 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (569974359026585414113507361091796035620586942569837516107725961 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G020082P01AtanP2 * (q11EdgeS001G020082P01AtanDown ^ 2)) = q11EdgeS001G020082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082P01AtanDown ^ 2) 2 q11EdgeS001G020082P01AtanP2 q11EdgeS001G020082P01AtanP3 q11EdgeS001G020082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_0d646edf2405f79e : q11EdgeS001G020082P01AtanP4 = N3.frac (472578281279312792332120047595511033132698655339821116456248422412788334446177882081) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G020082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082P01AtanP4_exact : (q11EdgeS001G020082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G020082P01AtanP4 := by
  have hBridge1 : q11EdgeS001G020082P01AtanP4 = N3.frac (472578281279312792332120047595511033132698655339821116456248422412788334446177882081) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_0d646edf2405f79e
  have hBridge2 : q11EdgeS001G020082P01AtanP3 = N3.frac (569974359026585414113507361091796035620586942569837516107725961) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_83edf0586b1dd699
  have hBridge3 : q11EdgeS001G020082P01AtanDown = N3.frac (28794478661) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28794478661 : Int) * (28794478661 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (829122001358784352921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G020082P01AtanDown * q11EdgeS001G020082P01AtanDown) = N3.frac (829122001358784352921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082P01AtanDown ^ 2) = (q11EdgeS001G020082P01AtanDown * q11EdgeS001G020082P01AtanDown) := pow_two q11EdgeS001G020082P01AtanDown
  have hBridge10 : (q11EdgeS001G020082P01AtanDown ^ 2) = N3.frac (829122001358784352921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (569974359026585414113507361091796035620586942569837516107725961 : Int) * (829122001358784352921 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (472578281279312792332120047595511033132698655339821116456248422412788334446177882081 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G020082P01AtanP3 * (q11EdgeS001G020082P01AtanDown ^ 2)) = N3.frac (472578281279312792332120047595511033132698655339821116456248422412788334446177882081) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (472578281279312792332120047595511033132698655339821116456248422412788334446177882081 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (472578281279312792332120047595511033132698655339821116456248422412788334446177882081 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G020082P01AtanP3 * (q11EdgeS001G020082P01AtanDown ^ 2)) = q11EdgeS001G020082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082P01AtanDown ^ 2) 3 q11EdgeS001G020082P01AtanP3 q11EdgeS001G020082P01AtanP4 q11EdgeS001G020082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_be012898a17d6c12 : q11EdgeS001G020082P01AtanP5 = N3.frac (391825050372998355136621398695042688209207555612193297640843241575631186688071568522550030405093825908601) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G020082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082P01AtanP5_exact : (q11EdgeS001G020082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G020082P01AtanP5 := by
  have hBridge1 : q11EdgeS001G020082P01AtanP5 = N3.frac (391825050372998355136621398695042688209207555612193297640843241575631186688071568522550030405093825908601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_be012898a17d6c12
  have hBridge2 : q11EdgeS001G020082P01AtanP4 = N3.frac (472578281279312792332120047595511033132698655339821116456248422412788334446177882081) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_0d646edf2405f79e
  have hBridge3 : q11EdgeS001G020082P01AtanDown = N3.frac (28794478661) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28794478661 : Int) * (28794478661 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (829122001358784352921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G020082P01AtanDown * q11EdgeS001G020082P01AtanDown) = N3.frac (829122001358784352921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082P01AtanDown ^ 2) = (q11EdgeS001G020082P01AtanDown * q11EdgeS001G020082P01AtanDown) := pow_two q11EdgeS001G020082P01AtanDown
  have hBridge10 : (q11EdgeS001G020082P01AtanDown ^ 2) = N3.frac (829122001358784352921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (472578281279312792332120047595511033132698655339821116456248422412788334446177882081 : Int) * (829122001358784352921 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (391825050372998355136621398695042688209207555612193297640843241575631186688071568522550030405093825908601 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G020082P01AtanP4 * (q11EdgeS001G020082P01AtanDown ^ 2)) = N3.frac (391825050372998355136621398695042688209207555612193297640843241575631186688071568522550030405093825908601) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (391825050372998355136621398695042688209207555612193297640843241575631186688071568522550030405093825908601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (391825050372998355136621398695042688209207555612193297640843241575631186688071568522550030405093825908601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G020082P01AtanP4 * (q11EdgeS001G020082P01AtanDown ^ 2)) = q11EdgeS001G020082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082P01AtanDown ^ 2) 4 q11EdgeS001G020082P01AtanP4 q11EdgeS001G020082P01AtanP5 q11EdgeS001G020082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c6c628ce65b6ff95 : q11EdgeS001G020082P01AtanP6 = N3.frac (324870769947766889736898607003742647509400119833113376053269422094156820634327381522652401613782858185825368061510634673373521) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G020082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082P01AtanP6_exact : (q11EdgeS001G020082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G020082P01AtanP6 := by
  have hBridge1 : q11EdgeS001G020082P01AtanP6 = N3.frac (324870769947766889736898607003742647509400119833113376053269422094156820634327381522652401613782858185825368061510634673373521) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_c6c628ce65b6ff95
  have hBridge2 : q11EdgeS001G020082P01AtanP5 = N3.frac (391825050372998355136621398695042688209207555612193297640843241575631186688071568522550030405093825908601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_be012898a17d6c12
  have hBridge3 : q11EdgeS001G020082P01AtanDown = N3.frac (28794478661) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28794478661 : Int) * (28794478661 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (829122001358784352921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G020082P01AtanDown * q11EdgeS001G020082P01AtanDown) = N3.frac (829122001358784352921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082P01AtanDown ^ 2) = (q11EdgeS001G020082P01AtanDown * q11EdgeS001G020082P01AtanDown) := pow_two q11EdgeS001G020082P01AtanDown
  have hBridge10 : (q11EdgeS001G020082P01AtanDown ^ 2) = N3.frac (829122001358784352921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (391825050372998355136621398695042688209207555612193297640843241575631186688071568522550030405093825908601 : Int) * (829122001358784352921 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (324870769947766889736898607003742647509400119833113376053269422094156820634327381522652401613782858185825368061510634673373521 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G020082P01AtanP5 * (q11EdgeS001G020082P01AtanDown ^ 2)) = N3.frac (324870769947766889736898607003742647509400119833113376053269422094156820634327381522652401613782858185825368061510634673373521) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (324870769947766889736898607003742647509400119833113376053269422094156820634327381522652401613782858185825368061510634673373521 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (324870769947766889736898607003742647509400119833113376053269422094156820634327381522652401613782858185825368061510634673373521 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G020082P01AtanP5 * (q11EdgeS001G020082P01AtanDown ^ 2)) = q11EdgeS001G020082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082P01AtanDown ^ 2) 5 q11EdgeS001G020082P01AtanP5 q11EdgeS001G020082P01AtanP6 q11EdgeS001G020082P01AtanP5_exact hBridge19
def q11EdgeS001G020082P01AtanSeries : QI := ⟨((75972035492348238829408678473008338678935660375193130175236265046256903465258163552088051594896460995254203142067754044886691008280410189593034421383408463 : Rat) / (3465 * 2 ^ 507)), ((75972035493668661141122778244719308043723441267903906307530856028395702108046355752719609827435292587904979228152248020156538805520542388178198161477129393 : Rat) / (3465 * 2 ^ 507))⟩
def q11EdgeS001G020082P01AtanShifted : QI := ⟨((75972035492348238829408678473008338678935660375193130175236265046256903465258163552088051594896460995254203142067754044886691008280410189593034421383408463 : Rat) / (3465 * 2 ^ 507)), ((75972035493668661141122778244719308043723441267903906307530856028395702108046355752719609827435292587904979228152248020156538805520542388178198161477129393 : Rat) / (3465 * 2 ^ 507))⟩
def q11EdgeS001G020082P01AtanPositive : QI := ⟨((42048118225995200928219727334956182362925117588556898868411812781952793165282932414353679782132657867226500301817780621723847596559803348064094326361765416064131365933267 : Rat) / (66089630126953125 * 2 ^ 507)), ((42048118226020385985268013215689318608189724643541862476433553054158983257750170633395915052431536305900662515006455911529596614427109283200034953044235287158550107975469 : Rat) / (66089630126953125 * 2 ^ 507))⟩
def q11EdgeS001G020082P01AtanValue : QI := ⟨((1669572444269 : Rat) / 1099511627776), ((1669572444271 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_00f372b982815346 : q11EdgeS001G020082P01AtanSeries.lo = N3.frac (75972035492348238829408678473008338678935660375193130175236265046256903465258163552088051594896460995254203142067754044886691008280410189593034421383408463) (((3465 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G020082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_853addc75ef7e52a : q11EdgeS001G020082P01AtanSeries.hi = N3.frac (75972035493668661141122778244719308043723441267903906307530856028395702108046355752719609827435292587904979228152248020156538805520542388178198161477129393) (((3465 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G020082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082P01AtanSeries_exact : atser q11EdgeS001G020082P01AtanRatio = q11EdgeS001G020082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G020082P01AtanRatio q11EdgeS001G020082P01AtanDown q11EdgeS001G020082P01AtanUp q11EdgeS001G020082P01AtanH0 q11EdgeS001G020082P01AtanP6 q11EdgeS001G020082P01AtanSeries
    q11EdgeS001G020082P01AtanDown_exact q11EdgeS001G020082P01AtanUp_exact q11EdgeS001G020082P01AtanH0_exact q11EdgeS001G020082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G020082P01AtanDown = N3.frac (28794478661) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G020082P01AtanUp = N3.frac (57588957323) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G020082P01AtanH0 = N3.frac (8729811794172421355380075047531443063415933275697181239361711416917138909570961165483253218272063092665873808361024910877) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_8351d3af20f34478
  have hBridge7 : q11EdgeS001G020082P01AtanP6 = N3.frac (324870769947766889736898607003742647509400119833113376053269422094156820634327381522652401613782858185825368061510634673373521) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_c6c628ce65b6ff95
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (28794478661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28794478661 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G020082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (28794478661 : Int) * (8729811794172421355380075047531443063415933275697181239361711416917138909570961165483253218272063092665873808361024910877 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (251370379421843910872192268500722698016066560474462315094650332654860630736813849944767224546394496014213168977770335180337203295697 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G020082P01AtanDown * q11EdgeS001G020082P01AtanH0) = N3.frac (251370379421843910872192268500722698016066560474462315094650332654860630736813849944767224546394496014213168977770335180337203295697) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (28794478661 : Int) * (324870769947766889736898607003742647509400119833113376053269422094156820634327381522652401613782858185825368061510634673373521 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (9354484452843613791131466843689892810845066547445425987959534773774000504542744271342020266388472473519337733319638905527020555316935381 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G020082P01AtanDown * q11EdgeS001G020082P01AtanP6) = N3.frac (9354484452843613791131466843689892810845066547445425987959534773774000504542744271342020266388472473519337733319638905527020555316935381) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (9354484452843613791131466843689892810845066547445425987959534773774000504542744271342020266388472473519337733319638905527020555316935381 : Int) * 1 * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (719575727141816445471651295668453293141928195957340460612271905674923115734057251641693866645267113347641364101510685040540042716687337 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G020082P01AtanDown * q11EdgeS001G020082P01AtanP6) / (13 : Rat)) = N3.frac (719575727141816445471651295668453293141928195957340460612271905674923115734057251641693866645267113347641364101510685040540042716687337) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : ((251370379421843910872192268500722698016066560474462315094650332654860630736813849944767224546394496014213168977770335180337203295697 : Int) * ((1 * 2 ^ 507 : Nat) : Int) - (719575727141816445471651295668453293141928195957340460612271905674923115734057251641693866645267113347641364101510685040540042716687337 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((3465 * 2 ^ 507 : Nat) : Int) : Int) = (75972035492348238829408678473008338678935660375193130175236265046256903465258163552088051594896460995254203142067754044886691008280410189593034421383408463 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G020082P01AtanDown * q11EdgeS001G020082P01AtanH0) - ((q11EdgeS001G020082P01AtanDown * q11EdgeS001G020082P01AtanP6) / (13 : Rat))) = N3.frac (75972035492348238829408678473008338678935660375193130175236265046256903465258163552088051594896460995254203142067754044886691008280410189593034421383408463) (((3465 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt37 : ((251370379421843910872192268500722698016066560474462315094650332654860630736813849944767224546394496014213168977770335180337203295697 : Int) * ((1 * 2 ^ 507 : Nat) : Int) + (719575727141816445471651295668453293141928195957340460612271905674923115734057251641693866645267113347641364101510685040540042716687337 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((3465 * 2 ^ 507 : Nat) : Int) : Int) = (75972035492348243816068467565796305797479139357574451648798663030626295508302469879305243631913214872192698993768849544041344231749457520535530448026653873 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G020082P01AtanDown * q11EdgeS001G020082P01AtanH0) + ((q11EdgeS001G020082P01AtanDown * q11EdgeS001G020082P01AtanP6) / (13 : Rat))) = N3.frac (75972035492348243816068467565796305797479139357574451648798663030626295508302469879305243631913214872192698993768849544041344231749457520535530448026653873) (((3465 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((57588957323 : Int) * 549755813888 - (28794478661 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G020082P01AtanUp - q11EdgeS001G020082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt47 : ((75972035492348243816068467565796305797479139357574451648798663030626295508302469879305243631913214872192698993768849544041344231749457520535530448026653873 : Int) * 1099511627776 + (1 : Int) * ((3465 * 2 ^ 507 : Nat) : Int)) * (((3465 * 2 ^ 507 : Nat) : Int) : Int) = (75972035493668661141122778244719308043723441267903906307530856028395702108046355752719609827435292587904979228152248020156538805520542388178198161477129393 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G020082P01AtanDown * q11EdgeS001G020082P01AtanH0) + ((q11EdgeS001G020082P01AtanDown * q11EdgeS001G020082P01AtanP6) / (13 : Rat))) + (q11EdgeS001G020082P01AtanUp - q11EdgeS001G020082P01AtanDown)) = N3.frac (75972035493668661141122778244719308043723441267903906307530856028395702108046355752719609827435292587904979228152248020156538805520542388178198161477129393) (((3465 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G020082P01AtanSeries.lo = N3.frac (75972035492348238829408678473008338678935660375193130175236265046256903465258163552088051594896460995254203142067754044886691008280410189593034421383408463) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_00f372b982815346
  have hBridge52 : q11EdgeS001G020082P01AtanSeries.hi = N3.frac (75972035493668661141122778244719308043723441267903906307530856028395702108046355752719609827435292587904979228152248020156538805520542388178198161477129393) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_853addc75ef7e52a
  have hInt53 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt54 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt55 : (75972035492348238829408678473008338678935660375193130175236265046256903465258163552088051594896460995254203142067754044886691008280410189593034421383408463 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) = (75972035492348238829408678473008338678935660375193130175236265046256903465258163552088051594896460995254203142067754044886691008280410189593034421383408463 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G020082P01AtanDown * q11EdgeS001G020082P01AtanH0) - ((q11EdgeS001G020082P01AtanDown * q11EdgeS001G020082P01AtanP6) / (13 : Rat))) = q11EdgeS001G020082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt58 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt59 : (75972035493668661141122778244719308043723441267903906307530856028395702108046355752719609827435292587904979228152248020156538805520542388178198161477129393 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) = (75972035493668661141122778244719308043723441267903906307530856028395702108046355752719609827435292587904979228152248020156538805520542388178198161477129393 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G020082P01AtanDown * q11EdgeS001G020082P01AtanH0) + ((q11EdgeS001G020082P01AtanDown * q11EdgeS001G020082P01AtanP6) / (13 : Rat))) + (q11EdgeS001G020082P01AtanUp - q11EdgeS001G020082P01AtanDown)) = q11EdgeS001G020082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_dd993320974cab51 : q11EdgeS001G020082P01AtanShifted.lo = N3.frac (75972035492348238829408678473008338678935660375193130175236265046256903465258163552088051594896460995254203142067754044886691008280410189593034421383408463) (((3465 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G020082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_72fab3e9d856e880 : q11EdgeS001G020082P01AtanShifted.hi = N3.frac (75972035493668661141122778244719308043723441267903906307530856028395702108046355752719609827435292587904979228152248020156538805520542388178198161477129393) (((3465 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G020082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082P01AtanShifted_exact : atanS q11EdgeS001G020082P01AtanReduced = q11EdgeS001G020082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G020082P01AtanReduced q11EdgeS001G020082P01AtanRatio q11EdgeS001G020082P01AtanIndex q11EdgeS001G020082P01AtanSeries q11EdgeS001G020082P01AtanShifted
    q11EdgeS001G020082P01AtanIndex_exact q11EdgeS001G020082P01AtanRatio_exact q11EdgeS001G020082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G020082P01AtanSeries.lo = N3.frac (75972035492348238829408678473008338678935660375193130175236265046256903465258163552088051594896460995254203142067754044886691008280410189593034421383408463) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_00f372b982815346
  have hBridge5 : q11EdgeS001G020082P01AtanSeries.hi = N3.frac (75972035493668661141122778244719308043723441267903906307530856028395702108046355752719609827435292587904979228152248020156538805520542388178198161477129393) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_853addc75ef7e52a
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt8 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt9 : ((0 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) + (75972035492348238829408678473008338678935660375193130175236265046256903465258163552088051594896460995254203142067754044886691008280410189593034421383408463 : Int) * 1) * (((3465 * 2 ^ 507 : Nat) : Int) : Int) = (75972035492348238829408678473008338678935660375193130175236265046256903465258163552088051594896460995254203142067754044886691008280410189593034421383408463 : Int) * 1 * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G020082P01AtanSeries.lo) = N3.frac (75972035492348238829408678473008338678935660375193130175236265046256903465258163552088051594896460995254203142067754044886691008280410189593034421383408463) (((3465 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt13 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : ((0 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) + (75972035493668661141122778244719308043723441267903906307530856028395702108046355752719609827435292587904979228152248020156538805520542388178198161477129393 : Int) * 1) * (((3465 * 2 ^ 507 : Nat) : Int) : Int) = (75972035493668661141122778244719308043723441267903906307530856028395702108046355752719609827435292587904979228152248020156538805520542388178198161477129393 : Int) * 1 * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G020082P01AtanSeries.hi) = N3.frac (75972035493668661141122778244719308043723441267903906307530856028395702108046355752719609827435292587904979228152248020156538805520542388178198161477129393) (((3465 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G020082P01AtanShifted.lo = N3.frac (75972035492348238829408678473008338678935660375193130175236265046256903465258163552088051594896460995254203142067754044886691008280410189593034421383408463) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_dd993320974cab51
  have hBridge17 : q11EdgeS001G020082P01AtanShifted.hi = N3.frac (75972035493668661141122778244719308043723441267903906307530856028395702108046355752719609827435292587904979228152248020156538805520542388178198161477129393) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_72fab3e9d856e880
  have hInt18 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt19 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt20 : (75972035492348238829408678473008338678935660375193130175236265046256903465258163552088051594896460995254203142067754044886691008280410189593034421383408463 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) = (75972035492348238829408678473008338678935660375193130175236265046256903465258163552088051594896460995254203142067754044886691008280410189593034421383408463 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G020082P01AtanSeries.lo) = q11EdgeS001G020082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt24 : (75972035493668661141122778244719308043723441267903906307530856028395702108046355752719609827435292587904979228152248020156538805520542388178198161477129393 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) = (75972035493668661141122778244719308043723441267903906307530856028395702108046355752719609827435292587904979228152248020156538805520542388178198161477129393 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G020082P01AtanSeries.hi) = q11EdgeS001G020082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G020082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_deb314531e18f6c2 : q11EdgeS001G020082P01AtanPositive.lo = N3.frac (42048118225995200928219727334956182362925117588556898868411812781952793165282932414353679782132657867226500301817780621723847596559803348064094326361765416064131365933267) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G020082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_971be3071b011890 : q11EdgeS001G020082P01AtanPositive.hi = N3.frac (42048118226020385985268013215689318608189724643541862476433553054158983257750170633395915052431536305900662515006455911529596614427109283200034953044235287158550107975469) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G020082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082P01AtanPositive_exact : atanP q11EdgeS001G020082P01AtanMagnitude = q11EdgeS001G020082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G020082P01AtanMagnitude q11EdgeS001G020082P01AtanReduced q11EdgeS001G020082P01AtanShifted q11EdgeS001G020082P01AtanPositive
    q11EdgeS001G020082P01AtanReduced_exact q11EdgeS001G020082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G020082P01AtanMagnitude = N3.frac (5075668744496811148183) (265847548425000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (265847548425000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 265847548424999999999 rfl
  have hInt7 : (1 : Int) * 265847548425000000000 < (5075668744496811148183 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4809821196071811148182 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G020082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G020082P01AtanShifted.lo = N3.frac (75972035492348238829408678473008338678935660375193130175236265046256903465258163552088051594896460995254203142067754044886691008280410189593034421383408463) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_dd993320974cab51
  have hBridge24 : q11EdgeS001G020082P01AtanShifted.hi = N3.frac (75972035493668661141122778244719308043723441267903906307530856028395702108046355752719609827435292587904979228152248020156538805520542388178198161477129393) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_72fab3e9d856e880
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt33 : ((157079632679489661923 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) - (75972035493668661141122778244719308043723441267903906307530856028395702108046355752719609827435292587904979228152248020156538805520542388178198161477129393 : Int) * 100000000000000000000) * (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) = (42048118225995200928219727334956182362925117588556898868411812781952793165282932414353679782132657867226500301817780621723847596559803348064094326361765416064131365933267 : Int) * 100000000000000000000 * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G020082P01AtanShifted.hi) = N3.frac (42048118225995200928219727334956182362925117588556898868411812781952793165282932414353679782132657867226500301817780621723847596559803348064094326361765416064131365933267) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt42 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt43 : ((314159265358979323847 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) - (75972035492348238829408678473008338678935660375193130175236265046256903465258163552088051594896460995254203142067754044886691008280410189593034421383408463 : Int) * 200000000000000000000) * (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) = (42048118226020385985268013215689318608189724643541862476433553054158983257750170633395915052431536305900662515006455911529596614427109283200034953044235287158550107975469 : Int) * 200000000000000000000 * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G020082P01AtanShifted.lo) = N3.frac (42048118226020385985268013215689318608189724643541862476433553054158983257750170633395915052431536305900662515006455911529596614427109283200034953044235287158550107975469) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G020082P01AtanPositive.lo = N3.frac (42048118225995200928219727334956182362925117588556898868411812781952793165282932414353679782132657867226500301817780621723847596559803348064094326361765416064131365933267) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_deb314531e18f6c2
  have hBridge46 : q11EdgeS001G020082P01AtanPositive.hi = N3.frac (42048118226020385985268013215689318608189724643541862476433553054158983257750170633395915052431536305900662515006455911529596614427109283200034953044235287158550107975469) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_971be3071b011890
  have hInt47 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt48 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt49 : (42048118225995200928219727334956182362925117588556898868411812781952793165282932414353679782132657867226500301817780621723847596559803348064094326361765416064131365933267 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) = (42048118225995200928219727334956182362925117588556898868411812781952793165282932414353679782132657867226500301817780621723847596559803348064094326361765416064131365933267 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G020082P01AtanShifted.hi) = q11EdgeS001G020082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt52 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt53 : (42048118226020385985268013215689318608189724643541862476433553054158983257750170633395915052431536305900662515006455911529596614427109283200034953044235287158550107975469 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) = (42048118226020385985268013215689318608189724643541862476433553054158983257750170633395915052431536305900662515006455911529596614427109283200034953044235287158550107975469 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G020082P01AtanShifted.lo) = q11EdgeS001G020082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G020082P01AtanValue_exact : atanI q11EdgeS001G020082P01AtanArgument = q11EdgeS001G020082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G020082P01AtanArgument q11EdgeS001G020082P01AtanMagnitude q11EdgeS001G020082P01AtanPositive q11EdgeS001G020082P01AtanValue
    q11EdgeS001G020082P01AtanMagnitude_exact q11EdgeS001G020082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G020082P01AtanArgument = N3.frac (5075668744496811148183) (265847548425000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (265847548425000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 265847548424999999999 rfl
  have hInt7 : (0 : Int) * 265847548425000000000 ≤ (5075668744496811148183 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5075668744496811148183 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G020082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G020082P01AtanPositive.lo = N3.frac (42048118225995200928219727334956182362925117588556898868411812781952793165282932414353679782132657867226500301817780621723847596559803348064094326361765416064131365933267) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_deb314531e18f6c2
  have hBridge10 : q11EdgeS001G020082P01AtanPositive.hi = N3.frac (42048118226020385985268013215689318608189724643541862476433553054158983257750170633395915052431536305900662515006455911529596614427109283200034953044235287158550107975469) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_971be3071b011890
  have hInt11 : 0 < ((66089630126953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt12 : (1669572444269 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) ≤ (42048118225995200928219727334956182362925117588556898868411812781952793165282932414353679782132657867226500301817780621723847596559803348064094326361765416064131365933267 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 20908962816945706270963859497832549064171458190106603937530699881015164239600464667059170160314766983982460829055561750440267820891359122962393663917377364784712559624192 rfl
  have hInt13 : (42048118225995200928219727334956182362925117588556898868411812781952793165282932414353679782132657867226500301817780621723847596559803348064094326361765416064131365933267 : Int) * 1099511627776 < ((1669572444269 : Int)+1) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 6782195523777271218283460569324753334340906774588756159050366013645733232426384289655993096299632196993667980763763557291513902574199683018522713273022635215287440375807 rfl
  have hBridge14 : (rdn q11EdgeS001G020082P01AtanPositive.lo) = N3.frac (1669572444269) 1099511627776 := root129_rdn_cert (1669572444269 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((66089630126953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt16 : ((1669572444271 : Int)-1) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) < (42048118226020385985268013215689318608189724643541862476433553054158983257750170633395915052431536305900662515006455911529596614427109283200034953044235287158550107975469 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 20909067547014959337204968723148121533189965085516901730671033258291316937860957450223185037477854099157435322663877920903342810529750601513463937828219016168480067026943 rfl
  have hInt17 : (42048118226020385985268013215689318608189724643541862476433553054158983257750170633395915052431536305900662515006455911529596614427109283200034953044235287158550107975469 : Int) * 1099511627776 ≤ (1669572444271 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 6782090793708018152042351344009180865322399879178458365910032636369580534165891506491978219136545081818693487155447386828438912935808204467452439362180983831519932973056 rfl
  have hBridge18 : (rup q11EdgeS001G020082P01AtanPositive.hi) = N3.frac (1669572444271) 1099511627776 := root129_rup_cert (1669572444271 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G020082P01AtanValue.lo = N3.frac (1669572444269) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G020082P01AtanValue.hi = N3.frac (1669572444271) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1669572444269 : Int) * 1099511627776 = (1669572444269 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G020082P01AtanPositive.lo) = q11EdgeS001G020082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1669572444271 : Int) * 1099511627776 = (1669572444271 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G020082P01AtanPositive.hi) = q11EdgeS001G020082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G020082P01 : EV := ⟨⟨((-14832649283 : Rat) / 34359738368), ((-474644777053 : Rat) / 1099511627776)⟩, ⟨((194444052423 : Rat) / 274877906944), ((777776209693 : Rat) / 1099511627776)⟩, ⟨((1669572444269 : Rat) / 1099511627776), ((1669572444271 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G020082P01AtU_exact : edge q11EdgeS001G020082P01U q11EdgeS001G020082Y = q11EdgeS001G020082P01 := by
  refine q11Edge082_exact q11EdgeS001G020082P01U q11EdgeS001G020082Y q11EdgeS001G020082P01LogArgument q11EdgeS001G020082P01AtanArgument q11EdgeS001G020082P01LogValue q11EdgeS001G020082P01AtanValue q11EdgeS001G020082P01
    q11EdgeS001G020082P01LogArgument_exact q11EdgeS001G020082P01AtanArgument_exact q11EdgeS001G020082P01LogValue_exact q11EdgeS001G020082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G020082P01U = N3.frac (5075668744496811148183) (2505390813981700022500) := rfl
  have hBridge5 : q11EdgeS001G020082Y = N3.frac (106339019370000000) (1002156325592680009) := rfl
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
  have hInt17 : 0 < (2505390813981700022500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2505390813981700022499 rfl
  have hInt18 : (0 : Int) * 2505390813981700022500 ≤ (5075668744496811148183 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5075668744496811148183 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G020082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1002156325592680009 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1002156325592680008 rfl
  have hInt22 : (0 : Int) * 1002156325592680009 ≤ (106339019370000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 106339019370000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G020082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G020082P01LogValue.lo = N3.frac (194444052423) (137438953472) := rfl
  have hBridge25 : q11EdgeS001G020082P01LogValue.hi = N3.frac (777776209693) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (194444052423 : Int) * (274877906944 : Int) = (194444052423 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082P01LogValue.lo) = N3.frac (194444052423) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (777776209693 : Int) * (1099511627776 : Int) = (777776209693 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082P01LogValue.hi) = N3.frac (777776209693) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G020082P01AtanValue.lo = N3.frac (1669572444269) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G020082P01AtanValue.hi = N3.frac (1669572444271) (1099511627776) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((194444052423 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-80433854521 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082P01LogValue.lo) - (1 : Rat)) = N3.frac (-80433854521) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2505390813981700022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (688676583024014152903677706240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5075668744496811148183 : Int) * (-80433854521 : Int) * (688676583024014152903677706240000 : Int) = (-408255601391643227241362395485343 : Int) * 2505390813981700022500 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS001G020082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082P01LogValue.lo) - (1 : Rat))) = N3.frac (-408255601391643227241362395485343) (688676583024014152903677706240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1002156325592680009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8608457287800176911295971328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (106339019370000000 : Int) * (1669572444269 : Int) * (8608457287800176911295971328 : Int) = (1387036691333901847582265625 : Int) * 1002156325592680009 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G020082Y * q11EdgeS001G020082P01AtanValue.lo) = N3.frac (1387036691333901847582265625) (8608457287800176911295971328) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (688676583024014152903677706240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8608457287800176911295971328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (688676583024014152903677706240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-408255601391643227241362395485343 : Int) * 8608457287800176911295971328 + (1387036691333901847582265625 : Int) * 688676583024014152903677706240000) * (688676583024014152903677706240000 : Int) = (-297292666084931079434781145485343 : Int) * 688676583024014152903677706240000 * 8608457287800176911295971328 := rfl
  have hBridge57 : ((q11EdgeS001G020082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G020082Y * q11EdgeS001G020082P01AtanValue.lo)) = N3.frac (-297292666084931079434781145485343) (688676583024014152903677706240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((777776209693 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-321735418083 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082P01LogValue.hi) - (1 : Rat)) = N3.frac (-321735418083) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2505390813981700022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2754706332096056611614710824960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5075668744496811148183 : Int) * (-321735418083 : Int) * (2754706332096056611614710824960000 : Int) = (-1633022405561497240220952770793189 : Int) * 2505390813981700022500 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G020082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082P01LogValue.hi) - (1 : Rat))) = N3.frac (-1633022405561497240220952770793189) (2754706332096056611614710824960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1002156325592680009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8608457287800176911295971328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (106339019370000000 : Int) * (1669572444271 : Int) * (8608457287800176911295971328 : Int) = (1387036691335563394759921875 : Int) * 1002156325592680009 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G020082Y * q11EdgeS001G020082P01AtanValue.hi) = N3.frac (1387036691335563394759921875) (8608457287800176911295971328) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2754706332096056611614710824960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8608457287800176911295971328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2754706332096056611614710824960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1633022405561497240220952770793189 : Int) * 8608457287800176911295971328 + (1387036691335563394759921875 : Int) * 2754706332096056611614710824960000) * (2754706332096056611614710824960000 : Int) = (-1189170664334116953897777770793189 : Int) * 2754706332096056611614710824960000 * 8608457287800176911295971328 := rfl
  have hBridge77 : ((q11EdgeS001G020082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G020082Y * q11EdgeS001G020082P01AtanValue.hi)) = N3.frac (-1189170664334116953897777770793189) (2754706332096056611614710824960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (688676583024014152903677706240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-474644777056 : Int) * 688676583024014152903677706240000 ≤ (-297292666084931079434781145485343 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 211671685045824617858904549752832 rfl
  have hInt80 : (-297292666084931079434781145485343 : Int) * 1099511627776 < ((-474644777056 : Int)+1) * 688676583024014152903677706240000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 477004897978189535044773156487167 rfl
  have hBridge81 : (rdn ((q11EdgeS001G020082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G020082Y * q11EdgeS001G020082P01AtanValue.lo))) = N3.frac (-474644777056) 1099511627776 := root129_rdn_cert (-474644777056 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2754706332096056611614710824960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-474644777053 : Int)-1) * 2754706332096056611614710824960000 < (-1189170664334116953897777770793189 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1502635820722701785891750423822335 rfl
  have hInt84 : (-1189170664334116953897777770793189 : Int) * 1099511627776 ≤ (-474644777053 : Int) * 2754706332096056611614710824960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1252070511373354825722960401137664 rfl
  have hBridge85 : (rup ((q11EdgeS001G020082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G020082Y * q11EdgeS001G020082P01AtanValue.hi))) = N3.frac (-474644777053) 1099511627776 := root129_rup_cert (-474644777053 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G020082P01.g.lo = N3.frac (-14832649283) (34359738368) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-474644777056 : Int) * 34359738368 = (-14832649283 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G020082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G020082Y * q11EdgeS001G020082P01AtanValue.lo))) = q11EdgeS001G020082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G020082P01.g.hi = N3.frac (-474644777053) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-474644777053 : Int) * 1099511627776 = (-474644777053 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G020082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G020082Y * q11EdgeS001G020082P01AtanValue.hi))) = q11EdgeS001G020082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G020082P01.l.lo = N3.frac (194444052423) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (194444052423 : Int) * 274877906944 = (194444052423 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082P01LogValue.lo) = q11EdgeS001G020082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G020082P01.l.hi = N3.frac (777776209693) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (777776209693 : Int) * 1099511627776 = (777776209693 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082P01LogValue.hi) = q11EdgeS001G020082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G020082P01.a.lo = N3.frac (1669572444269) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1669572444269 : Int) * 1099511627776 = (1669572444269 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G020082P01AtanValue.lo = q11EdgeS001G020082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G020082P01.a.hi = N3.frac (1669572444271) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1669572444271 : Int) * 1099511627776 = (1669572444271 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G020082P01AtanValue.hi = q11EdgeS001G020082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G020082P01_exact : edge (q11EdgeS001G020082X - pinnedEdge 1) q11EdgeS001G020082Y = q11EdgeS001G020082P01 := by
  rw [q11EdgeS001G020082P01U_exact]
  exact q11EdgeS001G020082P01AtU_exact

end Li2Lean.P0.Q11Data
end
