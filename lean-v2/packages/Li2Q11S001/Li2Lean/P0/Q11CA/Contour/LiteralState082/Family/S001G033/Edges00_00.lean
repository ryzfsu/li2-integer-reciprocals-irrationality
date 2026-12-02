/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G033.Coordinates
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
def q11EdgeS001G033082P00U : Rat := ((10775627315315190737079 : Rat) / 5015923749837104605000)
def q11EdgeS001G033082P00LogArgument : Rat := ((116531672721170666352308756626510403305452241 : Rat) / 25159491064179920738934272409712206025000000)
def q11EdgeS001G033082P00AtanArgument : Rat := ((10775627315315190737079 : Rat) / 646164594050000000000)
theorem q11EdgeS001G033082P00U_exact : q11EdgeS001G033082X - pinnedEdge 0 = q11EdgeS001G033082P00U := by
  have hBridge1 : q11EdgeS001G033082X = N3.frac (12029608252774466888329) (5015923749837104605000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5015923749837104605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5015923749837104605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12029608252774466888329 : Int) * 32 - (8 : Int) * 5015923749837104605000) * (5015923749837104605000 : Int) = (10775627315315190737079 : Int) * 5015923749837104605000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G033082X - pinnedEdge 0) = N3.frac (10775627315315190737079) (5015923749837104605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G033082P00U = N3.frac (10775627315315190737079) (5015923749837104605000) := rfl
  have hInt9 : (5015923749837104605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5015923749837104605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10775627315315190737079 : Int) * 5015923749837104605000 = (10775627315315190737079 : Int) * 5015923749837104605000 := rfl
  have hBridge12 : (q11EdgeS001G033082X - pinnedEdge 0) = q11EdgeS001G033082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G033082P00LogArgument_exact : q11EdgeS001G033082P00U ^ 2 + q11EdgeS001G033082Y ^ 2 = q11EdgeS001G033082P00LogArgument := by
  have hBridge1 : q11EdgeS001G033082P00U = N3.frac (10775627315315190737079) (5015923749837104605000) := rfl
  have hInt2 : (5015923749837104605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5015923749837104605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25159491064179920738934272409712206025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10775627315315190737079 : Int) * (10775627315315190737079 : Int) * (25159491064179920738934272409712206025000000 : Int) = (116114144038566865056906256626510403305452241 : Int) * 5015923749837104605000 * 5015923749837104605000 := rfl
  have hBridge6 : (q11EdgeS001G033082P00U * q11EdgeS001G033082P00U) = N3.frac (116114144038566865056906256626510403305452241) (25159491064179920738934272409712206025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P00U ^ 2) = (q11EdgeS001G033082P00U * q11EdgeS001G033082P00U) := pow_two q11EdgeS001G033082P00U
  have hBridge8 : (q11EdgeS001G033082P00U ^ 2) = N3.frac (116114144038566865056906256626510403305452241) (25159491064179920738934272409712206025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082Y = N3.frac (129232918810000000) (1003184749967420921) := rfl
  have hInt10 : (1003184749967420921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1003184749967420921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1006379642567196829557370896388488241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (129232918810000000 : Int) * (129232918810000000 : Int) * (1006379642567196829557370896388488241 : Int) = (16701147304152051816100000000000000 : Int) * 1003184749967420921 * 1003184749967420921 := rfl
  have hBridge14 : (q11EdgeS001G033082Y * q11EdgeS001G033082Y) = N3.frac (16701147304152051816100000000000000) (1006379642567196829557370896388488241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G033082Y ^ 2) = (q11EdgeS001G033082Y * q11EdgeS001G033082Y) := pow_two q11EdgeS001G033082Y
  have hBridge16 : (q11EdgeS001G033082Y ^ 2) = N3.frac (16701147304152051816100000000000000) (1006379642567196829557370896388488241) := hBridge15.trans hBridge14
  have hInt17 : (25159491064179920738934272409712206025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1006379642567196829557370896388488241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25159491064179920738934272409712206025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((116114144038566865056906256626510403305452241 : Int) * 1006379642567196829557370896388488241 + (16701147304152051816100000000000000 : Int) * 25159491064179920738934272409712206025000000) * (25159491064179920738934272409712206025000000 : Int) = (116531672721170666352308756626510403305452241 : Int) * 25159491064179920738934272409712206025000000 * 1006379642567196829557370896388488241 := rfl
  have hBridge21 : ((q11EdgeS001G033082P00U ^ 2) + (q11EdgeS001G033082Y ^ 2)) = N3.frac (116531672721170666352308756626510403305452241) (25159491064179920738934272409712206025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G033082P00LogArgument = N3.frac (116531672721170666352308756626510403305452241) (25159491064179920738934272409712206025000000) := rfl
  have hInt23 : (25159491064179920738934272409712206025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25159491064179920738934272409712206025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (116531672721170666352308756626510403305452241 : Int) * 25159491064179920738934272409712206025000000 = (116531672721170666352308756626510403305452241 : Int) * 25159491064179920738934272409712206025000000 := rfl
  have hBridge26 : ((q11EdgeS001G033082P00U ^ 2) + (q11EdgeS001G033082Y ^ 2)) = q11EdgeS001G033082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G033082P00AtanArgument_exact : q11EdgeS001G033082P00U / q11EdgeS001G033082Y = q11EdgeS001G033082P00AtanArgument := by
  have hBridge1 : q11EdgeS001G033082P00U = N3.frac (10775627315315190737079) (5015923749837104605000) := rfl
  have hBridge2 : q11EdgeS001G033082Y = N3.frac (129232918810000000) (1003184749967420921) := rfl
  have hInt3 : (5015923749837104605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1003184749967420921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (646164594050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (129232918810000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10775627315315190737079 : Int) * 1003184749967420921 * (646164594050000000000 : Int) = (10775627315315190737079 : Int) * 5015923749837104605000 * (129232918810000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G033082P00U / q11EdgeS001G033082Y) = N3.frac (10775627315315190737079) (646164594050000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G033082P00AtanArgument = N3.frac (10775627315315190737079) (646164594050000000000) := rfl
  have hInt10 : (646164594050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (646164594050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (10775627315315190737079 : Int) * 646164594050000000000 = (10775627315315190737079 : Int) * 646164594050000000000 := rfl
  have hBridge13 : (q11EdgeS001G033082P00U / q11EdgeS001G033082Y) = q11EdgeS001G033082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G033082P00LogK : Int := 2
def q11EdgeS001G033082P00LogDown : Rat := ((1273157004987 : Rat) / 1099511627776)
def q11EdgeS001G033082P00LogUp : Rat := ((318289251247 : Rat) / 274877906944)
def q11EdgeS001G033082P00LogY : Rat := ((173645377211 : Rat) / 2372668632763)
theorem q11EdgeS001G033082P00LogK_exact : logRed q11EdgeS001G033082P00LogArgument = q11EdgeS001G033082P00LogK := by
  have hBridge1 : q11EdgeS001G033082P00LogArgument = N3.frac (116531672721170666352308756626510403305452241) (25159491064179920738934272409712206025000000) := rfl
  have hInt2 : (25159491064179920738934272409712206025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (281508120355487037829900437353848574501361 : Int) * 116531672721170666352308756626510403305452241 + (-1303866285130152386595428928412430647338287 : Int) * 25159491064179920738934272409712206025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G033082P00LogArgument.num = (116531672721170666352308756626510403305452241 : Int) ∧ q11EdgeS001G033082P00LogArgument.den = (25159491064179920738934272409712206025000000 : Nat) := N3.canonical hInt2 (281508120355487037829900437353848574501361) (-1303866285130152386595428928412430647338287) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 116531672721170666352308756626510403305452241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (116531672721170666352308756626510403305452241 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 116531672721170666352308756626510403305452241 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25159491064179920738934272409712206025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25159491064179920738934272409712206025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25159491064179920738934272409712206025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (25159491064179920738934272409712206025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (100637964256719682955737089638848824100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (116531672721170666352308756626510403305452241 : Int) * 1 * (100637964256719682955737089638848824100000000 : Int) = (116531672721170666352308756626510403305452241 : Int) * 25159491064179920738934272409712206025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G033082P00LogArgument / pow2z (2 : Int)) = N3.frac (116531672721170666352308756626510403305452241) (100637964256719682955737089638848824100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (100637964256719682955737089638848824100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100637964256719682955737089638848824099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (116531672721170666352308756626510403305452241 : Int) * 3 ≤ (4 : Int) * 100637964256719682955737089638848824100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52956838863366732766022088675864086483643277 rfl
  have hBridge42 : (q11EdgeS001G033082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (100637964256719682955737089638848824100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100637964256719682955737089638848824099999999 rfl
  have hInt45 : (2 : Int) * 100637964256719682955737089638848824100000000 ≤ (116531672721170666352308756626510403305452241 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 148319089650072633145452090601833561716356723 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G033082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G033082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G033082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 116531672721170666352308756626510403305452241 : Int) - (Nat.log2 25159491064179920738934272409712206025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G033082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS001G033082P00LogDown_exact : rdn (q11EdgeS001G033082P00LogArgument / pow2z q11EdgeS001G033082P00LogK) = q11EdgeS001G033082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G033082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G033082P00LogK]
  have hBridge8 : pow2z q11EdgeS001G033082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082P00LogArgument = N3.frac (116531672721170666352308756626510403305452241) (25159491064179920738934272409712206025000000) := rfl
  have hInt10 : (25159491064179920738934272409712206025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100637964256719682955737089638848824100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (116531672721170666352308756626510403305452241 : Int) * 1 * (100637964256719682955737089638848824100000000 : Int) = (116531672721170666352308756626510403305452241 : Int) * 25159491064179920738934272409712206025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G033082P00LogArgument / pow2z q11EdgeS001G033082P00LogK) = N3.frac (116531672721170666352308756626510403305452241) (100637964256719682955737089638848824100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100637964256719682955737089638848824100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1273157004987 : Int) * 100637964256719682955737089638848824100000000 ≤ (116531672721170666352308756626510403305452241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40465596191168560564361639353258651037046016 rfl
  have hInt18 : (116531672721170666352308756626510403305452241 : Int) * 1099511627776 < ((1273157004987 : Int)+1) * 100637964256719682955737089638848824100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60172368065551122391375450285590173062953983 rfl
  have hBridge19 : (rdn (q11EdgeS001G033082P00LogArgument / pow2z q11EdgeS001G033082P00LogK)) = N3.frac (1273157004987) 1099511627776 := root129_rdn_cert (1273157004987 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G033082P00LogDown = N3.frac (1273157004987) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1273157004987 : Int) * 1099511627776 = (1273157004987 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G033082P00LogArgument / pow2z q11EdgeS001G033082P00LogK)) = q11EdgeS001G033082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G033082P00LogUp_exact : rup (q11EdgeS001G033082P00LogArgument / pow2z q11EdgeS001G033082P00LogK) = q11EdgeS001G033082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G033082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G033082P00LogK]
  have hBridge8 : pow2z q11EdgeS001G033082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082P00LogArgument = N3.frac (116531672721170666352308756626510403305452241) (25159491064179920738934272409712206025000000) := rfl
  have hInt10 : (25159491064179920738934272409712206025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100637964256719682955737089638848824100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (116531672721170666352308756626510403305452241 : Int) * 1 * (100637964256719682955737089638848824100000000 : Int) = (116531672721170666352308756626510403305452241 : Int) * 25159491064179920738934272409712206025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G033082P00LogArgument / pow2z q11EdgeS001G033082P00LogK) = N3.frac (116531672721170666352308756626510403305452241) (100637964256719682955737089638848824100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100637964256719682955737089638848824100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1273157004988 : Int)-1) * 100637964256719682955737089638848824100000000 < (116531672721170666352308756626510403305452241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40465596191168560564361639353258651037046015 rfl
  have hInt18 : (116531672721170666352308756626510403305452241 : Int) * 1099511627776 ≤ (1273157004988 : Int) * 100637964256719682955737089638848824100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 60172368065551122391375450285590173062953984 rfl
  have hBridge19 : (rup (q11EdgeS001G033082P00LogArgument / pow2z q11EdgeS001G033082P00LogK)) = N3.frac (1273157004988) 1099511627776 := root129_rup_cert (1273157004988 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G033082P00LogUp = N3.frac (318289251247) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1273157004988 : Int) * 274877906944 = (318289251247 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G033082P00LogArgument / pow2z q11EdgeS001G033082P00LogK)) = q11EdgeS001G033082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G033082P00LogY_exact : logCoordinate q11EdgeS001G033082P00LogDown = q11EdgeS001G033082P00LogY := by
  have hBridge1 : q11EdgeS001G033082P00LogDown = N3.frac (1273157004987) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1273157004987 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (173645377211 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G033082P00LogDown - (1 : Rat)) = N3.frac (173645377211) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1273157004987 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2372668632763 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G033082P00LogDown + (1 : Rat)) = N3.frac (2372668632763) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2372668632763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2372668632763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (173645377211 : Int) * 1099511627776 * (2372668632763 : Int) = (173645377211 : Int) * 1099511627776 * (2372668632763 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G033082P00LogDown - (1 : Rat)) / (q11EdgeS001G033082P00LogDown + (1 : Rat))) = N3.frac (173645377211) (2372668632763) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G033082P00LogDown = ((q11EdgeS001G033082P00LogDown - (1 : Rat)) / (q11EdgeS001G033082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G033082P00LogDown = N3.frac (173645377211) (2372668632763) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G033082P00LogY = N3.frac (173645377211) (2372668632763) := rfl
  have hInt23 : (2372668632763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2372668632763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (173645377211 : Int) * 2372668632763 = (173645377211 : Int) * 2372668632763 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G033082P00LogDown = q11EdgeS001G033082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G033082P00LogH0 : Rat := ((19626882119961828001670323238239452205751215284516458209966057563842918885103249367463518629665967056531446298865540984465387532 : Rat) / 19591790457759852325560030604124617802671112501577546874300940784906020214942897207519911294312171634480869334333053166677806785)
def q11EdgeS001G033082P00LogH1 : Rat := ((1163797682671300620847289046096954473205777458861248414065490310706855686663641923840970354276051679107 : Rat) / 3480165917767510498444543964635117106072541148256775103474465689842196826121915503238512627509945308265)
def q11EdgeS001G033082P00LogH2 : Rat := ((124114080514767885371041610574309831671079988800295472691549682298374025622112 : Rat) / 618195403901610922049515963236507392550375866316919615251220986428959602223185)
def q11EdgeS001G033082P00LogH3 : Rat := ((3150626419664252115847746639611951620449459156756095 : Rat) / 21962490664826176655984103498388495779458944265068773)
def q11EdgeS001G033082P00LogH4 : Rat := ((62196495303112635630402548 : Rat) / 557326087648846931944402731)
def q11EdgeS001G033082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G033082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G033082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G033082P00LogP1 : Rat := ((30152717026750478138521 : Rat) / 5629556440897443757014169)
def q11EdgeS001G033082P00LogP2 : Rat := ((909186344095288194566609103753489945264067441 : Rat) / 31691905721249894164479225827400426810186066760561)
def q11EdgeS001G033082P00LogP3 : Rat := ((27414438558091015385770740277939832446011625682432017978910683994761 : Rat) / 178411371977376889480379787369843403333441808460871461832964209647607388809)
def q11EdgeS001G033082P00LogP4 : Rat := ((826619808289355786497831831061268353873098415123528220673114907367078194260493103396288481 : Rat) / 1004376888244591774442869831063525860338395713782619077481808279896737900756685570920205664505034721)
def q11EdgeS001G033082P00LogP5 : Rat := ((24924833168055674253094376380515034681361729247184754071922257821142282085263286070400110996664782468201194676601 : Rat) / 5654196380305873687030311862662227360078243146198426226349477860001737435769955904046150445688938422649601539490058633961849)
def q11EdgeS001G033082P00LogP6 : Rat := ((751551441455347390766097537447961755495858571139312003610949908867585942802651362804896338617721399801965234304860564964829853075447121 : Rat) / 31830617650849943627085655021027016754853462440366083322959365304611092699597266640822328330715966796561241467099452767460994041083604202011298438481)
theorem q11EdgeS001G033082P00LogH6_exact : hsum (q11EdgeS001G033082P00LogY ^ 2) 6 0 = q11EdgeS001G033082P00LogH6 := by
  have hBridge1 : q11EdgeS001G033082P00LogY = N3.frac (173645377211) (2372668632763) := rfl
  have hInt2 : (2372668632763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2372668632763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5629556440897443757014169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (173645377211 : Int) * (173645377211 : Int) * (5629556440897443757014169 : Int) = (30152717026750478138521 : Int) * 2372668632763 * 2372668632763 := rfl
  have hBridge6 : (q11EdgeS001G033082P00LogY * q11EdgeS001G033082P00LogY) = N3.frac (30152717026750478138521) (5629556440897443757014169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P00LogY ^ 2) = (q11EdgeS001G033082P00LogY * q11EdgeS001G033082P00LogY) := pow_two q11EdgeS001G033082P00LogY
  have hBridge8 : (q11EdgeS001G033082P00LogY ^ 2) = N3.frac (30152717026750478138521) (5629556440897443757014169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G033082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G033082P00LogH5_exact : hsum (q11EdgeS001G033082P00LogY ^ 2) 5 1 = q11EdgeS001G033082P00LogH5 := by
  have hBridge1 : q11EdgeS001G033082P00LogY = N3.frac (173645377211) (2372668632763) := rfl
  have hInt2 : (2372668632763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2372668632763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5629556440897443757014169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (173645377211 : Int) * (173645377211 : Int) * (5629556440897443757014169 : Int) = (30152717026750478138521 : Int) * 2372668632763 * 2372668632763 := rfl
  have hBridge6 : (q11EdgeS001G033082P00LogY * q11EdgeS001G033082P00LogY) = N3.frac (30152717026750478138521) (5629556440897443757014169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P00LogY ^ 2) = (q11EdgeS001G033082P00LogY * q11EdgeS001G033082P00LogY) := pow_two q11EdgeS001G033082P00LogY
  have hBridge8 : (q11EdgeS001G033082P00LogY ^ 2) = N3.frac (30152717026750478138521) (5629556440897443757014169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G033082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5629556440897443757014169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30152717026750478138521 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5629556440897443757014169 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G033082P00LogY ^ 2) * q11EdgeS001G033082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G033082P00LogY ^ 2) * q11EdgeS001G033082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G033082P00LogY ^ 2) * q11EdgeS001G033082P00LogH6)) = q11EdgeS001G033082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G033082P00LogY ^ 2) 5 0 q11EdgeS001G033082P00LogH6 q11EdgeS001G033082P00LogH5 q11EdgeS001G033082P00LogH6_exact hBridge32
theorem q11EdgeS001G033082P00LogH4_exact : hsum (q11EdgeS001G033082P00LogY ^ 2) 4 2 = q11EdgeS001G033082P00LogH4 := by
  have hBridge1 : q11EdgeS001G033082P00LogY = N3.frac (173645377211) (2372668632763) := rfl
  have hInt2 : (2372668632763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2372668632763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5629556440897443757014169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (173645377211 : Int) * (173645377211 : Int) * (5629556440897443757014169 : Int) = (30152717026750478138521 : Int) * 2372668632763 * 2372668632763 := rfl
  have hBridge6 : (q11EdgeS001G033082P00LogY * q11EdgeS001G033082P00LogY) = N3.frac (30152717026750478138521) (5629556440897443757014169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P00LogY ^ 2) = (q11EdgeS001G033082P00LogY * q11EdgeS001G033082P00LogY) := pow_two q11EdgeS001G033082P00LogY
  have hBridge8 : (q11EdgeS001G033082P00LogY ^ 2) = N3.frac (30152717026750478138521) (5629556440897443757014169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082P00LogH4 = N3.frac (62196495303112635630402548) (557326087648846931944402731) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G033082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5629556440897443757014169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (61925120849871881327155859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30152717026750478138521 : Int) * (1 : Int) * (61925120849871881327155859 : Int) = (30152717026750478138521 : Int) * 5629556440897443757014169 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G033082P00LogY ^ 2) * q11EdgeS001G033082P00LogH5) = N3.frac (30152717026750478138521) (61925120849871881327155859) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (61925120849871881327155859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (557326087648846931944402731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 61925120849871881327155859 + (30152717026750478138521 : Int) * 9) * (557326087648846931944402731 : Int) = (62196495303112635630402548 : Int) * 9 * 61925120849871881327155859 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G033082P00LogY ^ 2) * q11EdgeS001G033082P00LogH5)) = N3.frac (62196495303112635630402548) (557326087648846931944402731) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (557326087648846931944402731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (557326087648846931944402731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (62196495303112635630402548 : Int) * 557326087648846931944402731 = (62196495303112635630402548 : Int) * 557326087648846931944402731 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G033082P00LogY ^ 2) * q11EdgeS001G033082P00LogH5)) = q11EdgeS001G033082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G033082P00LogY ^ 2) 4 1 q11EdgeS001G033082P00LogH5 q11EdgeS001G033082P00LogH4 q11EdgeS001G033082P00LogH5_exact hBridge32
theorem q11EdgeS001G033082P00LogH3_exact : hsum (q11EdgeS001G033082P00LogY ^ 2) 3 3 = q11EdgeS001G033082P00LogH3 := by
  have hBridge1 : q11EdgeS001G033082P00LogY = N3.frac (173645377211) (2372668632763) := rfl
  have hInt2 : (2372668632763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2372668632763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5629556440897443757014169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (173645377211 : Int) * (173645377211 : Int) * (5629556440897443757014169 : Int) = (30152717026750478138521 : Int) * 2372668632763 * 2372668632763 := rfl
  have hBridge6 : (q11EdgeS001G033082P00LogY * q11EdgeS001G033082P00LogY) = N3.frac (30152717026750478138521) (5629556440897443757014169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P00LogY ^ 2) = (q11EdgeS001G033082P00LogY * q11EdgeS001G033082P00LogY) := pow_two q11EdgeS001G033082P00LogY
  have hBridge8 : (q11EdgeS001G033082P00LogY ^ 2) = N3.frac (30152717026750478138521) (5629556440897443757014169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082P00LogH3 = N3.frac (3150626419664252115847746639611951620449459156756095) (21962490664826176655984103498388495779458944265068773) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G033082P00LogH4 = N3.frac (62196495303112635630402548) (557326087648846931944402731) := rfl
  have hInt19 : (5629556440897443757014169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (557326087648846931944402731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3137498666403739522283443356912642254208420609295539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30152717026750478138521 : Int) * (62196495303112635630402548 : Int) * (3137498666403739522283443356912642254208420609295539 : Int) = (1875393322930370509186183242758480891576935351508 : Int) * 5629556440897443757014169 * 557326087648846931944402731 := rfl
  have hBridge23 : ((q11EdgeS001G033082P00LogY ^ 2) * q11EdgeS001G033082P00LogH4) = N3.frac (1875393322930370509186183242758480891576935351508) (3137498666403739522283443356912642254208420609295539) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3137498666403739522283443356912642254208420609295539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (21962490664826176655984103498388495779458944265068773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3137498666403739522283443356912642254208420609295539 + (1875393322930370509186183242758480891576935351508 : Int) * 7) * (21962490664826176655984103498388495779458944265068773 : Int) = (3150626419664252115847746639611951620449459156756095 : Int) * 7 * 3137498666403739522283443356912642254208420609295539 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G033082P00LogY ^ 2) * q11EdgeS001G033082P00LogH4)) = N3.frac (3150626419664252115847746639611951620449459156756095) (21962490664826176655984103498388495779458944265068773) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (21962490664826176655984103498388495779458944265068773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21962490664826176655984103498388495779458944265068773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3150626419664252115847746639611951620449459156756095 : Int) * 21962490664826176655984103498388495779458944265068773 = (3150626419664252115847746639611951620449459156756095 : Int) * 21962490664826176655984103498388495779458944265068773 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G033082P00LogY ^ 2) * q11EdgeS001G033082P00LogH4)) = q11EdgeS001G033082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G033082P00LogY ^ 2) 3 2 q11EdgeS001G033082P00LogH4 q11EdgeS001G033082P00LogH3 q11EdgeS001G033082P00LogH4_exact hBridge32
theorem q11EdgeS001G033082P00LogH2_exact : hsum (q11EdgeS001G033082P00LogY ^ 2) 2 4 = q11EdgeS001G033082P00LogH2 := by
  have hBridge1 : q11EdgeS001G033082P00LogY = N3.frac (173645377211) (2372668632763) := rfl
  have hInt2 : (2372668632763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2372668632763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5629556440897443757014169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (173645377211 : Int) * (173645377211 : Int) * (5629556440897443757014169 : Int) = (30152717026750478138521 : Int) * 2372668632763 * 2372668632763 := rfl
  have hBridge6 : (q11EdgeS001G033082P00LogY * q11EdgeS001G033082P00LogY) = N3.frac (30152717026750478138521) (5629556440897443757014169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P00LogY ^ 2) = (q11EdgeS001G033082P00LogY * q11EdgeS001G033082P00LogY) := pow_two q11EdgeS001G033082P00LogY
  have hBridge8 : (q11EdgeS001G033082P00LogY ^ 2) = N3.frac (30152717026750478138521) (5629556440897443757014169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082P00LogH2 = N3.frac (124114080514767885371041610574309831671079988800295472691549682298374025622112) (618195403901610922049515963236507392550375866316919615251220986428959602223185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G033082P00LogH3 = N3.frac (3150626419664252115847746639611951620449459156756095) (21962490664826176655984103498388495779458944265068773) := rfl
  have hInt19 : (5629556440897443757014169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (21962490664826176655984103498388495779458944265068773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (123639080780322184409903192647301478510075173263383923050244197285791920444637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30152717026750478138521 : Int) * (3150626419664252115847746639611951620449459156756095 : Int) * (123639080780322184409903192647301478510075173263383923050244197285791920444637 : Int) = (94999946889140192227683585401670632200963107382309928261097002516421035495 : Int) * 5629556440897443757014169 * 21962490664826176655984103498388495779458944265068773 := rfl
  have hBridge23 : ((q11EdgeS001G033082P00LogY ^ 2) * q11EdgeS001G033082P00LogH3) = N3.frac (94999946889140192227683585401670632200963107382309928261097002516421035495) (123639080780322184409903192647301478510075173263383923050244197285791920444637) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (123639080780322184409903192647301478510075173263383923050244197285791920444637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (618195403901610922049515963236507392550375866316919615251220986428959602223185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 123639080780322184409903192647301478510075173263383923050244197285791920444637 + (94999946889140192227683585401670632200963107382309928261097002516421035495 : Int) * 5) * (618195403901610922049515963236507392550375866316919615251220986428959602223185 : Int) = (124114080514767885371041610574309831671079988800295472691549682298374025622112 : Int) * 5 * 123639080780322184409903192647301478510075173263383923050244197285791920444637 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G033082P00LogY ^ 2) * q11EdgeS001G033082P00LogH3)) = N3.frac (124114080514767885371041610574309831671079988800295472691549682298374025622112) (618195403901610922049515963236507392550375866316919615251220986428959602223185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (618195403901610922049515963236507392550375866316919615251220986428959602223185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (618195403901610922049515963236507392550375866316919615251220986428959602223185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (124114080514767885371041610574309831671079988800295472691549682298374025622112 : Int) * 618195403901610922049515963236507392550375866316919615251220986428959602223185 = (124114080514767885371041610574309831671079988800295472691549682298374025622112 : Int) * 618195403901610922049515963236507392550375866316919615251220986428959602223185 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G033082P00LogY ^ 2) * q11EdgeS001G033082P00LogH3)) = q11EdgeS001G033082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G033082P00LogY ^ 2) 2 3 q11EdgeS001G033082P00LogH3 q11EdgeS001G033082P00LogH2 q11EdgeS001G033082P00LogH3_exact hBridge32
theorem q11EdgeS001G033082P00LogH1_exact : hsum (q11EdgeS001G033082P00LogY ^ 2) 1 5 = q11EdgeS001G033082P00LogH1 := by
  have hBridge1 : q11EdgeS001G033082P00LogY = N3.frac (173645377211) (2372668632763) := rfl
  have hInt2 : (2372668632763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2372668632763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5629556440897443757014169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (173645377211 : Int) * (173645377211 : Int) * (5629556440897443757014169 : Int) = (30152717026750478138521 : Int) * 2372668632763 * 2372668632763 := rfl
  have hBridge6 : (q11EdgeS001G033082P00LogY * q11EdgeS001G033082P00LogY) = N3.frac (30152717026750478138521) (5629556440897443757014169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P00LogY ^ 2) = (q11EdgeS001G033082P00LogY * q11EdgeS001G033082P00LogY) := pow_two q11EdgeS001G033082P00LogY
  have hBridge8 : (q11EdgeS001G033082P00LogY ^ 2) = N3.frac (30152717026750478138521) (5629556440897443757014169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082P00LogH1 = N3.frac (1163797682671300620847289046096954473205777458861248414065490310706855686663641923840970354276051679107) (3480165917767510498444543964635117106072541148256775103474465689842196826121915503238512627509945308265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G033082P00LogH2 = N3.frac (124114080514767885371041610574309831671079988800295472691549682298374025622112) (618195403901610922049515963236507392550375866316919615251220986428959602223185) := rfl
  have hInt19 : (5629556440897443757014169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (618195403901610922049515963236507392550375866316919615251220986428959602223185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3480165917767510498444543964635117106072541148256775103474465689842196826121915503238512627509945308265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30152717026750478138521 : Int) * (124114080514767885371041610574309831671079988800295472691549682298374025622112 : Int) * (3480165917767510498444543964635117106072541148256775103474465689842196826121915503238512627509945308265 : Int) = (3742376748797121365774391218582104514930409442323379574001747426123411289670089428132811772736576352 : Int) * 5629556440897443757014169 * 618195403901610922049515963236507392550375866316919615251220986428959602223185 := rfl
  have hBridge23 : ((q11EdgeS001G033082P00LogY ^ 2) * q11EdgeS001G033082P00LogH2) = N3.frac (3742376748797121365774391218582104514930409442323379574001747426123411289670089428132811772736576352) (3480165917767510498444543964635117106072541148256775103474465689842196826121915503238512627509945308265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3480165917767510498444543964635117106072541148256775103474465689842196826121915503238512627509945308265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3480165917767510498444543964635117106072541148256775103474465689842196826121915503238512627509945308265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3480165917767510498444543964635117106072541148256775103474465689842196826121915503238512627509945308265 + (3742376748797121365774391218582104514930409442323379574001747426123411289670089428132811772736576352 : Int) * 3) * (3480165917767510498444543964635117106072541148256775103474465689842196826121915503238512627509945308265 : Int) = (1163797682671300620847289046096954473205777458861248414065490310706855686663641923840970354276051679107 : Int) * 3 * 3480165917767510498444543964635117106072541148256775103474465689842196826121915503238512627509945308265 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G033082P00LogY ^ 2) * q11EdgeS001G033082P00LogH2)) = N3.frac (1163797682671300620847289046096954473205777458861248414065490310706855686663641923840970354276051679107) (3480165917767510498444543964635117106072541148256775103474465689842196826121915503238512627509945308265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3480165917767510498444543964635117106072541148256775103474465689842196826121915503238512627509945308265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3480165917767510498444543964635117106072541148256775103474465689842196826121915503238512627509945308265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1163797682671300620847289046096954473205777458861248414065490310706855686663641923840970354276051679107 : Int) * 3480165917767510498444543964635117106072541148256775103474465689842196826121915503238512627509945308265 = (1163797682671300620847289046096954473205777458861248414065490310706855686663641923840970354276051679107 : Int) * 3480165917767510498444543964635117106072541148256775103474465689842196826121915503238512627509945308265 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G033082P00LogY ^ 2) * q11EdgeS001G033082P00LogH2)) = q11EdgeS001G033082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G033082P00LogY ^ 2) 1 4 q11EdgeS001G033082P00LogH2 q11EdgeS001G033082P00LogH1 q11EdgeS001G033082P00LogH2_exact hBridge32
theorem q11EdgeS001G033082P00LogH0_exact : hsum (q11EdgeS001G033082P00LogY ^ 2) 0 6 = q11EdgeS001G033082P00LogH0 := by
  have hBridge1 : q11EdgeS001G033082P00LogY = N3.frac (173645377211) (2372668632763) := rfl
  have hInt2 : (2372668632763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2372668632763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5629556440897443757014169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (173645377211 : Int) * (173645377211 : Int) * (5629556440897443757014169 : Int) = (30152717026750478138521 : Int) * 2372668632763 * 2372668632763 := rfl
  have hBridge6 : (q11EdgeS001G033082P00LogY * q11EdgeS001G033082P00LogY) = N3.frac (30152717026750478138521) (5629556440897443757014169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P00LogY ^ 2) = (q11EdgeS001G033082P00LogY * q11EdgeS001G033082P00LogY) := pow_two q11EdgeS001G033082P00LogY
  have hBridge8 : (q11EdgeS001G033082P00LogY ^ 2) = N3.frac (30152717026750478138521) (5629556440897443757014169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082P00LogH0 = N3.frac (19626882119961828001670323238239452205751215284516458209966057563842918885103249367463518629665967056531446298865540984465387532) (19591790457759852325560030604124617802671112501577546874300940784906020214942897207519911294312171634480869334333053166677806785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G033082P00LogH1 = N3.frac (1163797682671300620847289046096954473205777458861248414065490310706855686663641923840970354276051679107) (3480165917767510498444543964635117106072541148256775103474465689842196826121915503238512627509945308265) := rfl
  have hInt19 : (5629556440897443757014169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3480165917767510498444543964635117106072541148256775103474465689842196826121915503238512627509945308265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19591790457759852325560030604124617802671112501577546874300940784906020214942897207519911294312171634480869334333053166677806785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30152717026750478138521 : Int) * (1163797682671300620847289046096954473205777458861248414065490310706855686663641923840970354276051679107 : Int) * (19591790457759852325560030604124617802671112501577546874300940784906020214942897207519911294312171634480869334333053166677806785 : Int) = (35091662201975676110292634114834403080102782938911335665116778936898670160352159943607335353795422050576964532487817787580747 : Int) * 5629556440897443757014169 * 3480165917767510498444543964635117106072541148256775103474465689842196826121915503238512627509945308265 := rfl
  have hBridge23 : ((q11EdgeS001G033082P00LogY ^ 2) * q11EdgeS001G033082P00LogH1) = N3.frac (35091662201975676110292634114834403080102782938911335665116778936898670160352159943607335353795422050576964532487817787580747) (19591790457759852325560030604124617802671112501577546874300940784906020214942897207519911294312171634480869334333053166677806785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19591790457759852325560030604124617802671112501577546874300940784906020214942897207519911294312171634480869334333053166677806785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19591790457759852325560030604124617802671112501577546874300940784906020214942897207519911294312171634480869334333053166677806785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 19591790457759852325560030604124617802671112501577546874300940784906020214942897207519911294312171634480869334333053166677806785 + (35091662201975676110292634114834403080102782938911335665116778936898670160352159943607335353795422050576964532487817787580747 : Int) * 1) * (19591790457759852325560030604124617802671112501577546874300940784906020214942897207519911294312171634480869334333053166677806785 : Int) = (19626882119961828001670323238239452205751215284516458209966057563842918885103249367463518629665967056531446298865540984465387532 : Int) * 1 * 19591790457759852325560030604124617802671112501577546874300940784906020214942897207519911294312171634480869334333053166677806785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G033082P00LogY ^ 2) * q11EdgeS001G033082P00LogH1)) = N3.frac (19626882119961828001670323238239452205751215284516458209966057563842918885103249367463518629665967056531446298865540984465387532) (19591790457759852325560030604124617802671112501577546874300940784906020214942897207519911294312171634480869334333053166677806785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19591790457759852325560030604124617802671112501577546874300940784906020214942897207519911294312171634480869334333053166677806785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19591790457759852325560030604124617802671112501577546874300940784906020214942897207519911294312171634480869334333053166677806785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19626882119961828001670323238239452205751215284516458209966057563842918885103249367463518629665967056531446298865540984465387532 : Int) * 19591790457759852325560030604124617802671112501577546874300940784906020214942897207519911294312171634480869334333053166677806785 = (19626882119961828001670323238239452205751215284516458209966057563842918885103249367463518629665967056531446298865540984465387532 : Int) * 19591790457759852325560030604124617802671112501577546874300940784906020214942897207519911294312171634480869334333053166677806785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G033082P00LogY ^ 2) * q11EdgeS001G033082P00LogH1)) = q11EdgeS001G033082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G033082P00LogY ^ 2) 0 5 q11EdgeS001G033082P00LogH1 q11EdgeS001G033082P00LogH0 q11EdgeS001G033082P00LogH1_exact hBridge32
theorem q11EdgeS001G033082P00LogP0_exact : (q11EdgeS001G033082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G033082P00LogP0 := by
  have hBridge1 : q11EdgeS001G033082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G033082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G033082P00LogP1_exact : (q11EdgeS001G033082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G033082P00LogP1 := by
  have hBridge1 : q11EdgeS001G033082P00LogP1 = N3.frac (30152717026750478138521) (5629556440897443757014169) := rfl
  have hBridge2 : q11EdgeS001G033082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G033082P00LogY = N3.frac (173645377211) (2372668632763) := rfl
  have hInt4 : (2372668632763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2372668632763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5629556440897443757014169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (173645377211 : Int) * (173645377211 : Int) * (5629556440897443757014169 : Int) = (30152717026750478138521 : Int) * 2372668632763 * 2372668632763 := rfl
  have hBridge8 : (q11EdgeS001G033082P00LogY * q11EdgeS001G033082P00LogY) = N3.frac (30152717026750478138521) (5629556440897443757014169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082P00LogY ^ 2) = (q11EdgeS001G033082P00LogY * q11EdgeS001G033082P00LogY) := pow_two q11EdgeS001G033082P00LogY
  have hBridge10 : (q11EdgeS001G033082P00LogY ^ 2) = N3.frac (30152717026750478138521) (5629556440897443757014169) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5629556440897443757014169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5629556440897443757014169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (30152717026750478138521 : Int) * (5629556440897443757014169 : Int) = (30152717026750478138521 : Int) * 1 * 5629556440897443757014169 := rfl
  have hBridge15 : (q11EdgeS001G033082P00LogP0 * (q11EdgeS001G033082P00LogY ^ 2)) = N3.frac (30152717026750478138521) (5629556440897443757014169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5629556440897443757014169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5629556440897443757014169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30152717026750478138521 : Int) * 5629556440897443757014169 = (30152717026750478138521 : Int) * 5629556440897443757014169 := rfl
  have hBridge19 : (q11EdgeS001G033082P00LogP0 * (q11EdgeS001G033082P00LogY ^ 2)) = q11EdgeS001G033082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082P00LogY ^ 2) 0 q11EdgeS001G033082P00LogP0 q11EdgeS001G033082P00LogP1 q11EdgeS001G033082P00LogP0_exact hBridge19
theorem q11EdgeS001G033082P00LogP2_exact : (q11EdgeS001G033082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G033082P00LogP2 := by
  have hBridge1 : q11EdgeS001G033082P00LogP2 = N3.frac (909186344095288194566609103753489945264067441) (31691905721249894164479225827400426810186066760561) := rfl
  have hBridge2 : q11EdgeS001G033082P00LogP1 = N3.frac (30152717026750478138521) (5629556440897443757014169) := rfl
  have hBridge3 : q11EdgeS001G033082P00LogY = N3.frac (173645377211) (2372668632763) := rfl
  have hInt4 : (2372668632763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2372668632763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5629556440897443757014169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (173645377211 : Int) * (173645377211 : Int) * (5629556440897443757014169 : Int) = (30152717026750478138521 : Int) * 2372668632763 * 2372668632763 := rfl
  have hBridge8 : (q11EdgeS001G033082P00LogY * q11EdgeS001G033082P00LogY) = N3.frac (30152717026750478138521) (5629556440897443757014169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082P00LogY ^ 2) = (q11EdgeS001G033082P00LogY * q11EdgeS001G033082P00LogY) := pow_two q11EdgeS001G033082P00LogY
  have hBridge10 : (q11EdgeS001G033082P00LogY ^ 2) = N3.frac (30152717026750478138521) (5629556440897443757014169) := hBridge9.trans hBridge8
  have hInt11 : (5629556440897443757014169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5629556440897443757014169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (31691905721249894164479225827400426810186066760561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30152717026750478138521 : Int) * (30152717026750478138521 : Int) * (31691905721249894164479225827400426810186066760561 : Int) = (909186344095288194566609103753489945264067441 : Int) * 5629556440897443757014169 * 5629556440897443757014169 := rfl
  have hBridge15 : (q11EdgeS001G033082P00LogP1 * (q11EdgeS001G033082P00LogY ^ 2)) = N3.frac (909186344095288194566609103753489945264067441) (31691905721249894164479225827400426810186066760561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (31691905721249894164479225827400426810186066760561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (31691905721249894164479225827400426810186066760561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (909186344095288194566609103753489945264067441 : Int) * 31691905721249894164479225827400426810186066760561 = (909186344095288194566609103753489945264067441 : Int) * 31691905721249894164479225827400426810186066760561 := rfl
  have hBridge19 : (q11EdgeS001G033082P00LogP1 * (q11EdgeS001G033082P00LogY ^ 2)) = q11EdgeS001G033082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082P00LogY ^ 2) 1 q11EdgeS001G033082P00LogP1 q11EdgeS001G033082P00LogP2 q11EdgeS001G033082P00LogP1_exact hBridge19
theorem q11EdgeS001G033082P00LogP3_exact : (q11EdgeS001G033082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G033082P00LogP3 := by
  have hBridge1 : q11EdgeS001G033082P00LogP3 = N3.frac (27414438558091015385770740277939832446011625682432017978910683994761) (178411371977376889480379787369843403333441808460871461832964209647607388809) := rfl
  have hBridge2 : q11EdgeS001G033082P00LogP2 = N3.frac (909186344095288194566609103753489945264067441) (31691905721249894164479225827400426810186066760561) := rfl
  have hBridge3 : q11EdgeS001G033082P00LogY = N3.frac (173645377211) (2372668632763) := rfl
  have hInt4 : (2372668632763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2372668632763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5629556440897443757014169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (173645377211 : Int) * (173645377211 : Int) * (5629556440897443757014169 : Int) = (30152717026750478138521 : Int) * 2372668632763 * 2372668632763 := rfl
  have hBridge8 : (q11EdgeS001G033082P00LogY * q11EdgeS001G033082P00LogY) = N3.frac (30152717026750478138521) (5629556440897443757014169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082P00LogY ^ 2) = (q11EdgeS001G033082P00LogY * q11EdgeS001G033082P00LogY) := pow_two q11EdgeS001G033082P00LogY
  have hBridge10 : (q11EdgeS001G033082P00LogY ^ 2) = N3.frac (30152717026750478138521) (5629556440897443757014169) := hBridge9.trans hBridge8
  have hInt11 : (31691905721249894164479225827400426810186066760561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5629556440897443757014169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (178411371977376889480379787369843403333441808460871461832964209647607388809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (909186344095288194566609103753489945264067441 : Int) * (30152717026750478138521 : Int) * (178411371977376889480379787369843403333441808460871461832964209647607388809 : Int) = (27414438558091015385770740277939832446011625682432017978910683994761 : Int) * 31691905721249894164479225827400426810186066760561 * 5629556440897443757014169 := rfl
  have hBridge15 : (q11EdgeS001G033082P00LogP2 * (q11EdgeS001G033082P00LogY ^ 2)) = N3.frac (27414438558091015385770740277939832446011625682432017978910683994761) (178411371977376889480379787369843403333441808460871461832964209647607388809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (178411371977376889480379787369843403333441808460871461832964209647607388809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (178411371977376889480379787369843403333441808460871461832964209647607388809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (27414438558091015385770740277939832446011625682432017978910683994761 : Int) * 178411371977376889480379787369843403333441808460871461832964209647607388809 = (27414438558091015385770740277939832446011625682432017978910683994761 : Int) * 178411371977376889480379787369843403333441808460871461832964209647607388809 := rfl
  have hBridge19 : (q11EdgeS001G033082P00LogP2 * (q11EdgeS001G033082P00LogY ^ 2)) = q11EdgeS001G033082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082P00LogY ^ 2) 2 q11EdgeS001G033082P00LogP2 q11EdgeS001G033082P00LogP3 q11EdgeS001G033082P00LogP2_exact hBridge19
theorem q11EdgeS001G033082P00LogP4_exact : (q11EdgeS001G033082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G033082P00LogP4 := by
  have hBridge1 : q11EdgeS001G033082P00LogP4 = N3.frac (826619808289355786497831831061268353873098415123528220673114907367078194260493103396288481) (1004376888244591774442869831063525860338395713782619077481808279896737900756685570920205664505034721) := rfl
  have hBridge2 : q11EdgeS001G033082P00LogP3 = N3.frac (27414438558091015385770740277939832446011625682432017978910683994761) (178411371977376889480379787369843403333441808460871461832964209647607388809) := rfl
  have hBridge3 : q11EdgeS001G033082P00LogY = N3.frac (173645377211) (2372668632763) := rfl
  have hInt4 : (2372668632763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2372668632763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5629556440897443757014169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (173645377211 : Int) * (173645377211 : Int) * (5629556440897443757014169 : Int) = (30152717026750478138521 : Int) * 2372668632763 * 2372668632763 := rfl
  have hBridge8 : (q11EdgeS001G033082P00LogY * q11EdgeS001G033082P00LogY) = N3.frac (30152717026750478138521) (5629556440897443757014169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082P00LogY ^ 2) = (q11EdgeS001G033082P00LogY * q11EdgeS001G033082P00LogY) := pow_two q11EdgeS001G033082P00LogY
  have hBridge10 : (q11EdgeS001G033082P00LogY ^ 2) = N3.frac (30152717026750478138521) (5629556440897443757014169) := hBridge9.trans hBridge8
  have hInt11 : (178411371977376889480379787369843403333441808460871461832964209647607388809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5629556440897443757014169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1004376888244591774442869831063525860338395713782619077481808279896737900756685570920205664505034721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27414438558091015385770740277939832446011625682432017978910683994761 : Int) * (30152717026750478138521 : Int) * (1004376888244591774442869831063525860338395713782619077481808279896737900756685570920205664505034721 : Int) = (826619808289355786497831831061268353873098415123528220673114907367078194260493103396288481 : Int) * 178411371977376889480379787369843403333441808460871461832964209647607388809 * 5629556440897443757014169 := rfl
  have hBridge15 : (q11EdgeS001G033082P00LogP3 * (q11EdgeS001G033082P00LogY ^ 2)) = N3.frac (826619808289355786497831831061268353873098415123528220673114907367078194260493103396288481) (1004376888244591774442869831063525860338395713782619077481808279896737900756685570920205664505034721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1004376888244591774442869831063525860338395713782619077481808279896737900756685570920205664505034721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1004376888244591774442869831063525860338395713782619077481808279896737900756685570920205664505034721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (826619808289355786497831831061268353873098415123528220673114907367078194260493103396288481 : Int) * 1004376888244591774442869831063525860338395713782619077481808279896737900756685570920205664505034721 = (826619808289355786497831831061268353873098415123528220673114907367078194260493103396288481 : Int) * 1004376888244591774442869831063525860338395713782619077481808279896737900756685570920205664505034721 := rfl
  have hBridge19 : (q11EdgeS001G033082P00LogP3 * (q11EdgeS001G033082P00LogY ^ 2)) = q11EdgeS001G033082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082P00LogY ^ 2) 3 q11EdgeS001G033082P00LogP3 q11EdgeS001G033082P00LogP4 q11EdgeS001G033082P00LogP3_exact hBridge19
theorem q11EdgeS001G033082P00LogP5_exact : (q11EdgeS001G033082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G033082P00LogP5 := by
  have hBridge1 : q11EdgeS001G033082P00LogP5 = N3.frac (24924833168055674253094376380515034681361729247184754071922257821142282085263286070400110996664782468201194676601) (5654196380305873687030311862662227360078243146198426226349477860001737435769955904046150445688938422649601539490058633961849) := rfl
  have hBridge2 : q11EdgeS001G033082P00LogP4 = N3.frac (826619808289355786497831831061268353873098415123528220673114907367078194260493103396288481) (1004376888244591774442869831063525860338395713782619077481808279896737900756685570920205664505034721) := rfl
  have hBridge3 : q11EdgeS001G033082P00LogY = N3.frac (173645377211) (2372668632763) := rfl
  have hInt4 : (2372668632763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2372668632763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5629556440897443757014169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (173645377211 : Int) * (173645377211 : Int) * (5629556440897443757014169 : Int) = (30152717026750478138521 : Int) * 2372668632763 * 2372668632763 := rfl
  have hBridge8 : (q11EdgeS001G033082P00LogY * q11EdgeS001G033082P00LogY) = N3.frac (30152717026750478138521) (5629556440897443757014169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082P00LogY ^ 2) = (q11EdgeS001G033082P00LogY * q11EdgeS001G033082P00LogY) := pow_two q11EdgeS001G033082P00LogY
  have hBridge10 : (q11EdgeS001G033082P00LogY ^ 2) = N3.frac (30152717026750478138521) (5629556440897443757014169) := hBridge9.trans hBridge8
  have hInt11 : (1004376888244591774442869831063525860338395713782619077481808279896737900756685570920205664505034721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5629556440897443757014169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5654196380305873687030311862662227360078243146198426226349477860001737435769955904046150445688938422649601539490058633961849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (826619808289355786497831831061268353873098415123528220673114907367078194260493103396288481 : Int) * (30152717026750478138521 : Int) * (5654196380305873687030311862662227360078243146198426226349477860001737435769955904046150445688938422649601539490058633961849 : Int) = (24924833168055674253094376380515034681361729247184754071922257821142282085263286070400110996664782468201194676601 : Int) * 1004376888244591774442869831063525860338395713782619077481808279896737900756685570920205664505034721 * 5629556440897443757014169 := rfl
  have hBridge15 : (q11EdgeS001G033082P00LogP4 * (q11EdgeS001G033082P00LogY ^ 2)) = N3.frac (24924833168055674253094376380515034681361729247184754071922257821142282085263286070400110996664782468201194676601) (5654196380305873687030311862662227360078243146198426226349477860001737435769955904046150445688938422649601539490058633961849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5654196380305873687030311862662227360078243146198426226349477860001737435769955904046150445688938422649601539490058633961849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5654196380305873687030311862662227360078243146198426226349477860001737435769955904046150445688938422649601539490058633961849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24924833168055674253094376380515034681361729247184754071922257821142282085263286070400110996664782468201194676601 : Int) * 5654196380305873687030311862662227360078243146198426226349477860001737435769955904046150445688938422649601539490058633961849 = (24924833168055674253094376380515034681361729247184754071922257821142282085263286070400110996664782468201194676601 : Int) * 5654196380305873687030311862662227360078243146198426226349477860001737435769955904046150445688938422649601539490058633961849 := rfl
  have hBridge19 : (q11EdgeS001G033082P00LogP4 * (q11EdgeS001G033082P00LogY ^ 2)) = q11EdgeS001G033082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082P00LogY ^ 2) 4 q11EdgeS001G033082P00LogP4 q11EdgeS001G033082P00LogP5 q11EdgeS001G033082P00LogP4_exact hBridge19
theorem q11EdgeS001G033082P00LogP6_exact : (q11EdgeS001G033082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G033082P00LogP6 := by
  have hBridge1 : q11EdgeS001G033082P00LogP6 = N3.frac (751551441455347390766097537447961755495858571139312003610949908867585942802651362804896338617721399801965234304860564964829853075447121) (31830617650849943627085655021027016754853462440366083322959365304611092699597266640822328330715966796561241467099452767460994041083604202011298438481) := rfl
  have hBridge2 : q11EdgeS001G033082P00LogP5 = N3.frac (24924833168055674253094376380515034681361729247184754071922257821142282085263286070400110996664782468201194676601) (5654196380305873687030311862662227360078243146198426226349477860001737435769955904046150445688938422649601539490058633961849) := rfl
  have hBridge3 : q11EdgeS001G033082P00LogY = N3.frac (173645377211) (2372668632763) := rfl
  have hInt4 : (2372668632763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2372668632763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5629556440897443757014169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (173645377211 : Int) * (173645377211 : Int) * (5629556440897443757014169 : Int) = (30152717026750478138521 : Int) * 2372668632763 * 2372668632763 := rfl
  have hBridge8 : (q11EdgeS001G033082P00LogY * q11EdgeS001G033082P00LogY) = N3.frac (30152717026750478138521) (5629556440897443757014169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082P00LogY ^ 2) = (q11EdgeS001G033082P00LogY * q11EdgeS001G033082P00LogY) := pow_two q11EdgeS001G033082P00LogY
  have hBridge10 : (q11EdgeS001G033082P00LogY ^ 2) = N3.frac (30152717026750478138521) (5629556440897443757014169) := hBridge9.trans hBridge8
  have hInt11 : (5654196380305873687030311862662227360078243146198426226349477860001737435769955904046150445688938422649601539490058633961849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5629556440897443757014169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (31830617650849943627085655021027016754853462440366083322959365304611092699597266640822328330715966796561241467099452767460994041083604202011298438481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24924833168055674253094376380515034681361729247184754071922257821142282085263286070400110996664782468201194676601 : Int) * (30152717026750478138521 : Int) * (31830617650849943627085655021027016754853462440366083322959365304611092699597266640822328330715966796561241467099452767460994041083604202011298438481 : Int) = (751551441455347390766097537447961755495858571139312003610949908867585942802651362804896338617721399801965234304860564964829853075447121 : Int) * 5654196380305873687030311862662227360078243146198426226349477860001737435769955904046150445688938422649601539490058633961849 * 5629556440897443757014169 := rfl
  have hBridge15 : (q11EdgeS001G033082P00LogP5 * (q11EdgeS001G033082P00LogY ^ 2)) = N3.frac (751551441455347390766097537447961755495858571139312003610949908867585942802651362804896338617721399801965234304860564964829853075447121) (31830617650849943627085655021027016754853462440366083322959365304611092699597266640822328330715966796561241467099452767460994041083604202011298438481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (31830617650849943627085655021027016754853462440366083322959365304611092699597266640822328330715966796561241467099452767460994041083604202011298438481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (31830617650849943627085655021027016754853462440366083322959365304611092699597266640822328330715966796561241467099452767460994041083604202011298438481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (751551441455347390766097537447961755495858571139312003610949908867585942802651362804896338617721399801965234304860564964829853075447121 : Int) * 31830617650849943627085655021027016754853462440366083322959365304611092699597266640822328330715966796561241467099452767460994041083604202011298438481 = (751551441455347390766097537447961755495858571139312003610949908867585942802651362804896338617721399801965234304860564964829853075447121 : Int) * 31830617650849943627085655021027016754853462440366083322959365304611092699597266640822328330715966796561241467099452767460994041083604202011298438481 := rfl
  have hBridge19 : (q11EdgeS001G033082P00LogP5 * (q11EdgeS001G033082P00LogY ^ 2)) = q11EdgeS001G033082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082P00LogY ^ 2) 5 q11EdgeS001G033082P00LogP5 q11EdgeS001G033082P00LogP6 q11EdgeS001G033082P00LogP5_exact hBridge19
def q11EdgeS001G033082P00LogPositive : QI := ⟨((842736025985 : Rat) / 549755813888), ((1685472051971 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G033082P00LogPositive_exact : logPos q11EdgeS001G033082P00LogArgument q11EdgeS001G033082P00LogK = q11EdgeS001G033082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G033082P00LogArgument q11EdgeS001G033082P00LogK q11EdgeS001G033082P00LogDown q11EdgeS001G033082P00LogUp q11EdgeS001G033082P00LogY q11EdgeS001G033082P00LogH0 q11EdgeS001G033082P00LogP6 q11EdgeS001G033082P00LogPositive
    q11EdgeS001G033082P00LogDown_exact q11EdgeS001G033082P00LogUp_exact q11EdgeS001G033082P00LogY_exact q11EdgeS001G033082P00LogH0_exact q11EdgeS001G033082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G033082P00LogDown = N3.frac (1273157004987) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G033082P00LogUp = N3.frac (318289251247) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G033082P00LogY = N3.frac (173645377211) (2372668632763) := rfl
  have hBridge7 : q11EdgeS001G033082P00LogH0 = N3.frac (19626882119961828001670323238239452205751215284516458209966057563842918885103249367463518629665967056531446298865540984465387532) (19591790457759852325560030604124617802671112501577546874300940784906020214942897207519911294312171634480869334333053166677806785) := rfl
  have hBridge8 : q11EdgeS001G033082P00LogP6 = N3.frac (751551441455347390766097537447961755495858571139312003610949908867585942802651362804896338617721399801965234304860564964829853075447121) (31830617650849943627085655021027016754853462440366083322959365304611092699597266640822328330715966796561241467099452767460994041083604202011298438481) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1273157004987 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1273157004986 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G033082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2372668632763 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2372668632762 rfl
  have hInt15 : (0 : Int) * 2372668632763 ≤ (173645377211 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 173645377211 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G033082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2372668632763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19591790457759852325560030604124617802671112501577546874300940784906020214942897207519911294312171634480869334333053166677806785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (46484826678792258721079303771768793830333597828474154822867157393527591050836203299484318612774701970493115230771659191460819375501434696955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (173645377211 : Int) * (19626882119961828001670323238239452205751215284516458209966057563842918885103249367463518629665967056531446298865540984465387532 : Int) * (46484826678792258721079303771768793830333597828474154822867157393527591050836203299484318612774701970493115230771659191460819375501434696955 : Int) = (3408117349196602976271145616768388697809675761701529073607273905180043364555029305094999842729672664460502353849896705617072509167436333252 : Int) * 2372668632763 * 19591790457759852325560030604124617802671112501577546874300940784906020214942897207519911294312171634480869334333053166677806785 := rfl
  have hBridge21 : (q11EdgeS001G033082P00LogY * q11EdgeS001G033082P00LogH0) = N3.frac (3408117349196602976271145616768388697809675761701529073607273905180043364555029305094999842729672664460502353849896705617072509167436333252) (46484826678792258721079303771768793830333597828474154822867157393527591050836203299484318612774701970493115230771659191460819375501434696955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (46484826678792258721079303771768793830333597828474154822867157393527591050836203299484318612774701970493115230771659191460819375501434696955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (46484826678792258721079303771768793830333597828474154822867157393527591050836203299484318612774701970493115230771659191460819375501434696955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (3408117349196602976271145616768388697809675761701529073607273905180043364555029305094999842729672664460502353849896705617072509167436333252 : Int) * (46484826678792258721079303771768793830333597828474154822867157393527591050836203299484318612774701970493115230771659191460819375501434696955 : Int) = (6816234698393205952542291233536777395619351523403058147214547810360086729110058610189999685459345328921004707699793411234145018334872666504 : Int) * 1 * 46484826678792258721079303771768793830333597828474154822867157393527591050836203299484318612774701970493115230771659191460819375501434696955 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G033082P00LogY * q11EdgeS001G033082P00LogH0)) = N3.frac (6816234698393205952542291233536777395619351523403058147214547810360086729110058610189999685459345328921004707699793411234145018334872666504) (46484826678792258721079303771768793830333597828474154822867157393527591050836203299484318612774701970493115230771659191460819375501434696955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2372668632763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (31830617650849943627085655021027016754853462440366083322959365304611092699597266640822328330715966796561241467099452767460994041083604202011298438481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (75523508061643950650552946233030457859822857872799968339083333044297860334996897321411863562442133036090665761740758845117173306390725432962389120709071136553003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (173645377211 : Int) * (751551441455347390766097537447961755495858571139312003610949908867585942802651362804896338617721399801965234304860564964829853075447121 : Int) * (75523508061643950650552946233030457859822857872799968339083333044297860334996897321411863562442133036090665761740758845117173306390725432962389120709071136553003 : Int) = (130503433544984580482623625160569517316180113933793310898043591015338034888927466425179439717027018797919193809975510174076450785719723768528959531 : Int) * 2372668632763 * 31830617650849943627085655021027016754853462440366083322959365304611092699597266640822328330715966796561241467099452767460994041083604202011298438481 := rfl
  have hBridge31 : (q11EdgeS001G033082P00LogY * q11EdgeS001G033082P00LogP6) = N3.frac (130503433544984580482623625160569517316180113933793310898043591015338034888927466425179439717027018797919193809975510174076450785719723768528959531) (75523508061643950650552946233030457859822857872799968339083333044297860334996897321411863562442133036090665761740758845117173306390725432962389120709071136553003) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2372668632763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2372668632763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5629556440897443757014169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (173645377211 : Int) * (173645377211 : Int) * (5629556440897443757014169 : Int) = (30152717026750478138521 : Int) * 2372668632763 * 2372668632763 := rfl
  have hBridge36 : (q11EdgeS001G033082P00LogY * q11EdgeS001G033082P00LogY) = N3.frac (30152717026750478138521) (5629556440897443757014169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G033082P00LogY ^ 2) = (q11EdgeS001G033082P00LogY * q11EdgeS001G033082P00LogY) := pow_two q11EdgeS001G033082P00LogY
  have hBridge38 : (q11EdgeS001G033082P00LogY ^ 2) = N3.frac (30152717026750478138521) (5629556440897443757014169) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5629556440897443757014169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5629556440897443757014169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5629556440897443757014169 - (30152717026750478138521 : Int) * 1) * (5629556440897443757014169 : Int) = (5599403723870693278875648 : Int) * 1 * 5629556440897443757014169 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G033082P00LogY ^ 2)) = N3.frac (5599403723870693278875648) (5629556440897443757014169) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (75523508061643950650552946233030457859822857872799968339083333044297860334996897321411863562442133036090665761740758845117173306390725432962389120709071136553003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5629556440897443757014169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (75118993249267857080898846307763877902563972051983848436130610249943671222256904441887753004581211660356319806017744486962060489558401354192422625679297505918976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5599403723870693278875648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (130503433544984580482623625160569517316180113933793310898043591015338034888927466425179439717027018797919193809975510174076450785719723768528959531 : Int) * 5629556440897443757014169 * (75118993249267857080898846307763877902563972051983848436130610249943671222256904441887753004581211660356319806017744486962060489558401354192422625679297505918976 : Int) = (130503433544984580482623625160569517316180113933793310898043591015338034888927466425179439717027018797919193809975510174076450785719723768528959531 : Int) * 75523508061643950650552946233030457859822857872799968339083333044297860334996897321411863562442133036090665761740758845117173306390725432962389120709071136553003 * (5599403723870693278875648 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G033082P00LogY * q11EdgeS001G033082P00LogP6) / ((1 : Rat) - (q11EdgeS001G033082P00LogY ^ 2))) = N3.frac (130503433544984580482623625160569517316180113933793310898043591015338034888927466425179439717027018797919193809975510174076450785719723768528959531) (75118993249267857080898846307763877902563972051983848436130610249943671222256904441887753004581211660356319806017744486962060489558401354192422625679297505918976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (75118993249267857080898846307763877902563972051983848436130610249943671222256904441887753004581211660356319806017744486962060489558401354192422625679297505918976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (37559496624633928540449423153881938951281986025991924218065305124971835611128452220943876502290605830178159903008872243481030244779200677096211312839648752959488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (130503433544984580482623625160569517316180113933793310898043591015338034888927466425179439717027018797919193809975510174076450785719723768528959531 : Int) * (37559496624633928540449423153881938951281986025991924218065305124971835611128452220943876502290605830178159903008872243481030244779200677096211312839648752959488 : Int) = (130503433544984580482623625160569517316180113933793310898043591015338034888927466425179439717027018797919193809975510174076450785719723768528959531 : Int) * 1 * 75118993249267857080898846307763877902563972051983848436130610249943671222256904441887753004581211660356319806017744486962060489558401354192422625679297505918976 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G033082P00LogY * q11EdgeS001G033082P00LogP6) / ((1 : Rat) - (q11EdgeS001G033082P00LogY ^ 2)))) = N3.frac (130503433544984580482623625160569517316180113933793310898043591015338034888927466425179439717027018797919193809975510174076450785719723768528959531) (37559496624633928540449423153881938951281986025991924218065305124971835611128452220943876502290605830178159903008872243481030244779200677096211312839648752959488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS001G033082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G033082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G033082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G033082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((318289251247 : Int) * 1099511627776 - (1273157004987 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS001G033082P00LogUp - q11EdgeS001G033082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1273157004987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1273157004987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1273157004987 : Int) = (1 : Int) * 1099511627776 * (1273157004987 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G033082P00LogUp - q11EdgeS001G033082P00LogDown) / q11EdgeS001G033082P00LogDown) = N3.frac (1) (1273157004987) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (46484826678792258721079303771768793830333597828474154822867157393527591050836203299484318612774701970493115230771659191460819375501434696955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (37559496624633928540449423153881938951281986025991924218065305124971835611128452220943876502290605830178159903008872243481030244779200677096211312839648752959488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2065772314354866069724718273463506642320509231429555831993591781873450958612064872151913207625983320659798794665487973391456663462856037240291622206180681412771840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((6816234698393205952542291233536777395619351523403058147214547810360086729110058610189999685459345328921004707699793411234145018334872666504 : Int) * 37559496624633928540449423153881938951281986025991924218065305124971835611128452220943876502290605830178159903008872243481030244779200677096211312839648752959488 - (130503433544984580482623625160569517316180113933793310898043591015338034888927466425179439717027018797919193809975510174076450785719723768528959531 : Int) * 46484826678792258721079303771768793830333597828474154822867157393527591050836203299484318612774701970493115230771659191460819375501434696955) * (2065772314354866069724718273463506642320509231429555831993591781873450958612064872151913207625983320659798794665487973391456663462856037240291622206180681412771840 : Int) = (302911507563163848245290033411112089035090718590840733031543303473293066843478484140028840373315716962165980164284150982236693694752788668660372678032914564296387 : Int) * 46484826678792258721079303771768793830333597828474154822867157393527591050836203299484318612774701970493115230771659191460819375501434696955 * 37559496624633928540449423153881938951281986025991924218065305124971835611128452220943876502290605830178159903008872243481030244779200677096211312839648752959488 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G033082P00LogY * q11EdgeS001G033082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G033082P00LogY * q11EdgeS001G033082P00LogP6) / ((1 : Rat) - (q11EdgeS001G033082P00LogY ^ 2))))) = N3.frac (302911507563163848245290033411112089035090718590840733031543303473293066843478484140028840373315716962165980164284150982236693694752788668660372678032914564296387) (2065772314354866069724718273463506642320509231429555831993591781873450958612064872151913207625983320659798794665487973391456663462856037240291622206180681412771840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G033082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (2065772314354866069724718273463506642320509231429555831993591781873450958612064872151913207625983320659798794665487973391456663462856037240291622206180681412771840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (197007399974333388302299334856367744667101786749797423552855661570878120289999472823325463068579036775569800821827695216317812296186069225339090557687824384000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((302911507563163848245290033411112089035090718590840733031543303473293066843478484140028840373315716962165980164284150982236693694752788668660372678032914564296387 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 2065772314354866069724718273463506642320509231429555831993591781873450958612064872151913207625983320659798794665487973391456663462856037240291622206180681412771840) * (197007399974333388302299334856367744667101786749797423552855661570878120289999472823325463068579036775569800821827695216317812296186069225339090557687824384000000000000000000000 : Int) = (301998140173997951007180125504084887733641097319941835134985175132357177832471197345119765732525306624625865644007925461435676859061347118467077085093983144653724709109044770131 : Int) * 2065772314354866069724718273463506642320509231429555831993591781873450958612064872151913207625983320659798794665487973391456663462856037240291622206180681412771840 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G033082P00LogY * q11EdgeS001G033082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G033082P00LogY * q11EdgeS001G033082P00LogP6) / ((1 : Rat) - (q11EdgeS001G033082P00LogY ^ 2))))) + ((q11EdgeS001G033082P00LogK : Rat) * L2.lo)) = N3.frac (301998140173997951007180125504084887733641097319941835134985175132357177832471197345119765732525306624625865644007925461435676859061347118467077085093983144653724709109044770131) (197007399974333388302299334856367744667101786749797423552855661570878120289999472823325463068579036775569800821827695216317812296186069225339090557687824384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (46484826678792258721079303771768793830333597828474154822867157393527591050836203299484318612774701970493115230771659191460819375501434696955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (37559496624633928540449423153881938951281986025991924218065305124971835611128452220943876502290605830178159903008872243481030244779200677096211312839648752959488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (229530257150540674413857585940389626924501025714395092443732420208161217623562763572434800847331480073310977185054219265717407051428448582254624689575631268085760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((6816234698393205952542291233536777395619351523403058147214547810360086729110058610189999685459345328921004707699793411234145018334872666504 : Int) * 37559496624633928540449423153881938951281986025991924218065305124971835611128452220943876502290605830178159903008872243481030244779200677096211312839648752959488 + (130503433544984580482623625160569517316180113933793310898043591015338034888927466425179439717027018797919193809975510174076450785719723768528959531 : Int) * 46484826678792258721079303771768793830333597828474154822867157393527591050836203299484318612774701970493115230771659191460819375501434696955) * (229530257150540674413857585940389626924501025714395092443732420208161217623562763572434800847331480073310977185054219265717407051428448582254624689575631268085760 : Int) = (33656834173686467069219997968329464181539820137527279204897335637499094626498907924874069154958054077837205904039102454839532333430215230916311316405272527760533 : Int) * 46484826678792258721079303771768793830333597828474154822867157393527591050836203299484318612774701970493115230771659191460819375501434696955 * 37559496624633928540449423153881938951281986025991924218065305124971835611128452220943876502290605830178159903008872243481030244779200677096211312839648752959488 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G033082P00LogY * q11EdgeS001G033082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G033082P00LogY * q11EdgeS001G033082P00LogP6) / ((1 : Rat) - (q11EdgeS001G033082P00LogY ^ 2))))) = N3.frac (33656834173686467069219997968329464181539820137527279204897335637499094626498907924874069154958054077837205904039102454839532333430215230916311316405272527760533) (229530257150540674413857585940389626924501025714395092443732420208161217623562763572434800847331480073310977185054219265717407051428448582254624689575631268085760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (229530257150540674413857585940389626924501025714395092443732420208161217623562763572434800847331480073310977185054219265717407051428448582254624689575631268085760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1273157004987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2065772314354866069724718273463506642320509231429555831993591781873450958612064872151913207625983320659798794665487973391456663462856037240291622206180681412771840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((33656834173686467069219997968329464181539820137527279204897335637499094626498907924874069154958054077837205904039102454839532333430215230916311316405272527760533 : Int) * 1273157004987 + (1 : Int) * 229530257150540674413857585940389626924501025714395092443732420208161217623562763572434800847331480073310977185054219265717407051428448582254624689575631268085760) * (2065772314354866069724718273463506642320509231429555831993591781873450958612064872151913207625983320659798794665487973391456663462856037240291622206180681412771840 : Int) = (302911507564800762589598524835097293102229247361526790307996279683893010659860568626821319672583364960195746050368752564945850838401187794147890807643400601293117 : Int) * 229530257150540674413857585940389626924501025714395092443732420208161217623562763572434800847331480073310977185054219265717407051428448582254624689575631268085760 * 1273157004987 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G033082P00LogY * q11EdgeS001G033082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G033082P00LogY * q11EdgeS001G033082P00LogP6) / ((1 : Rat) - (q11EdgeS001G033082P00LogY ^ 2))))) + ((q11EdgeS001G033082P00LogUp - q11EdgeS001G033082P00LogDown) / q11EdgeS001G033082P00LogDown)) = N3.frac (302911507564800762589598524835097293102229247361526790307996279683893010659860568626821319672583364960195746050368752564945850838401187794147890807643400601293117) (2065772314354866069724718273463506642320509231429555831993591781873450958612064872151913207625983320659798794665487973391456663462856037240291622206180681412771840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G033082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (2065772314354866069724718273463506642320509231429555831993591781873450958612064872151913207625983320659798794665487973391456663462856037240291622206180681412771840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (197007399974333388302299334856367744667101786749797423552855661570878120289999472823325463068579036775569800821827695216317812296186069225339090557687824384000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((302911507564800762589598524835097293102229247361526790307996279683893010659860568626821319672583364960195746050368752564945850838401187794147890807643400601293117 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 2065772314354866069724718273463506642320509231429555831993591781873450958612064872151913207625983320659798794665487973391456663462856037240291622206180681412771840) * (197007399974333388302299334856367744667101786749797423552855661570878120289999472823325463068579036775569800821827695216317812296186069225339090557687824384000000000000000000000 : Int) = (301998140174154059324406538854447182522629970355145108008014311282093492175005192787561647028348573392350245402970229407361270686593102095909859626038673668895869603176080575149 : Int) * 2065772314354866069724718273463506642320509231429555831993591781873450958612064872151913207625983320659798794665487973391456663462856037240291622206180681412771840 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G033082P00LogY * q11EdgeS001G033082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G033082P00LogY * q11EdgeS001G033082P00LogP6) / ((1 : Rat) - (q11EdgeS001G033082P00LogY ^ 2))))) + ((q11EdgeS001G033082P00LogUp - q11EdgeS001G033082P00LogDown) / q11EdgeS001G033082P00LogDown)) + ((q11EdgeS001G033082P00LogK : Rat) * L2.hi)) = N3.frac (301998140174154059324406538854447182522629970355145108008014311282093492175005192787561647028348573392350245402970229407361270686593102095909859626038673668895869603176080575149) (197007399974333388302299334856367744667101786749797423552855661570878120289999472823325463068579036775569800821827695216317812296186069225339090557687824384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (197007399974333388302299334856367744667101786749797423552855661570878120289999472823325463068579036775569800821827695216317812296186069225339090557687824384000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1685472051970 : Int) * 197007399974333388302299334856367744667101786749797423552855661570878120289999472823325463068579036775569800821827695216317812296186069225339090557687824384000000000000000000000 ≤ (301998140173997951007180125504084887733641097319941835134985175132357177832471197345119765732525306624625865644007925461435676859061347118467077085093983144653724709109044770131 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22885666834063867104059624316865363585657757457338934306657846456006691819745752892322967710177184106110842725080858712845203508357754376805650136242890293877909891195554758656 rfl
  have hInt114 : (301998140173997951007180125504084887733641097319941835134985175132357177832471197345119765732525306624625865644007925461435676859061347118467077085093983144653724709109044770131 : Int) * 1099511627776 < ((1685472051970 : Int)+1) * 197007399974333388302299334856367744667101786749797423552855661570878120289999472823325463068579036775569800821827695216317812296186069225339090557687824384000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 174121733140269521198239710539502381081444029292458489246197815114871428470253719931002495358401852669458958096746836503472608787828314848533440421444934090122090108804445241343 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G033082P00LogY * q11EdgeS001G033082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G033082P00LogY * q11EdgeS001G033082P00LogP6) / ((1 : Rat) - (q11EdgeS001G033082P00LogY ^ 2))))) + ((q11EdgeS001G033082P00LogK : Rat) * L2.lo))) = N3.frac (1685472051970) 1099511627776 := root129_rdn_cert (1685472051970 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (197007399974333388302299334856367744667101786749797423552855661570878120289999472823325463068579036775569800821827695216317812296186069225339090557687824384000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1685472051971 : Int)-1) * 197007399974333388302299334856367744667101786749797423552855661570878120289999472823325463068579036775569800821827695216317812296186069225339090557687824384000000000000000000000 < (301998140174154059324406538854447182522629970355145108008014311282093492175005192787561647028348573392350245402970229407361270686593102095909859626038673668895869603176080575149 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 194528576817049791503124167092783595673802065124308590178358102394375253355983972738731201504696072202740178932998411001703323086461747873695697230286411551171532729811283738623 rfl
  have hInt118 : (301998140174154059324406538854447182522629970355145108008014311282093492175005192787561647028348573392350245402970229407361270686593102095909859626038673668895869603176080575149 : Int) * 1099511627776 ≤ (1685472051971 : Int) * 197007399974333388302299334856367744667101786749797423552855661570878120289999472823325463068579036775569800821827695216317812296186069225339090557687824384000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2478823157283596799175167763584148993299721625488833374497559176502866934015500084594261563882964572829621888829284214614489209724321351643393327401412832828467270188716261376 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G033082P00LogY * q11EdgeS001G033082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G033082P00LogY * q11EdgeS001G033082P00LogP6) / ((1 : Rat) - (q11EdgeS001G033082P00LogY ^ 2))))) + ((q11EdgeS001G033082P00LogUp - q11EdgeS001G033082P00LogDown) / q11EdgeS001G033082P00LogDown)) + ((q11EdgeS001G033082P00LogK : Rat) * L2.hi))) = N3.frac (1685472051971) 1099511627776 := root129_rup_cert (1685472051971 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G033082P00LogPositive.lo = N3.frac (842736025985) (549755813888) := rfl
  have hBridge121 : q11EdgeS001G033082P00LogPositive.hi = N3.frac (1685472051971) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1685472051970 : Int) * 549755813888 = (842736025985 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G033082P00LogY * q11EdgeS001G033082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G033082P00LogY * q11EdgeS001G033082P00LogP6) / ((1 : Rat) - (q11EdgeS001G033082P00LogY ^ 2))))) + ((q11EdgeS001G033082P00LogK : Rat) * L2.lo))) = q11EdgeS001G033082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1685472051971 : Int) * 1099511627776 = (1685472051971 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G033082P00LogY * q11EdgeS001G033082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G033082P00LogY * q11EdgeS001G033082P00LogP6) / ((1 : Rat) - (q11EdgeS001G033082P00LogY ^ 2))))) + ((q11EdgeS001G033082P00LogUp - q11EdgeS001G033082P00LogDown) / q11EdgeS001G033082P00LogDown)) + ((q11EdgeS001G033082P00LogK : Rat) * L2.hi))) = q11EdgeS001G033082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G033082P00LogValue : QI := ⟨((842736025985 : Rat) / 549755813888), ((1685472051971 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G033082P00LogValue_exact : logI q11EdgeS001G033082P00LogArgument = q11EdgeS001G033082P00LogValue := by
  refine q11LogI082_exact q11EdgeS001G033082P00LogArgument q11EdgeS001G033082P00LogK q11EdgeS001G033082P00LogPositive q11EdgeS001G033082P00LogValue q11EdgeS001G033082P00LogK_exact q11EdgeS001G033082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G033082P00LogArgument = N3.frac (116531672721170666352308756626510403305452241) (25159491064179920738934272409712206025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25159491064179920738934272409712206025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25159491064179920738934272409712206024999999 rfl
  have hInt7 : (0 : Int) * 25159491064179920738934272409712206025000000 < (116531672721170666352308756626510403305452241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116531672721170666352308756626510403305452240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G033082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G033082P00LogPositive.lo = N3.frac (842736025985) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G033082P00LogPositive.hi = N3.frac (1685472051971) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G033082P00LogValue.lo = N3.frac (842736025985) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G033082P00LogValue.hi = N3.frac (1685472051971) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (842736025985 : Int) * 549755813888 = (842736025985 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G033082P00LogPositive.lo = q11EdgeS001G033082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1685472051971 : Int) * 1099511627776 = (1685472051971 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G033082P00LogPositive.hi = q11EdgeS001G033082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G033082P00AtanMagnitude : Rat := ((10775627315315190737079 : Rat) / 646164594050000000000)
def q11EdgeS001G033082P00AtanReduced : Rat := ((646164594050000000000 : Rat) / 10775627315315190737079)
def q11EdgeS001G033082P00AtanRatio : Rat := ((646164594050000000000 : Rat) / 10775627315315190737079)
def q11EdgeS001G033082P00AtanDown : Rat := ((65932633323 : Rat) / 1099511627776)
def q11EdgeS001G033082P00AtanUp : Rat := ((16483158331 : Rat) / 274877906944)
def q11EdgeS001G033082P00AtanIndex : Nat := 0
theorem q11EdgeS001G033082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G033082P00AtanArgument = q11EdgeS001G033082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS001G033082P00AtanArgument = N3.frac (10775627315315190737079) (646164594050000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (646164594050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 646164594049999999999 rfl
  have hInt5 : (0 : Int) * 646164594050000000000 ≤ (10775627315315190737079 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10775627315315190737079 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G033082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G033082P00AtanMagnitude = N3.frac (10775627315315190737079) (646164594050000000000) := rfl
  have hInt8 : (646164594050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (646164594050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (10775627315315190737079 : Int) * 646164594050000000000 = (10775627315315190737079 : Int) * 646164594050000000000 := rfl
  have hBridge11 : q11EdgeS001G033082P00AtanArgument = q11EdgeS001G033082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G033082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS001G033082P00AtanMagnitude = q11EdgeS001G033082P00AtanReduced := by
  have hBridge1 : q11EdgeS001G033082P00AtanMagnitude = N3.frac (10775627315315190737079) (646164594050000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (646164594050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 646164594049999999999 rfl
  have hInt5 : (1 : Int) * 646164594050000000000 < (10775627315315190737079 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10129462721265190737078 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G033082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (646164594050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10775627315315190737079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (10775627315315190737079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 646164594050000000000 * (10775627315315190737079 : Int) = (646164594050000000000 : Int) * 1 * (10775627315315190737079 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G033082P00AtanMagnitude) = N3.frac (646164594050000000000) (10775627315315190737079) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G033082P00AtanReduced = N3.frac (646164594050000000000) (10775627315315190737079) := rfl
  have hInt14 : (10775627315315190737079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (10775627315315190737079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (646164594050000000000 : Int) * 10775627315315190737079 = (646164594050000000000 : Int) * 10775627315315190737079 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G033082P00AtanMagnitude) = q11EdgeS001G033082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G033082P00AtanIndex_exact : atIdx q11EdgeS001G033082P00AtanReduced = q11EdgeS001G033082P00AtanIndex := by
  have hBridge1 : q11EdgeS001G033082P00AtanReduced = N3.frac (646164594050000000000) (10775627315315190737079) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (10775627315315190737079 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10775627315315190737078 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (646164594050000000000 : Int) * 8 < (1 : Int) * 10775627315315190737079 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5606310562915190737078 rfl
  have hBridge13 : q11EdgeS001G033082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G033082P00AtanIndex]
theorem q11EdgeS001G033082P00AtanRatio_exact : (q11EdgeS001G033082P00AtanReduced - (q11EdgeS001G033082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS001G033082P00AtanReduced * ((q11EdgeS001G033082P00AtanIndex : Rat) / 4)) = q11EdgeS001G033082P00AtanRatio := by
  have hBridge1 : q11EdgeS001G033082P00AtanReduced = N3.frac (646164594050000000000) (10775627315315190737079) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G033082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G033082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G033082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G033082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (10775627315315190737079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10775627315315190737079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((646164594050000000000 : Int) * 1 - (0 : Int) * 10775627315315190737079) * (10775627315315190737079 : Int) = (646164594050000000000 : Int) * 10775627315315190737079 * 1 := rfl
  have hBridge16 : (q11EdgeS001G033082P00AtanReduced - ((q11EdgeS001G033082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (646164594050000000000) (10775627315315190737079) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (10775627315315190737079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (646164594050000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 10775627315315190737079 * 1 := rfl
  have hBridge22 : (q11EdgeS001G033082P00AtanReduced * ((q11EdgeS001G033082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G033082P00AtanReduced * ((q11EdgeS001G033082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (10775627315315190737079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10775627315315190737079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (646164594050000000000 : Int) * 1 * (10775627315315190737079 : Int) = (646164594050000000000 : Int) * 10775627315315190737079 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G033082P00AtanReduced - ((q11EdgeS001G033082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G033082P00AtanReduced * ((q11EdgeS001G033082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (646164594050000000000) (10775627315315190737079) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G033082P00AtanRatio = N3.frac (646164594050000000000) (10775627315315190737079) := rfl
  have hInt35 : (10775627315315190737079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (10775627315315190737079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (646164594050000000000 : Int) * 10775627315315190737079 = (646164594050000000000 : Int) * 10775627315315190737079 := rfl
  have hBridge38 : ((q11EdgeS001G033082P00AtanReduced - ((q11EdgeS001G033082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G033082P00AtanReduced * ((q11EdgeS001G033082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G033082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G033082P00AtanDown_exact : rdn q11EdgeS001G033082P00AtanRatio = q11EdgeS001G033082P00AtanDown := by
  have hBridge1 : q11EdgeS001G033082P00AtanRatio = N3.frac (646164594050000000000) (10775627315315190737079) := rfl
  have hInt2 : 0 < (10775627315315190737079 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (65932633323 : Int) * 10775627315315190737079 ≤ (646164594050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9154371293164192916483 rfl
  have hInt4 : (646164594050000000000 : Int) * 1099511627776 < ((65932633323 : Int)+1) * 10775627315315190737079 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1621256022150997820595 rfl
  have hBridge5 : (rdn q11EdgeS001G033082P00AtanRatio) = N3.frac (65932633323) 1099511627776 := root129_rdn_cert (65932633323 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G033082P00AtanDown = N3.frac (65932633323) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (65932633323 : Int) * 1099511627776 = (65932633323 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G033082P00AtanRatio) = q11EdgeS001G033082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G033082P00AtanUp_exact : rup q11EdgeS001G033082P00AtanRatio = q11EdgeS001G033082P00AtanUp := by
  have hBridge1 : q11EdgeS001G033082P00AtanRatio = N3.frac (646164594050000000000) (10775627315315190737079) := rfl
  have hInt2 : 0 < (10775627315315190737079 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((65932633324 : Int)-1) * 10775627315315190737079 < (646164594050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9154371293164192916482 rfl
  have hInt4 : (646164594050000000000 : Int) * 1099511627776 ≤ (65932633324 : Int) * 10775627315315190737079 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1621256022150997820596 rfl
  have hBridge5 : (rup q11EdgeS001G033082P00AtanRatio) = N3.frac (65932633324) 1099511627776 := root129_rup_cert (65932633324 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G033082P00AtanUp = N3.frac (16483158331) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (65932633324 : Int) * 274877906944 = (16483158331 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G033082P00AtanRatio) = q11EdgeS001G033082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G033082P00AtanH0 : Rat := ((992977144268568884547233709525682231089595417727525597370920034498665397789099464684456320390371848436348097374580218944917 : Rat) / (385 * 2 ^ 400))
def q11EdgeS001G033082P00AtanH1 : Rat := ((820585315568219835419902318959229142572229522112707857146793541592595625161269815383278061918201801 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS001G033082P00AtanH2 : Rat := ((135698766261137532364559112292038173016573652387026305760087127027408549157 : Rat) / (385 * 2 ^ 240))
def q11EdgeS001G033082P00AtanH3 : Rat := ((16031687972334560295103788037349365441209664317911 : Rat) / (77 * 2 ^ 160))
def q11EdgeS001G033082P00AtanH4 : Rat := ((13259060006528774391566975 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G033082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G033082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G033082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G033082P00AtanP1 : Rat := ((4347112136905170022329 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G033082P00AtanP2 : Rat := ((18897383930828233675238906538811082358584241 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G033082P00AtanP3 : Rat := ((82149047041460144575702411381515041898442229353081131410797517289 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G033082P00AtanP4 : Rat := ((357111119429125144390175073695400684644331808928736738642333675789741891300181893546081 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G033082P00AtanP5 : Rat := ((1552402081494141586988877774706560804145168708469056346612458480673720170437882842898961125761883639760442649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G033082P00AtanP6 : Rat := ((6748465929820031732471288489424974301727171472864159380429248574801608615639525642151011430206045257919259563538947928806253909521 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G033082P00AtanH6_exact : hsum (-q11EdgeS001G033082P00AtanDown ^ 2) 6 0 = q11EdgeS001G033082P00AtanH6 := by
  have hBridge1 : q11EdgeS001G033082P00AtanDown = N3.frac (65932633323) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (65932633323 : Int) * (65932633323 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4347112136905170022329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G033082P00AtanDown * q11EdgeS001G033082P00AtanDown) = N3.frac (4347112136905170022329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P00AtanDown ^ 2) = (q11EdgeS001G033082P00AtanDown * q11EdgeS001G033082P00AtanDown) := pow_two q11EdgeS001G033082P00AtanDown
  have hBridge8 : (q11EdgeS001G033082P00AtanDown ^ 2) = N3.frac (4347112136905170022329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G033082P00AtanDown ^ 2)) = N3.frac (-4347112136905170022329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4347112136905170022329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G033082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G033082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G033082P00AtanH5_exact : hsum (-q11EdgeS001G033082P00AtanDown ^ 2) 5 1 = q11EdgeS001G033082P00AtanH5 := by
  have hBridge1 : q11EdgeS001G033082P00AtanDown = N3.frac (65932633323) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (65932633323 : Int) * (65932633323 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4347112136905170022329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G033082P00AtanDown * q11EdgeS001G033082P00AtanDown) = N3.frac (4347112136905170022329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P00AtanDown ^ 2) = (q11EdgeS001G033082P00AtanDown * q11EdgeS001G033082P00AtanDown) := pow_two q11EdgeS001G033082P00AtanDown
  have hBridge8 : (q11EdgeS001G033082P00AtanDown ^ 2) = N3.frac (4347112136905170022329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G033082P00AtanDown ^ 2)) = N3.frac (-4347112136905170022329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4347112136905170022329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G033082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G033082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4347112136905170022329 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G033082P00AtanDown ^ 2)) * q11EdgeS001G033082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G033082P00AtanDown ^ 2)) * q11EdgeS001G033082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G033082P00AtanDown ^ 2)) * q11EdgeS001G033082P00AtanH6)) = q11EdgeS001G033082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G033082P00AtanDown ^ 2) 5 0 q11EdgeS001G033082P00AtanH6 q11EdgeS001G033082P00AtanH5 q11EdgeS001G033082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_70b1f149b7f9215e : q11EdgeS001G033082P00AtanH4 = N3.frac (13259060006528774391566975) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G033082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082P00AtanH4_exact : hsum (-q11EdgeS001G033082P00AtanDown ^ 2) 4 2 = q11EdgeS001G033082P00AtanH4 := by
  have hBridge1 : q11EdgeS001G033082P00AtanDown = N3.frac (65932633323) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (65932633323 : Int) * (65932633323 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4347112136905170022329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G033082P00AtanDown * q11EdgeS001G033082P00AtanDown) = N3.frac (4347112136905170022329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P00AtanDown ^ 2) = (q11EdgeS001G033082P00AtanDown * q11EdgeS001G033082P00AtanDown) := pow_two q11EdgeS001G033082P00AtanDown
  have hBridge8 : (q11EdgeS001G033082P00AtanDown ^ 2) = N3.frac (4347112136905170022329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G033082P00AtanDown ^ 2)) = N3.frac (-4347112136905170022329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4347112136905170022329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G033082P00AtanH4 = N3.frac (13259060006528774391566975) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_70b1f149b7f9215e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G033082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4347112136905170022329 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-4347112136905170022329 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G033082P00AtanDown ^ 2)) * q11EdgeS001G033082P00AtanH5) = N3.frac (-4347112136905170022329) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-4347112136905170022329 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13259060006528774391566975 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G033082P00AtanDown ^ 2)) * q11EdgeS001G033082P00AtanH5)) = N3.frac (13259060006528774391566975) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13259060006528774391566975 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13259060006528774391566975 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G033082P00AtanDown ^ 2)) * q11EdgeS001G033082P00AtanH5)) = q11EdgeS001G033082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G033082P00AtanDown ^ 2) 4 1 q11EdgeS001G033082P00AtanH5 q11EdgeS001G033082P00AtanH4 q11EdgeS001G033082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_6c6ce786364b5db1 : q11EdgeS001G033082P00AtanH3 = N3.frac (16031687972334560295103788037349365441209664317911) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G033082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082P00AtanH3_exact : hsum (-q11EdgeS001G033082P00AtanDown ^ 2) 3 3 = q11EdgeS001G033082P00AtanH3 := by
  have hBridge1 : q11EdgeS001G033082P00AtanDown = N3.frac (65932633323) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (65932633323 : Int) * (65932633323 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4347112136905170022329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G033082P00AtanDown * q11EdgeS001G033082P00AtanDown) = N3.frac (4347112136905170022329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P00AtanDown ^ 2) = (q11EdgeS001G033082P00AtanDown * q11EdgeS001G033082P00AtanDown) := pow_two q11EdgeS001G033082P00AtanDown
  have hBridge8 : (q11EdgeS001G033082P00AtanDown ^ 2) = N3.frac (4347112136905170022329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G033082P00AtanDown ^ 2)) = N3.frac (-4347112136905170022329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4347112136905170022329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G033082P00AtanH3 = N3.frac (16031687972334560295103788037349365441209664317911) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6c6ce786364b5db1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G033082P00AtanH4 = N3.frac (13259060006528774391566975) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_70b1f149b7f9215e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4347112136905170022329 : Int) * (13259060006528774391566975 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-6404291186481686448106446075678253572227664975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G033082P00AtanDown ^ 2)) * q11EdgeS001G033082P00AtanH4) = N3.frac (-6404291186481686448106446075678253572227664975) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-6404291186481686448106446075678253572227664975 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16031687972334560295103788037349365441209664317911 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G033082P00AtanDown ^ 2)) * q11EdgeS001G033082P00AtanH4)) = N3.frac (16031687972334560295103788037349365441209664317911) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16031687972334560295103788037349365441209664317911 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16031687972334560295103788037349365441209664317911 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G033082P00AtanDown ^ 2)) * q11EdgeS001G033082P00AtanH4)) = q11EdgeS001G033082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G033082P00AtanDown ^ 2) 3 2 q11EdgeS001G033082P00AtanH4 q11EdgeS001G033082P00AtanH3 q11EdgeS001G033082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_5084cc8a3ed5494c : q11EdgeS001G033082P00AtanH2 = N3.frac (135698766261137532364559112292038173016573652387026305760087127027408549157) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G033082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082P00AtanH2_exact : hsum (-q11EdgeS001G033082P00AtanDown ^ 2) 2 4 = q11EdgeS001G033082P00AtanH2 := by
  have hBridge1 : q11EdgeS001G033082P00AtanDown = N3.frac (65932633323) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (65932633323 : Int) * (65932633323 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4347112136905170022329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G033082P00AtanDown * q11EdgeS001G033082P00AtanDown) = N3.frac (4347112136905170022329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P00AtanDown ^ 2) = (q11EdgeS001G033082P00AtanDown * q11EdgeS001G033082P00AtanDown) := pow_two q11EdgeS001G033082P00AtanDown
  have hBridge8 : (q11EdgeS001G033082P00AtanDown ^ 2) = N3.frac (4347112136905170022329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G033082P00AtanDown ^ 2)) = N3.frac (-4347112136905170022329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4347112136905170022329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G033082P00AtanH2 = N3.frac (135698766261137532364559112292038173016573652387026305760087127027408549157) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5084cc8a3ed5494c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G033082P00AtanH3 = N3.frac (16031687972334560295103788037349365441209664317911) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6c6ce786364b5db1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-4347112136905170022329 : Int) * (16031687972334560295103788037349365441209664317911 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-69691545359612202670959053033310540428521534479270803055310094424634719 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G033082P00AtanDown ^ 2)) * q11EdgeS001G033082P00AtanH3) = N3.frac (-69691545359612202670959053033310540428521534479270803055310094424634719) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-69691545359612202670959053033310540428521534479270803055310094424634719 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135698766261137532364559112292038173016573652387026305760087127027408549157 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G033082P00AtanDown ^ 2)) * q11EdgeS001G033082P00AtanH3)) = N3.frac (135698766261137532364559112292038173016573652387026305760087127027408549157) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135698766261137532364559112292038173016573652387026305760087127027408549157 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135698766261137532364559112292038173016573652387026305760087127027408549157 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G033082P00AtanDown ^ 2)) * q11EdgeS001G033082P00AtanH3)) = q11EdgeS001G033082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G033082P00AtanDown ^ 2) 2 3 q11EdgeS001G033082P00AtanH3 q11EdgeS001G033082P00AtanH2 q11EdgeS001G033082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_0cc77b2b6e027298 : q11EdgeS001G033082P00AtanH1 = N3.frac (820585315568219835419902318959229142572229522112707857146793541592595625161269815383278061918201801) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G033082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082P00AtanH1_exact : hsum (-q11EdgeS001G033082P00AtanDown ^ 2) 1 5 = q11EdgeS001G033082P00AtanH1 := by
  have hBridge1 : q11EdgeS001G033082P00AtanDown = N3.frac (65932633323) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (65932633323 : Int) * (65932633323 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4347112136905170022329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G033082P00AtanDown * q11EdgeS001G033082P00AtanDown) = N3.frac (4347112136905170022329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P00AtanDown ^ 2) = (q11EdgeS001G033082P00AtanDown * q11EdgeS001G033082P00AtanDown) := pow_two q11EdgeS001G033082P00AtanDown
  have hBridge8 : (q11EdgeS001G033082P00AtanDown ^ 2) = N3.frac (4347112136905170022329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G033082P00AtanDown ^ 2)) = N3.frac (-4347112136905170022329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4347112136905170022329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G033082P00AtanH1 = N3.frac (820585315568219835419902318959229142572229522112707857146793541592595625161269815383278061918201801) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0cc77b2b6e027298
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G033082P00AtanH2 = N3.frac (135698766261137532364559112292038173016573652387026305760087127027408549157) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5084cc8a3ed5494c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-4347112136905170022329 : Int) * (135698766261137532364559112292038173016573652387026305760087127027408549157 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-589897753776848767393679305349473849937239664867819760939159139652989754758932125187447184126653 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G033082P00AtanDown ^ 2)) * q11EdgeS001G033082P00AtanH2) = N3.frac (-589897753776848767393679305349473849937239664867819760939159139652989754758932125187447184126653) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-589897753776848767393679305349473849937239664867819760939159139652989754758932125187447184126653 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (820585315568219835419902318959229142572229522112707857146793541592595625161269815383278061918201801 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G033082P00AtanDown ^ 2)) * q11EdgeS001G033082P00AtanH2)) = N3.frac (820585315568219835419902318959229142572229522112707857146793541592595625161269815383278061918201801) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (820585315568219835419902318959229142572229522112707857146793541592595625161269815383278061918201801 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (820585315568219835419902318959229142572229522112707857146793541592595625161269815383278061918201801 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G033082P00AtanDown ^ 2)) * q11EdgeS001G033082P00AtanH2)) = q11EdgeS001G033082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G033082P00AtanDown ^ 2) 1 4 q11EdgeS001G033082P00AtanH2 q11EdgeS001G033082P00AtanH1 q11EdgeS001G033082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_1b1443644aa52051 : q11EdgeS001G033082P00AtanH0 = N3.frac (992977144268568884547233709525682231089595417727525597370920034498665397789099464684456320390371848436348097374580218944917) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G033082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082P00AtanH0_exact : hsum (-q11EdgeS001G033082P00AtanDown ^ 2) 0 6 = q11EdgeS001G033082P00AtanH0 := by
  have hBridge1 : q11EdgeS001G033082P00AtanDown = N3.frac (65932633323) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (65932633323 : Int) * (65932633323 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4347112136905170022329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G033082P00AtanDown * q11EdgeS001G033082P00AtanDown) = N3.frac (4347112136905170022329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P00AtanDown ^ 2) = (q11EdgeS001G033082P00AtanDown * q11EdgeS001G033082P00AtanDown) := pow_two q11EdgeS001G033082P00AtanDown
  have hBridge8 : (q11EdgeS001G033082P00AtanDown ^ 2) = N3.frac (4347112136905170022329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G033082P00AtanDown ^ 2)) = N3.frac (-4347112136905170022329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4347112136905170022329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G033082P00AtanH0 = N3.frac (992977144268568884547233709525682231089595417727525597370920034498665397789099464684456320390371848436348097374580218944917) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1b1443644aa52051
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G033082P00AtanH1 = N3.frac (820585315568219835419902318959229142572229522112707857146793541592595625161269815383278061918201801) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0cc77b2b6e027298
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-4347112136905170022329 : Int) * (820585315568219835419902318959229142572229522112707857146793541592595625161269815383278061918201801 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-1189058794890922470295171695477340527341312511725455068883817769483936687384395247957140622481216666474623834927566004843 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G033082P00AtanDown ^ 2)) * q11EdgeS001G033082P00AtanH1) = N3.frac (-1189058794890922470295171695477340527341312511725455068883817769483936687384395247957140622481216666474623834927566004843) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-1189058794890922470295171695477340527341312511725455068883817769483936687384395247957140622481216666474623834927566004843 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (992977144268568884547233709525682231089595417727525597370920034498665397789099464684456320390371848436348097374580218944917 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G033082P00AtanDown ^ 2)) * q11EdgeS001G033082P00AtanH1)) = N3.frac (992977144268568884547233709525682231089595417727525597370920034498665397789099464684456320390371848436348097374580218944917) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (992977144268568884547233709525682231089595417727525597370920034498665397789099464684456320390371848436348097374580218944917 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (992977144268568884547233709525682231089595417727525597370920034498665397789099464684456320390371848436348097374580218944917 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G033082P00AtanDown ^ 2)) * q11EdgeS001G033082P00AtanH1)) = q11EdgeS001G033082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G033082P00AtanDown ^ 2) 0 5 q11EdgeS001G033082P00AtanH1 q11EdgeS001G033082P00AtanH0 q11EdgeS001G033082P00AtanH1_exact hBridge33
theorem q11EdgeS001G033082P00AtanP0_exact : (q11EdgeS001G033082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G033082P00AtanP0 := by
  have hBridge1 : q11EdgeS001G033082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G033082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_9862174eeb9b42c0 : q11EdgeS001G033082P00AtanP1 = N3.frac (4347112136905170022329) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G033082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082P00AtanP1_exact : (q11EdgeS001G033082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G033082P00AtanP1 := by
  have hBridge1 : q11EdgeS001G033082P00AtanP1 = N3.frac (4347112136905170022329) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9862174eeb9b42c0
  have hBridge2 : q11EdgeS001G033082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G033082P00AtanDown = N3.frac (65932633323) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (65932633323 : Int) * (65932633323 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4347112136905170022329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G033082P00AtanDown * q11EdgeS001G033082P00AtanDown) = N3.frac (4347112136905170022329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082P00AtanDown ^ 2) = (q11EdgeS001G033082P00AtanDown * q11EdgeS001G033082P00AtanDown) := pow_two q11EdgeS001G033082P00AtanDown
  have hBridge10 : (q11EdgeS001G033082P00AtanDown ^ 2) = N3.frac (4347112136905170022329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4347112136905170022329 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4347112136905170022329 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G033082P00AtanP0 * (q11EdgeS001G033082P00AtanDown ^ 2)) = N3.frac (4347112136905170022329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4347112136905170022329 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (4347112136905170022329 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G033082P00AtanP0 * (q11EdgeS001G033082P00AtanDown ^ 2)) = q11EdgeS001G033082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082P00AtanDown ^ 2) 0 q11EdgeS001G033082P00AtanP0 q11EdgeS001G033082P00AtanP1 q11EdgeS001G033082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_29b4bc4105c435b6 : q11EdgeS001G033082P00AtanP2 = N3.frac (18897383930828233675238906538811082358584241) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G033082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082P00AtanP2_exact : (q11EdgeS001G033082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G033082P00AtanP2 := by
  have hBridge1 : q11EdgeS001G033082P00AtanP2 = N3.frac (18897383930828233675238906538811082358584241) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_29b4bc4105c435b6
  have hBridge2 : q11EdgeS001G033082P00AtanP1 = N3.frac (4347112136905170022329) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9862174eeb9b42c0
  have hBridge3 : q11EdgeS001G033082P00AtanDown = N3.frac (65932633323) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (65932633323 : Int) * (65932633323 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4347112136905170022329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G033082P00AtanDown * q11EdgeS001G033082P00AtanDown) = N3.frac (4347112136905170022329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082P00AtanDown ^ 2) = (q11EdgeS001G033082P00AtanDown * q11EdgeS001G033082P00AtanDown) := pow_two q11EdgeS001G033082P00AtanDown
  have hBridge10 : (q11EdgeS001G033082P00AtanDown ^ 2) = N3.frac (4347112136905170022329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4347112136905170022329 : Int) * (4347112136905170022329 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (18897383930828233675238906538811082358584241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G033082P00AtanP1 * (q11EdgeS001G033082P00AtanDown ^ 2)) = N3.frac (18897383930828233675238906538811082358584241) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18897383930828233675238906538811082358584241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (18897383930828233675238906538811082358584241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G033082P00AtanP1 * (q11EdgeS001G033082P00AtanDown ^ 2)) = q11EdgeS001G033082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082P00AtanDown ^ 2) 1 q11EdgeS001G033082P00AtanP1 q11EdgeS001G033082P00AtanP2 q11EdgeS001G033082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_7c1ac16e880c33f9 : q11EdgeS001G033082P00AtanP3 = N3.frac (82149047041460144575702411381515041898442229353081131410797517289) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G033082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082P00AtanP3_exact : (q11EdgeS001G033082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G033082P00AtanP3 := by
  have hBridge1 : q11EdgeS001G033082P00AtanP3 = N3.frac (82149047041460144575702411381515041898442229353081131410797517289) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7c1ac16e880c33f9
  have hBridge2 : q11EdgeS001G033082P00AtanP2 = N3.frac (18897383930828233675238906538811082358584241) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_29b4bc4105c435b6
  have hBridge3 : q11EdgeS001G033082P00AtanDown = N3.frac (65932633323) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (65932633323 : Int) * (65932633323 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4347112136905170022329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G033082P00AtanDown * q11EdgeS001G033082P00AtanDown) = N3.frac (4347112136905170022329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082P00AtanDown ^ 2) = (q11EdgeS001G033082P00AtanDown * q11EdgeS001G033082P00AtanDown) := pow_two q11EdgeS001G033082P00AtanDown
  have hBridge10 : (q11EdgeS001G033082P00AtanDown ^ 2) = N3.frac (4347112136905170022329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18897383930828233675238906538811082358584241 : Int) * (4347112136905170022329 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (82149047041460144575702411381515041898442229353081131410797517289 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G033082P00AtanP2 * (q11EdgeS001G033082P00AtanDown ^ 2)) = N3.frac (82149047041460144575702411381515041898442229353081131410797517289) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (82149047041460144575702411381515041898442229353081131410797517289 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (82149047041460144575702411381515041898442229353081131410797517289 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G033082P00AtanP2 * (q11EdgeS001G033082P00AtanDown ^ 2)) = q11EdgeS001G033082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082P00AtanDown ^ 2) 2 q11EdgeS001G033082P00AtanP2 q11EdgeS001G033082P00AtanP3 q11EdgeS001G033082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_68d9984ee4a0022d : q11EdgeS001G033082P00AtanP4 = N3.frac (357111119429125144390175073695400684644331808928736738642333675789741891300181893546081) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G033082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082P00AtanP4_exact : (q11EdgeS001G033082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G033082P00AtanP4 := by
  have hBridge1 : q11EdgeS001G033082P00AtanP4 = N3.frac (357111119429125144390175073695400684644331808928736738642333675789741891300181893546081) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_68d9984ee4a0022d
  have hBridge2 : q11EdgeS001G033082P00AtanP3 = N3.frac (82149047041460144575702411381515041898442229353081131410797517289) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7c1ac16e880c33f9
  have hBridge3 : q11EdgeS001G033082P00AtanDown = N3.frac (65932633323) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (65932633323 : Int) * (65932633323 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4347112136905170022329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G033082P00AtanDown * q11EdgeS001G033082P00AtanDown) = N3.frac (4347112136905170022329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082P00AtanDown ^ 2) = (q11EdgeS001G033082P00AtanDown * q11EdgeS001G033082P00AtanDown) := pow_two q11EdgeS001G033082P00AtanDown
  have hBridge10 : (q11EdgeS001G033082P00AtanDown ^ 2) = N3.frac (4347112136905170022329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (82149047041460144575702411381515041898442229353081131410797517289 : Int) * (4347112136905170022329 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (357111119429125144390175073695400684644331808928736738642333675789741891300181893546081 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G033082P00AtanP3 * (q11EdgeS001G033082P00AtanDown ^ 2)) = N3.frac (357111119429125144390175073695400684644331808928736738642333675789741891300181893546081) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (357111119429125144390175073695400684644331808928736738642333675789741891300181893546081 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (357111119429125144390175073695400684644331808928736738642333675789741891300181893546081 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G033082P00AtanP3 * (q11EdgeS001G033082P00AtanDown ^ 2)) = q11EdgeS001G033082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082P00AtanDown ^ 2) 3 q11EdgeS001G033082P00AtanP3 q11EdgeS001G033082P00AtanP4 q11EdgeS001G033082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ff64c7826d063d3f : q11EdgeS001G033082P00AtanP5 = N3.frac (1552402081494141586988877774706560804145168708469056346612458480673720170437882842898961125761883639760442649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G033082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082P00AtanP5_exact : (q11EdgeS001G033082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G033082P00AtanP5 := by
  have hBridge1 : q11EdgeS001G033082P00AtanP5 = N3.frac (1552402081494141586988877774706560804145168708469056346612458480673720170437882842898961125761883639760442649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ff64c7826d063d3f
  have hBridge2 : q11EdgeS001G033082P00AtanP4 = N3.frac (357111119429125144390175073695400684644331808928736738642333675789741891300181893546081) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_68d9984ee4a0022d
  have hBridge3 : q11EdgeS001G033082P00AtanDown = N3.frac (65932633323) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (65932633323 : Int) * (65932633323 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4347112136905170022329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G033082P00AtanDown * q11EdgeS001G033082P00AtanDown) = N3.frac (4347112136905170022329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082P00AtanDown ^ 2) = (q11EdgeS001G033082P00AtanDown * q11EdgeS001G033082P00AtanDown) := pow_two q11EdgeS001G033082P00AtanDown
  have hBridge10 : (q11EdgeS001G033082P00AtanDown ^ 2) = N3.frac (4347112136905170022329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (357111119429125144390175073695400684644331808928736738642333675789741891300181893546081 : Int) * (4347112136905170022329 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1552402081494141586988877774706560804145168708469056346612458480673720170437882842898961125761883639760442649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G033082P00AtanP4 * (q11EdgeS001G033082P00AtanDown ^ 2)) = N3.frac (1552402081494141586988877774706560804145168708469056346612458480673720170437882842898961125761883639760442649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1552402081494141586988877774706560804145168708469056346612458480673720170437882842898961125761883639760442649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1552402081494141586988877774706560804145168708469056346612458480673720170437882842898961125761883639760442649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G033082P00AtanP4 * (q11EdgeS001G033082P00AtanDown ^ 2)) = q11EdgeS001G033082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082P00AtanDown ^ 2) 4 q11EdgeS001G033082P00AtanP4 q11EdgeS001G033082P00AtanP5 q11EdgeS001G033082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f9f0d27f7d7909b7 : q11EdgeS001G033082P00AtanP6 = N3.frac (6748465929820031732471288489424974301727171472864159380429248574801608615639525642151011430206045257919259563538947928806253909521) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G033082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082P00AtanP6_exact : (q11EdgeS001G033082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G033082P00AtanP6 := by
  have hBridge1 : q11EdgeS001G033082P00AtanP6 = N3.frac (6748465929820031732471288489424974301727171472864159380429248574801608615639525642151011430206045257919259563538947928806253909521) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f9f0d27f7d7909b7
  have hBridge2 : q11EdgeS001G033082P00AtanP5 = N3.frac (1552402081494141586988877774706560804145168708469056346612458480673720170437882842898961125761883639760442649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ff64c7826d063d3f
  have hBridge3 : q11EdgeS001G033082P00AtanDown = N3.frac (65932633323) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (65932633323 : Int) * (65932633323 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4347112136905170022329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G033082P00AtanDown * q11EdgeS001G033082P00AtanDown) = N3.frac (4347112136905170022329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082P00AtanDown ^ 2) = (q11EdgeS001G033082P00AtanDown * q11EdgeS001G033082P00AtanDown) := pow_two q11EdgeS001G033082P00AtanDown
  have hBridge10 : (q11EdgeS001G033082P00AtanDown ^ 2) = N3.frac (4347112136905170022329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1552402081494141586988877774706560804145168708469056346612458480673720170437882842898961125761883639760442649 : Int) * (4347112136905170022329 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (6748465929820031732471288489424974301727171472864159380429248574801608615639525642151011430206045257919259563538947928806253909521 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G033082P00AtanP5 * (q11EdgeS001G033082P00AtanDown ^ 2)) = N3.frac (6748465929820031732471288489424974301727171472864159380429248574801608615639525642151011430206045257919259563538947928806253909521) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6748465929820031732471288489424974301727171472864159380429248574801608615639525642151011430206045257919259563538947928806253909521 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (6748465929820031732471288489424974301727171472864159380429248574801608615639525642151011430206045257919259563538947928806253909521 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G033082P00AtanP5 * (q11EdgeS001G033082P00AtanDown ^ 2)) = q11EdgeS001G033082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082P00AtanDown ^ 2) 5 q11EdgeS001G033082P00AtanP5 q11EdgeS001G033082P00AtanP6 q11EdgeS001G033082P00AtanP5_exact hBridge19
def q11EdgeS001G033082P00AtanSeries : QI := ⟨((1028922535718604492188555953626341329119299211128477492492757756544264716531458928945110067551193892111838000860888286588892040144046557662963224852588014318053 : Rat) / (5005 * 2 ^ 520)), ((1028922535734229186289867320302856993139914389416442417142978913004132861338215557145297705129131252548707986621424233195951791996983269544485119496695904226843 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS001G033082P00AtanShifted : QI := ⟨((1028922535718604492188555953626341329119299211128477492492757756544264716531458928945110067551193892111838000860888286588892040144046557662963224852588014318053 : Rat) / (5005 * 2 ^ 520)), ((1028922535734229186289867320302856993139914389416442417142978913004132861338215557145297705129131252548707986621424233195951791996983269544485119496695904226843 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS001G033082P00AtanPositive : QI := ⟨((495072037381095626856114174814436525949845080732275340757053337505538657079526768126062894515972962955446380012051116020370989842576325715034540754089818103918290523805718673 : Rat) / (95462799072265625 * 2 ^ 520)), ((495072037381393644247075004499626725192996291746764912467283305875078132591875035723895512211975933303595746643831976858807367786554113040277754093303272243904230170125920111 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS001G033082P00AtanValue : QI := ⟨((103828440667 : Rat) / 68719476736), ((830627525337 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_a94fbaee2a898467 : q11EdgeS001G033082P00AtanSeries.lo = N3.frac (1028922535718604492188555953626341329119299211128477492492757756544264716531458928945110067551193892111838000860888286588892040144046557662963224852588014318053) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G033082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ba1d70f2b8a716b6 : q11EdgeS001G033082P00AtanSeries.hi = N3.frac (1028922535734229186289867320302856993139914389416442417142978913004132861338215557145297705129131252548707986621424233195951791996983269544485119496695904226843) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G033082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082P00AtanSeries_exact : atser q11EdgeS001G033082P00AtanRatio = q11EdgeS001G033082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G033082P00AtanRatio q11EdgeS001G033082P00AtanDown q11EdgeS001G033082P00AtanUp q11EdgeS001G033082P00AtanH0 q11EdgeS001G033082P00AtanP6 q11EdgeS001G033082P00AtanSeries
    q11EdgeS001G033082P00AtanDown_exact q11EdgeS001G033082P00AtanUp_exact q11EdgeS001G033082P00AtanH0_exact q11EdgeS001G033082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G033082P00AtanDown = N3.frac (65932633323) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G033082P00AtanUp = N3.frac (16483158331) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G033082P00AtanH0 = N3.frac (992977144268568884547233709525682231089595417727525597370920034498665397789099464684456320390371848436348097374580218944917) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1b1443644aa52051
  have hBridge7 : q11EdgeS001G033082P00AtanP6 = N3.frac (6748465929820031732471288489424974301727171472864159380429248574801608615639525642151011430206045257919259563538947928806253909521) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f9f0d27f7d7909b7
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (65932633323 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 65932633323 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G033082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (65932633323 : Int) * (992977144268568884547233709525682231089595417727525597370920034498665397789099464684456320390371848436348097374580218944917 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (65469597951179223298819881044141898793846845437449959135553403457755015805296629891415846469908195302575470009386896556744270495669191 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G033082P00AtanDown * q11EdgeS001G033082P00AtanH0) = N3.frac (65469597951179223298819881044141898793846845437449959135553403457755015805296629891415846469908195302575470009386896556744270495669191) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (65932633323 : Int) * (6748465929820031732471288489424974301727171472864159380429248574801608615639525642151011430206045257919259563538947928806253909521 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (444944129643582403597253896598607393754475562306298465018472508626814798325518487309598749621356988328333502742474474019173048125683311568283 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G033082P00AtanDown * q11EdgeS001G033082P00AtanP6) = N3.frac (444944129643582403597253896598607393754475562306298465018472508626814798325518487309598749621356988328333502742474474019173048125683311568283) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (444944129643582403597253896598607393754475562306298465018472508626814798325518487309598749621356988328333502742474474019173048125683311568283 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (444944129643582403597253896598607393754475562306298465018472508626814798325518487309598749621356988328333502742474474019173048125683311568283 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G033082P00AtanDown * q11EdgeS001G033082P00AtanP6) / (13 : Rat)) = N3.frac (444944129643582403597253896598607393754475562306298465018472508626814798325518487309598749621356988328333502742474474019173048125683311568283) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((65469597951179223298819881044141898793846845437449959135553403457755015805296629891415846469908195302575470009386896556744270495669191 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (444944129643582403597253896598607393754475562306298465018472508626814798325518487309598749621356988328333502742474474019173048125683311568283 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1028922535718604492188555953626341329119299211128477492492757756544264716531458928945110067551193892111838000860888286588892040144046557662963224852588014318053 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G033082P00AtanDown * q11EdgeS001G033082P00AtanH0) - ((q11EdgeS001G033082P00AtanDown * q11EdgeS001G033082P00AtanP6) / (13 : Rat))) = N3.frac (1028922535718604492188555953626341329119299211128477492492757756544264716531458928945110067551193892111838000860888286588892040144046557662963224852588014318053) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((65469597951179223298819881044141898793846845437449959135553403457755015805296629891415846469908195302575470009386896556744270495669191 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (444944129643582403597253896598607393754475562306298465018472508626814798325518487309598749621356988328333502742474474019173048125683311568283 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1028922535718604834795535779184792099004799592056170683438940732394082780755290571592504778200429120502875209305769299405689151849391552426210281628737921895963 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G033082P00AtanDown * q11EdgeS001G033082P00AtanH0) + ((q11EdgeS001G033082P00AtanDown * q11EdgeS001G033082P00AtanP6) / (13 : Rat))) = N3.frac (1028922535718604834795535779184792099004799592056170683438940732394082780755290571592504778200429120502875209305769299405689151849391552426210281628737921895963) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((16483158331 : Int) * 1099511627776 - (65932633323 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G033082P00AtanUp - q11EdgeS001G033082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((1028922535718604834795535779184792099004799592056170683438940732394082780755290571592504778200429120502875209305769299405689151849391552426210281628737921895963 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1028922535734229186289867320302856993139914389416442417142978913004132861338215557145297705129131252548707986621424233195951791996983269544485119496695904226843 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G033082P00AtanDown * q11EdgeS001G033082P00AtanH0) + ((q11EdgeS001G033082P00AtanDown * q11EdgeS001G033082P00AtanP6) / (13 : Rat))) + (q11EdgeS001G033082P00AtanUp - q11EdgeS001G033082P00AtanDown)) = N3.frac (1028922535734229186289867320302856993139914389416442417142978913004132861338215557145297705129131252548707986621424233195951791996983269544485119496695904226843) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G033082P00AtanSeries.lo = N3.frac (1028922535718604492188555953626341329119299211128477492492757756544264716531458928945110067551193892111838000860888286588892040144046557662963224852588014318053) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a94fbaee2a898467
  have hBridge52 : q11EdgeS001G033082P00AtanSeries.hi = N3.frac (1028922535734229186289867320302856993139914389416442417142978913004132861338215557145297705129131252548707986621424233195951791996983269544485119496695904226843) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ba1d70f2b8a716b6
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (1028922535718604492188555953626341329119299211128477492492757756544264716531458928945110067551193892111838000860888286588892040144046557662963224852588014318053 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1028922535718604492188555953626341329119299211128477492492757756544264716531458928945110067551193892111838000860888286588892040144046557662963224852588014318053 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G033082P00AtanDown * q11EdgeS001G033082P00AtanH0) - ((q11EdgeS001G033082P00AtanDown * q11EdgeS001G033082P00AtanP6) / (13 : Rat))) = q11EdgeS001G033082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (1028922535734229186289867320302856993139914389416442417142978913004132861338215557145297705129131252548707986621424233195951791996983269544485119496695904226843 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1028922535734229186289867320302856993139914389416442417142978913004132861338215557145297705129131252548707986621424233195951791996983269544485119496695904226843 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G033082P00AtanDown * q11EdgeS001G033082P00AtanH0) + ((q11EdgeS001G033082P00AtanDown * q11EdgeS001G033082P00AtanP6) / (13 : Rat))) + (q11EdgeS001G033082P00AtanUp - q11EdgeS001G033082P00AtanDown)) = q11EdgeS001G033082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_ea9d20521634b461 : q11EdgeS001G033082P00AtanShifted.lo = N3.frac (1028922535718604492188555953626341329119299211128477492492757756544264716531458928945110067551193892111838000860888286588892040144046557662963224852588014318053) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G033082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d3eb1198ff1a3f8c : q11EdgeS001G033082P00AtanShifted.hi = N3.frac (1028922535734229186289867320302856993139914389416442417142978913004132861338215557145297705129131252548707986621424233195951791996983269544485119496695904226843) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G033082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082P00AtanShifted_exact : atanS q11EdgeS001G033082P00AtanReduced = q11EdgeS001G033082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G033082P00AtanReduced q11EdgeS001G033082P00AtanRatio q11EdgeS001G033082P00AtanIndex q11EdgeS001G033082P00AtanSeries q11EdgeS001G033082P00AtanShifted
    q11EdgeS001G033082P00AtanIndex_exact q11EdgeS001G033082P00AtanRatio_exact q11EdgeS001G033082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G033082P00AtanSeries.lo = N3.frac (1028922535718604492188555953626341329119299211128477492492757756544264716531458928945110067551193892111838000860888286588892040144046557662963224852588014318053) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a94fbaee2a898467
  have hBridge5 : q11EdgeS001G033082P00AtanSeries.hi = N3.frac (1028922535734229186289867320302856993139914389416442417142978913004132861338215557145297705129131252548707986621424233195951791996983269544485119496695904226843) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ba1d70f2b8a716b6
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1028922535718604492188555953626341329119299211128477492492757756544264716531458928945110067551193892111838000860888286588892040144046557662963224852588014318053 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1028922535718604492188555953626341329119299211128477492492757756544264716531458928945110067551193892111838000860888286588892040144046557662963224852588014318053 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G033082P00AtanSeries.lo) = N3.frac (1028922535718604492188555953626341329119299211128477492492757756544264716531458928945110067551193892111838000860888286588892040144046557662963224852588014318053) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1028922535734229186289867320302856993139914389416442417142978913004132861338215557145297705129131252548707986621424233195951791996983269544485119496695904226843 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1028922535734229186289867320302856993139914389416442417142978913004132861338215557145297705129131252548707986621424233195951791996983269544485119496695904226843 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G033082P00AtanSeries.hi) = N3.frac (1028922535734229186289867320302856993139914389416442417142978913004132861338215557145297705129131252548707986621424233195951791996983269544485119496695904226843) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G033082P00AtanShifted.lo = N3.frac (1028922535718604492188555953626341329119299211128477492492757756544264716531458928945110067551193892111838000860888286588892040144046557662963224852588014318053) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ea9d20521634b461
  have hBridge17 : q11EdgeS001G033082P00AtanShifted.hi = N3.frac (1028922535734229186289867320302856993139914389416442417142978913004132861338215557145297705129131252548707986621424233195951791996983269544485119496695904226843) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d3eb1198ff1a3f8c
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (1028922535718604492188555953626341329119299211128477492492757756544264716531458928945110067551193892111838000860888286588892040144046557662963224852588014318053 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1028922535718604492188555953626341329119299211128477492492757756544264716531458928945110067551193892111838000860888286588892040144046557662963224852588014318053 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G033082P00AtanSeries.lo) = q11EdgeS001G033082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (1028922535734229186289867320302856993139914389416442417142978913004132861338215557145297705129131252548707986621424233195951791996983269544485119496695904226843 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1028922535734229186289867320302856993139914389416442417142978913004132861338215557145297705129131252548707986621424233195951791996983269544485119496695904226843 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G033082P00AtanSeries.hi) = q11EdgeS001G033082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G033082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_ff4647e8d1137fba : q11EdgeS001G033082P00AtanPositive.lo = N3.frac (495072037381095626856114174814436525949845080732275340757053337505538657079526768126062894515972962955446380012051116020370989842576325715034540754089818103918290523805718673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G033082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_865ec72e586077b4 : q11EdgeS001G033082P00AtanPositive.hi = N3.frac (495072037381393644247075004499626725192996291746764912467283305875078132591875035723895512211975933303595746643831976858807367786554113040277754093303272243904230170125920111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G033082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082P00AtanPositive_exact : atanP q11EdgeS001G033082P00AtanMagnitude = q11EdgeS001G033082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G033082P00AtanMagnitude q11EdgeS001G033082P00AtanReduced q11EdgeS001G033082P00AtanShifted q11EdgeS001G033082P00AtanPositive
    q11EdgeS001G033082P00AtanReduced_exact q11EdgeS001G033082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G033082P00AtanMagnitude = N3.frac (10775627315315190737079) (646164594050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (646164594050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 646164594049999999999 rfl
  have hInt7 : (1 : Int) * 646164594050000000000 < (10775627315315190737079 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10129462721265190737078 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G033082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G033082P00AtanShifted.lo = N3.frac (1028922535718604492188555953626341329119299211128477492492757756544264716531458928945110067551193892111838000860888286588892040144046557662963224852588014318053) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ea9d20521634b461
  have hBridge24 : q11EdgeS001G033082P00AtanShifted.hi = N3.frac (1028922535734229186289867320302856993139914389416442417142978913004132861338215557145297705129131252548707986621424233195951791996983269544485119496695904226843) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d3eb1198ff1a3f8c
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1028922535734229186289867320302856993139914389416442417142978913004132861338215557145297705129131252548707986621424233195951791996983269544485119496695904226843 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (495072037381095626856114174814436525949845080732275340757053337505538657079526768126062894515972962955446380012051116020370989842576325715034540754089818103918290523805718673 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G033082P00AtanShifted.hi) = N3.frac (495072037381095626856114174814436525949845080732275340757053337505538657079526768126062894515972962955446380012051116020370989842576325715034540754089818103918290523805718673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1028922535718604492188555953626341329119299211128477492492757756544264716531458928945110067551193892111838000860888286588892040144046557662963224852588014318053 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (495072037381393644247075004499626725192996291746764912467283305875078132591875035723895512211975933303595746643831976858807367786554113040277754093303272243904230170125920111 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G033082P00AtanShifted.lo) = N3.frac (495072037381393644247075004499626725192996291746764912467283305875078132591875035723895512211975933303595746643831976858807367786554113040277754093303272243904230170125920111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G033082P00AtanPositive.lo = N3.frac (495072037381095626856114174814436525949845080732275340757053337505538657079526768126062894515972962955446380012051116020370989842576325715034540754089818103918290523805718673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ff4647e8d1137fba
  have hBridge46 : q11EdgeS001G033082P00AtanPositive.hi = N3.frac (495072037381393644247075004499626725192996291746764912467283305875078132591875035723895512211975933303595746643831976858807367786554113040277754093303272243904230170125920111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_865ec72e586077b4
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (495072037381095626856114174814436525949845080732275340757053337505538657079526768126062894515972962955446380012051116020370989842576325715034540754089818103918290523805718673 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (495072037381095626856114174814436525949845080732275340757053337505538657079526768126062894515972962955446380012051116020370989842576325715034540754089818103918290523805718673 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G033082P00AtanShifted.hi) = q11EdgeS001G033082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (495072037381393644247075004499626725192996291746764912467283305875078132591875035723895512211975933303595746643831976858807367786554113040277754093303272243904230170125920111 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (495072037381393644247075004499626725192996291746764912467283305875078132591875035723895512211975933303595746643831976858807367786554113040277754093303272243904230170125920111 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G033082P00AtanShifted.lo) = q11EdgeS001G033082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G033082P00AtanValue_exact : atanI q11EdgeS001G033082P00AtanArgument = q11EdgeS001G033082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G033082P00AtanArgument q11EdgeS001G033082P00AtanMagnitude q11EdgeS001G033082P00AtanPositive q11EdgeS001G033082P00AtanValue
    q11EdgeS001G033082P00AtanMagnitude_exact q11EdgeS001G033082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G033082P00AtanArgument = N3.frac (10775627315315190737079) (646164594050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (646164594050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 646164594049999999999 rfl
  have hInt7 : (0 : Int) * 646164594050000000000 ≤ (10775627315315190737079 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10775627315315190737079 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G033082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G033082P00AtanPositive.lo = N3.frac (495072037381095626856114174814436525949845080732275340757053337505538657079526768126062894515972962955446380012051116020370989842576325715034540754089818103918290523805718673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ff4647e8d1137fba
  have hBridge10 : q11EdgeS001G033082P00AtanPositive.hi = N3.frac (495072037381393644247075004499626725192996291746764912467283305875078132591875035723895512211975933303595746643831976858807367786554113040277754093303272243904230170125920111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_865ec72e586077b4
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1661255050672 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (495072037381095626856114174814436525949845080732275340757053337505538657079526768126062894515972962955446380012051116020370989842576325715034540754089818103918290523805718673 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 274792772116762748448804510242060726542362845893645412139636554438253261115308501991220036064834921772000698073810933830072477234611838728833546172000270328901416527748661248 rfl
  have hInt13 : (495072037381095626856114174814436525949845080732275340757053337505538657079526768126062894515972962955446380012051116020370989842576325715034540754089818103918290523805718673 : Int) * 1099511627776 < ((1661255050672 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 52873627733641052739515778410381948594523022915265373287640911508169731904799420952595300176988084358803059007357829277950170145631289115804639439696267271098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS001G033082P00AtanPositive.lo) = N3.frac (1661255050672) 1099511627776 := root129_rdn_cert (1661255050672 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1661255050674 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (495072037381393644247075004499626725192996291746764912467283305875078132591875035723895512211975933303595746643831976858807367786554113040277754093303272243904230170125920111 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 274799958907257383079461831588569293652566289976767340001700504563165562801779391566733356247783450133989655184356230518610908219275344579616773535770403007319828135344603135 rfl
  have hInt17 : (495072037381393644247075004499626725192996291746764912467283305875078132591875035723895512211975933303595746643831976858807367786554113040277754093303272243904230170125920111 : Int) * 1099511627776 ≤ (1661255050674 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 52866440943146418108858457063873381484319578832143445425576961383257430218328531377081979994039555996814101896812532589411739160967783265021412075926134592680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS001G033082P00AtanPositive.hi) = N3.frac (1661255050674) 1099511627776 := root129_rup_cert (1661255050674 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G033082P00AtanValue.lo = N3.frac (103828440667) (68719476736) := rfl
  have hBridge20 : q11EdgeS001G033082P00AtanValue.hi = N3.frac (830627525337) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1661255050672 : Int) * 68719476736 = (103828440667 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G033082P00AtanPositive.lo) = q11EdgeS001G033082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1661255050674 : Int) * 549755813888 = (830627525337 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G033082P00AtanPositive.hi) = q11EdgeS001G033082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G033082P00 : EV := ⟨⟨((-168809782365 : Rat) / 549755813888), ((-337619564727 : Rat) / 1099511627776)⟩, ⟨((842736025985 : Rat) / 1099511627776), ((1685472051971 : Rat) / 2199023255552)⟩, ⟨((103828440667 : Rat) / 68719476736), ((830627525337 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G033082P00AtU_exact : edge q11EdgeS001G033082P00U q11EdgeS001G033082Y = q11EdgeS001G033082P00 := by
  refine q11Edge082_exact q11EdgeS001G033082P00U q11EdgeS001G033082Y q11EdgeS001G033082P00LogArgument q11EdgeS001G033082P00AtanArgument q11EdgeS001G033082P00LogValue q11EdgeS001G033082P00AtanValue q11EdgeS001G033082P00
    q11EdgeS001G033082P00LogArgument_exact q11EdgeS001G033082P00AtanArgument_exact q11EdgeS001G033082P00LogValue_exact q11EdgeS001G033082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G033082P00U = N3.frac (10775627315315190737079) (5015923749837104605000) := rfl
  have hBridge5 : q11EdgeS001G033082Y = N3.frac (129232918810000000) (1003184749967420921) := rfl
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
  have hInt17 : 0 < (5015923749837104605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5015923749837104604999 rfl
  have hInt18 : (0 : Int) * 5015923749837104605000 ≤ (10775627315315190737079 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10775627315315190737079 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G033082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1003184749967420921 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1003184749967420920 rfl
  have hInt22 : (0 : Int) * 1003184749967420921 ≤ (129232918810000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 129232918810000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G033082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G033082P00LogValue.lo = N3.frac (842736025985) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G033082P00LogValue.hi = N3.frac (1685472051971) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (842736025985 : Int) * (1099511627776 : Int) = (842736025985 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082P00LogValue.lo) = N3.frac (842736025985) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1685472051971 : Int) * (2199023255552 : Int) = (1685472051971 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082P00LogValue.hi) = N3.frac (1685472051971) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G033082P00AtanValue.lo = N3.frac (103828440667) (68719476736) := rfl
  have hBridge37 : q11EdgeS001G033082P00AtanValue.hi = N3.frac (830627525337) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((842736025985 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-256775601791 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082P00LogValue.lo) - (1 : Rat)) = N3.frac (-256775601791) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5015923749837104605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5515066486983692699086335508480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (10775627315315190737079 : Int) * (-256775601791 : Int) * (5515066486983692699086335508480000 : Int) = (-2766918188565595812357409082508489 : Int) * 5015923749837104605000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G033082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082P00LogValue.lo) - (1 : Rat))) = N3.frac (-2766918188565595812357409082508489) (5515066486983692699086335508480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1003184749967420921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (538580711619501240145149952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (129232918810000000 : Int) * (103828440667 : Int) * (538580711619501240145149952 : Int) = (104828534710057134736484375 : Int) * 1003184749967420921 * 68719476736 := rfl
  have hBridge52 : (q11EdgeS001G033082Y * q11EdgeS001G033082P00AtanValue.lo) = N3.frac (104828534710057134736484375) (538580711619501240145149952) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5515066486983692699086335508480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (538580711619501240145149952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5515066486983692699086335508480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2766918188565595812357409082508489 : Int) * 538580711619501240145149952 + (104828534710057134736484375 : Int) * 5515066486983692699086335508480000) * (5515066486983692699086335508480000 : Int) = (-1693473993134610752655809082508489 : Int) * 5515066486983692699086335508480000 * 538580711619501240145149952 := rfl
  have hBridge57 : ((q11EdgeS001G033082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G033082Y * q11EdgeS001G033082P00AtanValue.lo)) = N3.frac (-1693473993134610752655809082508489) (5515066486983692699086335508480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1685472051971 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-513551203581 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082P00LogValue.hi) - (1 : Rat)) = N3.frac (-513551203581) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5015923749837104605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11030132973967385398172671016960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (10775627315315190737079 : Int) * (-513551203581 : Int) * (11030132973967385398172671016960000 : Int) = (-5533836377120415997399502974279899 : Int) * 5015923749837104605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G033082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082P00LogValue.hi) - (1 : Rat))) = N3.frac (-5533836377120415997399502974279899) (11030132973967385398172671016960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1003184749967420921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4308645692956009921161199616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (129232918810000000 : Int) * (830627525337 : Int) * (4308645692956009921161199616 : Int) = (838628277681466710070078125 : Int) * 1003184749967420921 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G033082Y * q11EdgeS001G033082P00AtanValue.hi) = N3.frac (838628277681466710070078125) (4308645692956009921161199616) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11030132973967385398172671016960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4308645692956009921161199616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11030132973967385398172671016960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-5533836377120415997399502974279899 : Int) * 4308645692956009921161199616 + (838628277681466710070078125 : Int) * 11030132973967385398172671016960000) * (11030132973967385398172671016960000 : Int) = (-3386947986255861219620102974279899 : Int) * 11030132973967385398172671016960000 * 4308645692956009921161199616 := rfl
  have hBridge77 : ((q11EdgeS001G033082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G033082Y * q11EdgeS001G033082P00AtanValue.hi)) = N3.frac (-3386947986255861219620102974279899) (11030132973967385398172671016960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5515066486983692699086335508480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-337619564730 : Int) * 5515066486983692699086335508480000 ≤ (-1693473993134610752655809082508489 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4686022336866303692566994182209536 rfl
  have hInt80 : (-1693473993134610752655809082508489 : Int) * 1099511627776 < ((-337619564730 : Int)+1) * 5515066486983692699086335508480000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 829044150117389006519341326270463 rfl
  have hBridge81 : (rdn ((q11EdgeS001G033082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G033082Y * q11EdgeS001G033082P00AtanValue.lo))) = N3.frac (-337619564730) 1099511627776 := root129_rdn_cert (-337619564730 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11030132973967385398172671016960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-337619564727 : Int)-1) * 11030132973967385398172671016960000 < (-3386947986255861219620102974279899 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2001568194028105747945494860005375 rfl
  have hInt84 : (-3386947986255861219620102974279899 : Int) * 1099511627776 ≤ (-337619564727 : Int) * 11030132973967385398172671016960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9028564779939279650227176156954624 rfl
  have hBridge85 : (rup ((q11EdgeS001G033082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G033082Y * q11EdgeS001G033082P00AtanValue.hi))) = N3.frac (-337619564727) 1099511627776 := root129_rup_cert (-337619564727 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G033082P00.g.lo = N3.frac (-168809782365) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-337619564730 : Int) * 549755813888 = (-168809782365 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G033082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G033082Y * q11EdgeS001G033082P00AtanValue.lo))) = q11EdgeS001G033082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G033082P00.g.hi = N3.frac (-337619564727) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-337619564727 : Int) * 1099511627776 = (-337619564727 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G033082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G033082Y * q11EdgeS001G033082P00AtanValue.hi))) = q11EdgeS001G033082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G033082P00.l.lo = N3.frac (842736025985) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (842736025985 : Int) * 1099511627776 = (842736025985 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082P00LogValue.lo) = q11EdgeS001G033082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G033082P00.l.hi = N3.frac (1685472051971) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1685472051971 : Int) * 2199023255552 = (1685472051971 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082P00LogValue.hi) = q11EdgeS001G033082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G033082P00.a.lo = N3.frac (103828440667) (68719476736) := rfl
  have hInt107 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (103828440667 : Int) * 68719476736 = (103828440667 : Int) * 68719476736 := rfl
  have hBridge110 : q11EdgeS001G033082P00AtanValue.lo = q11EdgeS001G033082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G033082P00.a.hi = N3.frac (830627525337) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (830627525337 : Int) * 549755813888 = (830627525337 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G033082P00AtanValue.hi = q11EdgeS001G033082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G033082P00_exact : edge (q11EdgeS001G033082X - pinnedEdge 0) q11EdgeS001G033082Y = q11EdgeS001G033082P00 := by
  rw [q11EdgeS001G033082P00U_exact]
  exact q11EdgeS001G033082P00AtU_exact

end Li2Lean.P0.Q11Data
end
