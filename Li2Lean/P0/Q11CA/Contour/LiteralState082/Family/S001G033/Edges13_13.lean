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
def q11EdgeS001G033082F04U : Rat := ((34601265127041437610829 : Rat) / 5015923749837104605000)
def q11EdgeS001G033082F04LogArgument : Rat := ((1197665077074417714941451567596157215658067241 : Rat) / 25159491064179920738934272409712206025000000)
def q11EdgeS001G033082F04AtanArgument : Rat := ((34601265127041437610829 : Rat) / 646164594050000000000)
theorem q11EdgeS001G033082F04U_exact : q11EdgeS001G033082X + frequencyEdge 4 = q11EdgeS001G033082F04U := by
  have hBridge1 : q11EdgeS001G033082X = N3.frac (12029608252774466888329) (5015923749837104605000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5015923749837104605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5015923749837104605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12029608252774466888329 : Int) * 2 + (9 : Int) * 5015923749837104605000) * (5015923749837104605000 : Int) = (34601265127041437610829 : Int) * 5015923749837104605000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G033082X + frequencyEdge 4) = N3.frac (34601265127041437610829) (5015923749837104605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G033082F04U = N3.frac (34601265127041437610829) (5015923749837104605000) := rfl
  have hInt9 : (5015923749837104605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5015923749837104605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34601265127041437610829 : Int) * 5015923749837104605000 = (34601265127041437610829 : Int) * 5015923749837104605000 := rfl
  have hBridge12 : (q11EdgeS001G033082X + frequencyEdge 4) = q11EdgeS001G033082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G033082F04LogArgument_exact : q11EdgeS001G033082F04U ^ 2 + q11EdgeS001G033082Y ^ 2 = q11EdgeS001G033082F04LogArgument := by
  have hBridge1 : q11EdgeS001G033082F04U = N3.frac (34601265127041437610829) (5015923749837104605000) := rfl
  have hInt2 : (5015923749837104605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5015923749837104605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25159491064179920738934272409712206025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34601265127041437610829 : Int) * (34601265127041437610829 : Int) * (25159491064179920738934272409712206025000000 : Int) = (1197247548391813913646049067596157215658067241 : Int) * 5015923749837104605000 * 5015923749837104605000 := rfl
  have hBridge6 : (q11EdgeS001G033082F04U * q11EdgeS001G033082F04U) = N3.frac (1197247548391813913646049067596157215658067241) (25159491064179920738934272409712206025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082F04U ^ 2) = (q11EdgeS001G033082F04U * q11EdgeS001G033082F04U) := pow_two q11EdgeS001G033082F04U
  have hBridge8 : (q11EdgeS001G033082F04U ^ 2) = N3.frac (1197247548391813913646049067596157215658067241) (25159491064179920738934272409712206025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1197247548391813913646049067596157215658067241 : Int) * 1006379642567196829557370896388488241 + (16701147304152051816100000000000000 : Int) * 25159491064179920738934272409712206025000000) * (25159491064179920738934272409712206025000000 : Int) = (1197665077074417714941451567596157215658067241 : Int) * 25159491064179920738934272409712206025000000 * 1006379642567196829557370896388488241 := rfl
  have hBridge21 : ((q11EdgeS001G033082F04U ^ 2) + (q11EdgeS001G033082Y ^ 2)) = N3.frac (1197665077074417714941451567596157215658067241) (25159491064179920738934272409712206025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G033082F04LogArgument = N3.frac (1197665077074417714941451567596157215658067241) (25159491064179920738934272409712206025000000) := rfl
  have hInt23 : (25159491064179920738934272409712206025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25159491064179920738934272409712206025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1197665077074417714941451567596157215658067241 : Int) * 25159491064179920738934272409712206025000000 = (1197665077074417714941451567596157215658067241 : Int) * 25159491064179920738934272409712206025000000 := rfl
  have hBridge26 : ((q11EdgeS001G033082F04U ^ 2) + (q11EdgeS001G033082Y ^ 2)) = q11EdgeS001G033082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G033082F04AtanArgument_exact : q11EdgeS001G033082F04U / q11EdgeS001G033082Y = q11EdgeS001G033082F04AtanArgument := by
  have hBridge1 : q11EdgeS001G033082F04U = N3.frac (34601265127041437610829) (5015923749837104605000) := rfl
  have hBridge2 : q11EdgeS001G033082Y = N3.frac (129232918810000000) (1003184749967420921) := rfl
  have hInt3 : (5015923749837104605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1003184749967420921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (646164594050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (129232918810000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34601265127041437610829 : Int) * 1003184749967420921 * (646164594050000000000 : Int) = (34601265127041437610829 : Int) * 5015923749837104605000 * (129232918810000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G033082F04U / q11EdgeS001G033082Y) = N3.frac (34601265127041437610829) (646164594050000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G033082F04AtanArgument = N3.frac (34601265127041437610829) (646164594050000000000) := rfl
  have hInt10 : (646164594050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (646164594050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (34601265127041437610829 : Int) * 646164594050000000000 = (34601265127041437610829 : Int) * 646164594050000000000 := rfl
  have hBridge13 : (q11EdgeS001G033082F04U / q11EdgeS001G033082Y) = q11EdgeS001G033082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G033082F04LogK : Int := 6
def q11EdgeS001G033082F04LogDown : Rat := ((102226478359 : Rat) / 137438953472)
def q11EdgeS001G033082F04LogUp : Rat := ((817811826873 : Rat) / 1099511627776)
def q11EdgeS001G033082F04LogY : Rat := ((-35212475113 : Rat) / 239665431831)
theorem q11EdgeS001G033082F04LogK_exact : logRed q11EdgeS001G033082F04LogArgument = q11EdgeS001G033082F04LogK := by
  have hBridge1 : q11EdgeS001G033082F04LogArgument = N3.frac (1197665077074417714941451567596157215658067241) (25159491064179920738934272409712206025000000) := rfl
  have hInt2 : (25159491064179920738934272409712206025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-6542708253472594015924474410454806069913639 : Int) * 1197665077074417714941451567596157215658067241 + (311451975108785791841239108762866032148079221 : Int) * 25159491064179920738934272409712206025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G033082F04LogArgument.num = (1197665077074417714941451567596157215658067241 : Int) ∧ q11EdgeS001G033082F04LogArgument.den = (25159491064179920738934272409712206025000000 : Nat) := N3.canonical hInt2 (-6542708253472594015924474410454806069913639) (311451975108785791841239108762866032148079221) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 1197665077074417714941451567596157215658067241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1197665077074417714941451567596157215658067241 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1197665077074417714941451567596157215658067241 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25159491064179920738934272409712206025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25159491064179920738934272409712206025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25159491064179920738934272409712206025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (25159491064179920738934272409712206025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (805103714053757463645896717110790592800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1197665077074417714941451567596157215658067241 : Int) * 1 * (805103714053757463645896717110790592800000000 : Int) = (1197665077074417714941451567596157215658067241 : Int) * 25159491064179920738934272409712206025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS001G033082F04LogArgument / pow2z (5 : Int)) = N3.frac (1197665077074417714941451567596157215658067241) (805103714053757463645896717110790592800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (805103714053757463645896717110790592800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 805103714053757463645896717110790592799999999 rfl
  have hInt41 : (4 : Int) * 805103714053757463645896717110790592800000000 < (1197665077074417714941451567596157215658067241 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 372580375008223290240767834345309275774201722 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G033082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS001G033082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G033082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1197665077074417714941451567596157215658067241 : Int) - (Nat.log2 25159491064179920738934272409712206025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G033082F04LogArgument (5) he hBridge42
theorem q11EdgeS001G033082F04LogDown_exact : rdn (q11EdgeS001G033082F04LogArgument / pow2z q11EdgeS001G033082F04LogK) = q11EdgeS001G033082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G033082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS001G033082F04LogK]
  have hBridge8 : pow2z q11EdgeS001G033082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082F04LogArgument = N3.frac (1197665077074417714941451567596157215658067241) (25159491064179920738934272409712206025000000) := rfl
  have hInt10 : (25159491064179920738934272409712206025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1610207428107514927291793434221581185600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1197665077074417714941451567596157215658067241 : Int) * 1 * (1610207428107514927291793434221581185600000000 : Int) = (1197665077074417714941451567596157215658067241 : Int) * 25159491064179920738934272409712206025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS001G033082F04LogArgument / pow2z q11EdgeS001G033082F04LogK) = N3.frac (1197665077074417714941451567596157215658067241) (1610207428107514927291793434221581185600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1610207428107514927291793434221581185600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (817811826872 : Int) * 1610207428107514927291793434221581185600000000 ≤ (1197665077074417714941451567596157215658067241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1090137322133929769911642946609687734771286016 rfl
  have hInt18 : (1197665077074417714941451567596157215658067241 : Int) * 1099511627776 < ((817811826872 : Int)+1) * 1610207428107514927291793434221581185600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 520070105973585157380150487611893450828713983 rfl
  have hBridge19 : (rdn (q11EdgeS001G033082F04LogArgument / pow2z q11EdgeS001G033082F04LogK)) = N3.frac (817811826872) 1099511627776 := root129_rdn_cert (817811826872 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G033082F04LogDown = N3.frac (102226478359) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (817811826872 : Int) * 137438953472 = (102226478359 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G033082F04LogArgument / pow2z q11EdgeS001G033082F04LogK)) = q11EdgeS001G033082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G033082F04LogUp_exact : rup (q11EdgeS001G033082F04LogArgument / pow2z q11EdgeS001G033082F04LogK) = q11EdgeS001G033082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G033082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS001G033082F04LogK]
  have hBridge8 : pow2z q11EdgeS001G033082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082F04LogArgument = N3.frac (1197665077074417714941451567596157215658067241) (25159491064179920738934272409712206025000000) := rfl
  have hInt10 : (25159491064179920738934272409712206025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1610207428107514927291793434221581185600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1197665077074417714941451567596157215658067241 : Int) * 1 * (1610207428107514927291793434221581185600000000 : Int) = (1197665077074417714941451567596157215658067241 : Int) * 25159491064179920738934272409712206025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS001G033082F04LogArgument / pow2z q11EdgeS001G033082F04LogK) = N3.frac (1197665077074417714941451567596157215658067241) (1610207428107514927291793434221581185600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1610207428107514927291793434221581185600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((817811826873 : Int)-1) * 1610207428107514927291793434221581185600000000 < (1197665077074417714941451567596157215658067241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1090137322133929769911642946609687734771286015 rfl
  have hInt18 : (1197665077074417714941451567596157215658067241 : Int) * 1099511627776 ≤ (817811826873 : Int) * 1610207428107514927291793434221581185600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 520070105973585157380150487611893450828713984 rfl
  have hBridge19 : (rup (q11EdgeS001G033082F04LogArgument / pow2z q11EdgeS001G033082F04LogK)) = N3.frac (817811826873) 1099511627776 := root129_rup_cert (817811826873 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G033082F04LogUp = N3.frac (817811826873) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (817811826873 : Int) * 1099511627776 = (817811826873 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G033082F04LogArgument / pow2z q11EdgeS001G033082F04LogK)) = q11EdgeS001G033082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G033082F04LogY_exact : logCoordinate q11EdgeS001G033082F04LogDown = q11EdgeS001G033082F04LogY := by
  have hBridge1 : q11EdgeS001G033082F04LogDown = N3.frac (102226478359) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((102226478359 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-35212475113 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS001G033082F04LogDown - (1 : Rat)) = N3.frac (-35212475113) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((102226478359 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (239665431831 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS001G033082F04LogDown + (1 : Rat)) = N3.frac (239665431831) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (239665431831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (239665431831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-35212475113 : Int) * 137438953472 * (239665431831 : Int) = (-35212475113 : Int) * 137438953472 * (239665431831 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G033082F04LogDown - (1 : Rat)) / (q11EdgeS001G033082F04LogDown + (1 : Rat))) = N3.frac (-35212475113) (239665431831) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G033082F04LogDown = ((q11EdgeS001G033082F04LogDown - (1 : Rat)) / (q11EdgeS001G033082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G033082F04LogDown = N3.frac (-35212475113) (239665431831) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G033082F04LogY = N3.frac (-35212475113) (239665431831) := rfl
  have hInt23 : (239665431831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (239665431831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-35212475113 : Int) * 239665431831 = (-35212475113 : Int) * 239665431831 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G033082F04LogDown = q11EdgeS001G033082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G033082F04LogH0 : Rat := ((11546490587339609304192078110293789562009454557541904842937836810037521810234795967098283880066185933381251557912732 : Rat) / 11462924057018368919685789826854659117431624208514217249708909921607195223003070544809159453725481890498815056244685)
def q11EdgeS001G033082F04LogH1 : Rat := ((67396798111645273499296659176581898964704397857778028413352118257709668044977095611027274463 : Rat) / 199565111507354634099604463648361542149416681240518699657843995098216620157568237801527257085)
def q11EdgeS001G033082F04LogH2 : Rat := ((705767632233843186306078193862596209715059262687649678322998176232672 : Rat) / 3474352053005062397971255742034290066578255346819858811944774812765485)
def q11EdgeS001G033082F04LogH3 : Rat := ((1757732057421726109982466675745333950941831035 : Rat) / 12097427347941657784322486576672501463290521977)
def q11EdgeS001G033082F04LogH4 : Rat := ((23814591740532947681596 : Rat) / 210611570454045596046057)
def q11EdgeS001G033082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G033082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G033082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G033082F04LogP1 : Rat := ((1239918403583644362769 : Rat) / 57439519214739708012561)
def q11EdgeS001G033082F04LogP2 : Rat := ((1537397647545413181749623018006032073347361 : Rat) / 3299298367620452122997041793637954944533778721)
def q11EdgeS001G033082F04LogP3 : Rat := ((1906247636817759052614343651789151039601743917831479379632802609 : Rat) / 189510111982094312616613949565506730904268473462901389742442262514481)
def q11EdgeS001G033082F04LogP4 : Rat := ((2363591526678170493826783080865271993906443559868424847985610616219863942939365664321 : Rat) / 10885369718582980041796607108092447753604546249482838163155127005357270190412812970992395841)
def q11EdgeS001G033082F04LogP5 : Rat := ((2930660632482625924101714917466158768341905500187080530142306804129506998391665306914654249320708404064849 : Rat) / 625250403110092850164679445101163224587179502282593668165940541178574284891076575171408697475935375845389912158801)
def q11EdgeS001G033082F04LogP6 : Rat := ((3633780052873291018396114279962061548331580088239974418542347241613685474206976225686552360049824788009509188122238763957206881 : Rat) / 35914082543465926357395658926514614206320923995876640499686296380671626453793802801575725285899408569014179206758288195839519056734699361)
theorem q11EdgeS001G033082F04LogH6_exact : hsum (q11EdgeS001G033082F04LogY ^ 2) 6 0 = q11EdgeS001G033082F04LogH6 := by
  have hBridge1 : q11EdgeS001G033082F04LogY = N3.frac (-35212475113) (239665431831) := rfl
  have hInt2 : (239665431831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (239665431831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57439519214739708012561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-35212475113 : Int) * (-35212475113 : Int) * (57439519214739708012561 : Int) = (1239918403583644362769 : Int) * 239665431831 * 239665431831 := rfl
  have hBridge6 : (q11EdgeS001G033082F04LogY * q11EdgeS001G033082F04LogY) = N3.frac (1239918403583644362769) (57439519214739708012561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082F04LogY ^ 2) = (q11EdgeS001G033082F04LogY * q11EdgeS001G033082F04LogY) := pow_two q11EdgeS001G033082F04LogY
  have hBridge8 : (q11EdgeS001G033082F04LogY ^ 2) = N3.frac (1239918403583644362769) (57439519214739708012561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G033082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G033082F04LogH5_exact : hsum (q11EdgeS001G033082F04LogY ^ 2) 5 1 = q11EdgeS001G033082F04LogH5 := by
  have hBridge1 : q11EdgeS001G033082F04LogY = N3.frac (-35212475113) (239665431831) := rfl
  have hInt2 : (239665431831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (239665431831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57439519214739708012561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-35212475113 : Int) * (-35212475113 : Int) * (57439519214739708012561 : Int) = (1239918403583644362769 : Int) * 239665431831 * 239665431831 := rfl
  have hBridge6 : (q11EdgeS001G033082F04LogY * q11EdgeS001G033082F04LogY) = N3.frac (1239918403583644362769) (57439519214739708012561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082F04LogY ^ 2) = (q11EdgeS001G033082F04LogY * q11EdgeS001G033082F04LogY) := pow_two q11EdgeS001G033082F04LogY
  have hBridge8 : (q11EdgeS001G033082F04LogY ^ 2) = N3.frac (1239918403583644362769) (57439519214739708012561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G033082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (57439519214739708012561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1239918403583644362769 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 57439519214739708012561 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G033082F04LogY ^ 2) * q11EdgeS001G033082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G033082F04LogY ^ 2) * q11EdgeS001G033082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G033082F04LogY ^ 2) * q11EdgeS001G033082F04LogH6)) = q11EdgeS001G033082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G033082F04LogY ^ 2) 5 0 q11EdgeS001G033082F04LogH6 q11EdgeS001G033082F04LogH5 q11EdgeS001G033082F04LogH6_exact hBridge32
theorem q11EdgeS001G033082F04LogH4_exact : hsum (q11EdgeS001G033082F04LogY ^ 2) 4 2 = q11EdgeS001G033082F04LogH4 := by
  have hBridge1 : q11EdgeS001G033082F04LogY = N3.frac (-35212475113) (239665431831) := rfl
  have hInt2 : (239665431831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (239665431831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57439519214739708012561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-35212475113 : Int) * (-35212475113 : Int) * (57439519214739708012561 : Int) = (1239918403583644362769 : Int) * 239665431831 * 239665431831 := rfl
  have hBridge6 : (q11EdgeS001G033082F04LogY * q11EdgeS001G033082F04LogY) = N3.frac (1239918403583644362769) (57439519214739708012561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082F04LogY ^ 2) = (q11EdgeS001G033082F04LogY * q11EdgeS001G033082F04LogY) := pow_two q11EdgeS001G033082F04LogY
  have hBridge8 : (q11EdgeS001G033082F04LogY ^ 2) = N3.frac (1239918403583644362769) (57439519214739708012561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082F04LogH4 = N3.frac (23814591740532947681596) (210611570454045596046057) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G033082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (57439519214739708012561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (631834711362136788138171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1239918403583644362769 : Int) * (1 : Int) * (631834711362136788138171 : Int) = (1239918403583644362769 : Int) * 57439519214739708012561 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G033082F04LogY ^ 2) * q11EdgeS001G033082F04LogH5) = N3.frac (1239918403583644362769) (631834711362136788138171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (631834711362136788138171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (210611570454045596046057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 631834711362136788138171 + (1239918403583644362769 : Int) * 9) * (210611570454045596046057 : Int) = (23814591740532947681596 : Int) * 9 * 631834711362136788138171 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G033082F04LogY ^ 2) * q11EdgeS001G033082F04LogH5)) = N3.frac (23814591740532947681596) (210611570454045596046057) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (210611570454045596046057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (210611570454045596046057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (23814591740532947681596 : Int) * 210611570454045596046057 = (23814591740532947681596 : Int) * 210611570454045596046057 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G033082F04LogY ^ 2) * q11EdgeS001G033082F04LogH5)) = q11EdgeS001G033082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G033082F04LogY ^ 2) 4 1 q11EdgeS001G033082F04LogH5 q11EdgeS001G033082F04LogH4 q11EdgeS001G033082F04LogH5_exact hBridge32
theorem q11EdgeS001G033082F04LogH3_exact : hsum (q11EdgeS001G033082F04LogY ^ 2) 3 3 = q11EdgeS001G033082F04LogH3 := by
  have hBridge1 : q11EdgeS001G033082F04LogY = N3.frac (-35212475113) (239665431831) := rfl
  have hInt2 : (239665431831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (239665431831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57439519214739708012561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-35212475113 : Int) * (-35212475113 : Int) * (57439519214739708012561 : Int) = (1239918403583644362769 : Int) * 239665431831 * 239665431831 := rfl
  have hBridge6 : (q11EdgeS001G033082F04LogY * q11EdgeS001G033082F04LogY) = N3.frac (1239918403583644362769) (57439519214739708012561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082F04LogY ^ 2) = (q11EdgeS001G033082F04LogY * q11EdgeS001G033082F04LogY) := pow_two q11EdgeS001G033082F04LogY
  have hBridge8 : (q11EdgeS001G033082F04LogY ^ 2) = N3.frac (1239918403583644362769) (57439519214739708012561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082F04LogH3 = N3.frac (1757732057421726109982466675745333950941831035) (12097427347941657784322486576672501463290521977) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G033082F04LogH4 = N3.frac (23814591740532947681596) (210611570454045596046057) := rfl
  have hInt19 : (57439519214739708012561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (210611570454045596046057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12097427347941657784322486576672501463290521977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1239918403583644362769 : Int) * (23814591740532947681596 : Int) * (12097427347941657784322486576672501463290521977 : Int) = (29528150572917855079254307649262313328899324 : Int) * 57439519214739708012561 * 210611570454045596046057 := rfl
  have hBridge23 : ((q11EdgeS001G033082F04LogY ^ 2) * q11EdgeS001G033082F04LogH4) = N3.frac (29528150572917855079254307649262313328899324) (12097427347941657784322486576672501463290521977) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12097427347941657784322486576672501463290521977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12097427347941657784322486576672501463290521977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12097427347941657784322486576672501463290521977 + (29528150572917855079254307649262313328899324 : Int) * 7) * (12097427347941657784322486576672501463290521977 : Int) = (1757732057421726109982466675745333950941831035 : Int) * 7 * 12097427347941657784322486576672501463290521977 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G033082F04LogY ^ 2) * q11EdgeS001G033082F04LogH4)) = N3.frac (1757732057421726109982466675745333950941831035) (12097427347941657784322486576672501463290521977) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12097427347941657784322486576672501463290521977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12097427347941657784322486576672501463290521977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1757732057421726109982466675745333950941831035 : Int) * 12097427347941657784322486576672501463290521977 = (1757732057421726109982466675745333950941831035 : Int) * 12097427347941657784322486576672501463290521977 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G033082F04LogY ^ 2) * q11EdgeS001G033082F04LogH4)) = q11EdgeS001G033082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G033082F04LogY ^ 2) 3 2 q11EdgeS001G033082F04LogH4 q11EdgeS001G033082F04LogH3 q11EdgeS001G033082F04LogH4_exact hBridge32
theorem q11EdgeS001G033082F04LogH2_exact : hsum (q11EdgeS001G033082F04LogY ^ 2) 2 4 = q11EdgeS001G033082F04LogH2 := by
  have hBridge1 : q11EdgeS001G033082F04LogY = N3.frac (-35212475113) (239665431831) := rfl
  have hInt2 : (239665431831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (239665431831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57439519214739708012561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-35212475113 : Int) * (-35212475113 : Int) * (57439519214739708012561 : Int) = (1239918403583644362769 : Int) * 239665431831 * 239665431831 := rfl
  have hBridge6 : (q11EdgeS001G033082F04LogY * q11EdgeS001G033082F04LogY) = N3.frac (1239918403583644362769) (57439519214739708012561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082F04LogY ^ 2) = (q11EdgeS001G033082F04LogY * q11EdgeS001G033082F04LogY) := pow_two q11EdgeS001G033082F04LogY
  have hBridge8 : (q11EdgeS001G033082F04LogY ^ 2) = N3.frac (1239918403583644362769) (57439519214739708012561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082F04LogH2 = N3.frac (705767632233843186306078193862596209715059262687649678322998176232672) (3474352053005062397971255742034290066578255346819858811944774812765485) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G033082F04LogH3 = N3.frac (1757732057421726109982466675745333950941831035) (12097427347941657784322486576672501463290521977) := rfl
  have hInt19 : (57439519214739708012561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12097427347941657784322486576672501463290521977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (694870410601012479594251148406858013315651069363971762388954962553097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1239918403583644362769 : Int) * (1757732057421726109982466675745333950941831035 : Int) * (694870410601012479594251148406858013315651069363971762388954962553097 : Int) = (2179444326566141342365409091147639279881638664735583186808642735915 : Int) * 57439519214739708012561 * 12097427347941657784322486576672501463290521977 := rfl
  have hBridge23 : ((q11EdgeS001G033082F04LogY ^ 2) * q11EdgeS001G033082F04LogH3) = N3.frac (2179444326566141342365409091147639279881638664735583186808642735915) (694870410601012479594251148406858013315651069363971762388954962553097) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (694870410601012479594251148406858013315651069363971762388954962553097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3474352053005062397971255742034290066578255346819858811944774812765485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 694870410601012479594251148406858013315651069363971762388954962553097 + (2179444326566141342365409091147639279881638664735583186808642735915 : Int) * 5) * (3474352053005062397971255742034290066578255346819858811944774812765485 : Int) = (705767632233843186306078193862596209715059262687649678322998176232672 : Int) * 5 * 694870410601012479594251148406858013315651069363971762388954962553097 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G033082F04LogY ^ 2) * q11EdgeS001G033082F04LogH3)) = N3.frac (705767632233843186306078193862596209715059262687649678322998176232672) (3474352053005062397971255742034290066578255346819858811944774812765485) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3474352053005062397971255742034290066578255346819858811944774812765485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3474352053005062397971255742034290066578255346819858811944774812765485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (705767632233843186306078193862596209715059262687649678322998176232672 : Int) * 3474352053005062397971255742034290066578255346819858811944774812765485 = (705767632233843186306078193862596209715059262687649678322998176232672 : Int) * 3474352053005062397971255742034290066578255346819858811944774812765485 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G033082F04LogY ^ 2) * q11EdgeS001G033082F04LogH3)) = q11EdgeS001G033082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G033082F04LogY ^ 2) 2 3 q11EdgeS001G033082F04LogH3 q11EdgeS001G033082F04LogH2 q11EdgeS001G033082F04LogH3_exact hBridge32
theorem q11EdgeS001G033082F04LogH1_exact : hsum (q11EdgeS001G033082F04LogY ^ 2) 1 5 = q11EdgeS001G033082F04LogH1 := by
  have hBridge1 : q11EdgeS001G033082F04LogY = N3.frac (-35212475113) (239665431831) := rfl
  have hInt2 : (239665431831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (239665431831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57439519214739708012561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-35212475113 : Int) * (-35212475113 : Int) * (57439519214739708012561 : Int) = (1239918403583644362769 : Int) * 239665431831 * 239665431831 := rfl
  have hBridge6 : (q11EdgeS001G033082F04LogY * q11EdgeS001G033082F04LogY) = N3.frac (1239918403583644362769) (57439519214739708012561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082F04LogY ^ 2) = (q11EdgeS001G033082F04LogY * q11EdgeS001G033082F04LogY) := pow_two q11EdgeS001G033082F04LogY
  have hBridge8 : (q11EdgeS001G033082F04LogY ^ 2) = N3.frac (1239918403583644362769) (57439519214739708012561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082F04LogH1 = N3.frac (67396798111645273499296659176581898964704397857778028413352118257709668044977095611027274463) (199565111507354634099604463648361542149416681240518699657843995098216620157568237801527257085) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G033082F04LogH2 = N3.frac (705767632233843186306078193862596209715059262687649678322998176232672) (3474352053005062397971255742034290066578255346819858811944774812765485) := rfl
  have hInt19 : (57439519214739708012561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3474352053005062397971255742034290066578255346819858811944774812765485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (199565111507354634099604463648361542149416681240518699657843995098216620157568237801527257085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1239918403583644362769 : Int) * (705767632233843186306078193862596209715059262687649678322998176232672 : Int) * (199565111507354634099604463648361542149416681240518699657843995098216620157568237801527257085 : Int) = (875094275860395466095171293794718248232170777605128527404119891637461325787683010518188768 : Int) * 57439519214739708012561 * 3474352053005062397971255742034290066578255346819858811944774812765485 := rfl
  have hBridge23 : ((q11EdgeS001G033082F04LogY ^ 2) * q11EdgeS001G033082F04LogH2) = N3.frac (875094275860395466095171293794718248232170777605128527404119891637461325787683010518188768) (199565111507354634099604463648361542149416681240518699657843995098216620157568237801527257085) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (199565111507354634099604463648361542149416681240518699657843995098216620157568237801527257085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (199565111507354634099604463648361542149416681240518699657843995098216620157568237801527257085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 199565111507354634099604463648361542149416681240518699657843995098216620157568237801527257085 + (875094275860395466095171293794718248232170777605128527404119891637461325787683010518188768 : Int) * 3) * (199565111507354634099604463648361542149416681240518699657843995098216620157568237801527257085 : Int) = (67396798111645273499296659176581898964704397857778028413352118257709668044977095611027274463 : Int) * 3 * 199565111507354634099604463648361542149416681240518699657843995098216620157568237801527257085 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G033082F04LogY ^ 2) * q11EdgeS001G033082F04LogH2)) = N3.frac (67396798111645273499296659176581898964704397857778028413352118257709668044977095611027274463) (199565111507354634099604463648361542149416681240518699657843995098216620157568237801527257085) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (199565111507354634099604463648361542149416681240518699657843995098216620157568237801527257085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (199565111507354634099604463648361542149416681240518699657843995098216620157568237801527257085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (67396798111645273499296659176581898964704397857778028413352118257709668044977095611027274463 : Int) * 199565111507354634099604463648361542149416681240518699657843995098216620157568237801527257085 = (67396798111645273499296659176581898964704397857778028413352118257709668044977095611027274463 : Int) * 199565111507354634099604463648361542149416681240518699657843995098216620157568237801527257085 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G033082F04LogY ^ 2) * q11EdgeS001G033082F04LogH2)) = q11EdgeS001G033082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G033082F04LogY ^ 2) 1 4 q11EdgeS001G033082F04LogH2 q11EdgeS001G033082F04LogH1 q11EdgeS001G033082F04LogH2_exact hBridge32
theorem q11EdgeS001G033082F04LogH0_exact : hsum (q11EdgeS001G033082F04LogY ^ 2) 0 6 = q11EdgeS001G033082F04LogH0 := by
  have hBridge1 : q11EdgeS001G033082F04LogY = N3.frac (-35212475113) (239665431831) := rfl
  have hInt2 : (239665431831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (239665431831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57439519214739708012561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-35212475113 : Int) * (-35212475113 : Int) * (57439519214739708012561 : Int) = (1239918403583644362769 : Int) * 239665431831 * 239665431831 := rfl
  have hBridge6 : (q11EdgeS001G033082F04LogY * q11EdgeS001G033082F04LogY) = N3.frac (1239918403583644362769) (57439519214739708012561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082F04LogY ^ 2) = (q11EdgeS001G033082F04LogY * q11EdgeS001G033082F04LogY) := pow_two q11EdgeS001G033082F04LogY
  have hBridge8 : (q11EdgeS001G033082F04LogY ^ 2) = N3.frac (1239918403583644362769) (57439519214739708012561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082F04LogH0 = N3.frac (11546490587339609304192078110293789562009454557541904842937836810037521810234795967098283880066185933381251557912732) (11462924057018368919685789826854659117431624208514217249708909921607195223003070544809159453725481890498815056244685) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G033082F04LogH1 = N3.frac (67396798111645273499296659176581898964704397857778028413352118257709668044977095611027274463) (199565111507354634099604463648361542149416681240518699657843995098216620157568237801527257085) := rfl
  have hInt19 : (57439519214739708012561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (199565111507354634099604463648361542149416681240518699657843995098216620157568237801527257085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11462924057018368919685789826854659117431624208514217249708909921607195223003070544809159453725481890498815056244685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1239918403583644362769 : Int) * (67396798111645273499296659176581898964704397857778028413352118257709668044977095611027274463 : Int) * (11462924057018368919685789826854659117431624208514217249708909921607195223003070544809159453725481890498815056244685 : Int) = (83566530321240384506288283439130444577830349027687593228926888430326587231725422289124426340704042882436501668047 : Int) * 57439519214739708012561 * 199565111507354634099604463648361542149416681240518699657843995098216620157568237801527257085 := rfl
  have hBridge23 : ((q11EdgeS001G033082F04LogY ^ 2) * q11EdgeS001G033082F04LogH1) = N3.frac (83566530321240384506288283439130444577830349027687593228926888430326587231725422289124426340704042882436501668047) (11462924057018368919685789826854659117431624208514217249708909921607195223003070544809159453725481890498815056244685) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11462924057018368919685789826854659117431624208514217249708909921607195223003070544809159453725481890498815056244685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11462924057018368919685789826854659117431624208514217249708909921607195223003070544809159453725481890498815056244685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11462924057018368919685789826854659117431624208514217249708909921607195223003070544809159453725481890498815056244685 + (83566530321240384506288283439130444577830349027687593228926888430326587231725422289124426340704042882436501668047 : Int) * 1) * (11462924057018368919685789826854659117431624208514217249708909921607195223003070544809159453725481890498815056244685 : Int) = (11546490587339609304192078110293789562009454557541904842937836810037521810234795967098283880066185933381251557912732 : Int) * 1 * 11462924057018368919685789826854659117431624208514217249708909921607195223003070544809159453725481890498815056244685 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G033082F04LogY ^ 2) * q11EdgeS001G033082F04LogH1)) = N3.frac (11546490587339609304192078110293789562009454557541904842937836810037521810234795967098283880066185933381251557912732) (11462924057018368919685789826854659117431624208514217249708909921607195223003070544809159453725481890498815056244685) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11462924057018368919685789826854659117431624208514217249708909921607195223003070544809159453725481890498815056244685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11462924057018368919685789826854659117431624208514217249708909921607195223003070544809159453725481890498815056244685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11546490587339609304192078110293789562009454557541904842937836810037521810234795967098283880066185933381251557912732 : Int) * 11462924057018368919685789826854659117431624208514217249708909921607195223003070544809159453725481890498815056244685 = (11546490587339609304192078110293789562009454557541904842937836810037521810234795967098283880066185933381251557912732 : Int) * 11462924057018368919685789826854659117431624208514217249708909921607195223003070544809159453725481890498815056244685 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G033082F04LogY ^ 2) * q11EdgeS001G033082F04LogH1)) = q11EdgeS001G033082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G033082F04LogY ^ 2) 0 5 q11EdgeS001G033082F04LogH1 q11EdgeS001G033082F04LogH0 q11EdgeS001G033082F04LogH1_exact hBridge32
theorem q11EdgeS001G033082F04LogP0_exact : (q11EdgeS001G033082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G033082F04LogP0 := by
  have hBridge1 : q11EdgeS001G033082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G033082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G033082F04LogP1_exact : (q11EdgeS001G033082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G033082F04LogP1 := by
  have hBridge1 : q11EdgeS001G033082F04LogP1 = N3.frac (1239918403583644362769) (57439519214739708012561) := rfl
  have hBridge2 : q11EdgeS001G033082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G033082F04LogY = N3.frac (-35212475113) (239665431831) := rfl
  have hInt4 : (239665431831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (239665431831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (57439519214739708012561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-35212475113 : Int) * (-35212475113 : Int) * (57439519214739708012561 : Int) = (1239918403583644362769 : Int) * 239665431831 * 239665431831 := rfl
  have hBridge8 : (q11EdgeS001G033082F04LogY * q11EdgeS001G033082F04LogY) = N3.frac (1239918403583644362769) (57439519214739708012561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082F04LogY ^ 2) = (q11EdgeS001G033082F04LogY * q11EdgeS001G033082F04LogY) := pow_two q11EdgeS001G033082F04LogY
  have hBridge10 : (q11EdgeS001G033082F04LogY ^ 2) = N3.frac (1239918403583644362769) (57439519214739708012561) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57439519214739708012561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (57439519214739708012561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1239918403583644362769 : Int) * (57439519214739708012561 : Int) = (1239918403583644362769 : Int) * 1 * 57439519214739708012561 := rfl
  have hBridge15 : (q11EdgeS001G033082F04LogP0 * (q11EdgeS001G033082F04LogY ^ 2)) = N3.frac (1239918403583644362769) (57439519214739708012561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (57439519214739708012561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (57439519214739708012561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1239918403583644362769 : Int) * 57439519214739708012561 = (1239918403583644362769 : Int) * 57439519214739708012561 := rfl
  have hBridge19 : (q11EdgeS001G033082F04LogP0 * (q11EdgeS001G033082F04LogY ^ 2)) = q11EdgeS001G033082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082F04LogY ^ 2) 0 q11EdgeS001G033082F04LogP0 q11EdgeS001G033082F04LogP1 q11EdgeS001G033082F04LogP0_exact hBridge19
theorem q11EdgeS001G033082F04LogP2_exact : (q11EdgeS001G033082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G033082F04LogP2 := by
  have hBridge1 : q11EdgeS001G033082F04LogP2 = N3.frac (1537397647545413181749623018006032073347361) (3299298367620452122997041793637954944533778721) := rfl
  have hBridge2 : q11EdgeS001G033082F04LogP1 = N3.frac (1239918403583644362769) (57439519214739708012561) := rfl
  have hBridge3 : q11EdgeS001G033082F04LogY = N3.frac (-35212475113) (239665431831) := rfl
  have hInt4 : (239665431831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (239665431831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (57439519214739708012561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-35212475113 : Int) * (-35212475113 : Int) * (57439519214739708012561 : Int) = (1239918403583644362769 : Int) * 239665431831 * 239665431831 := rfl
  have hBridge8 : (q11EdgeS001G033082F04LogY * q11EdgeS001G033082F04LogY) = N3.frac (1239918403583644362769) (57439519214739708012561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082F04LogY ^ 2) = (q11EdgeS001G033082F04LogY * q11EdgeS001G033082F04LogY) := pow_two q11EdgeS001G033082F04LogY
  have hBridge10 : (q11EdgeS001G033082F04LogY ^ 2) = N3.frac (1239918403583644362769) (57439519214739708012561) := hBridge9.trans hBridge8
  have hInt11 : (57439519214739708012561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57439519214739708012561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3299298367620452122997041793637954944533778721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1239918403583644362769 : Int) * (1239918403583644362769 : Int) * (3299298367620452122997041793637954944533778721 : Int) = (1537397647545413181749623018006032073347361 : Int) * 57439519214739708012561 * 57439519214739708012561 := rfl
  have hBridge15 : (q11EdgeS001G033082F04LogP1 * (q11EdgeS001G033082F04LogY ^ 2)) = N3.frac (1537397647545413181749623018006032073347361) (3299298367620452122997041793637954944533778721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3299298367620452122997041793637954944533778721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3299298367620452122997041793637954944533778721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1537397647545413181749623018006032073347361 : Int) * 3299298367620452122997041793637954944533778721 = (1537397647545413181749623018006032073347361 : Int) * 3299298367620452122997041793637954944533778721 := rfl
  have hBridge19 : (q11EdgeS001G033082F04LogP1 * (q11EdgeS001G033082F04LogY ^ 2)) = q11EdgeS001G033082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082F04LogY ^ 2) 1 q11EdgeS001G033082F04LogP1 q11EdgeS001G033082F04LogP2 q11EdgeS001G033082F04LogP1_exact hBridge19
theorem q11EdgeS001G033082F04LogP3_exact : (q11EdgeS001G033082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G033082F04LogP3 := by
  have hBridge1 : q11EdgeS001G033082F04LogP3 = N3.frac (1906247636817759052614343651789151039601743917831479379632802609) (189510111982094312616613949565506730904268473462901389742442262514481) := rfl
  have hBridge2 : q11EdgeS001G033082F04LogP2 = N3.frac (1537397647545413181749623018006032073347361) (3299298367620452122997041793637954944533778721) := rfl
  have hBridge3 : q11EdgeS001G033082F04LogY = N3.frac (-35212475113) (239665431831) := rfl
  have hInt4 : (239665431831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (239665431831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (57439519214739708012561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-35212475113 : Int) * (-35212475113 : Int) * (57439519214739708012561 : Int) = (1239918403583644362769 : Int) * 239665431831 * 239665431831 := rfl
  have hBridge8 : (q11EdgeS001G033082F04LogY * q11EdgeS001G033082F04LogY) = N3.frac (1239918403583644362769) (57439519214739708012561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082F04LogY ^ 2) = (q11EdgeS001G033082F04LogY * q11EdgeS001G033082F04LogY) := pow_two q11EdgeS001G033082F04LogY
  have hBridge10 : (q11EdgeS001G033082F04LogY ^ 2) = N3.frac (1239918403583644362769) (57439519214739708012561) := hBridge9.trans hBridge8
  have hInt11 : (3299298367620452122997041793637954944533778721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57439519214739708012561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (189510111982094312616613949565506730904268473462901389742442262514481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1537397647545413181749623018006032073347361 : Int) * (1239918403583644362769 : Int) * (189510111982094312616613949565506730904268473462901389742442262514481 : Int) = (1906247636817759052614343651789151039601743917831479379632802609 : Int) * 3299298367620452122997041793637954944533778721 * 57439519214739708012561 := rfl
  have hBridge15 : (q11EdgeS001G033082F04LogP2 * (q11EdgeS001G033082F04LogY ^ 2)) = N3.frac (1906247636817759052614343651789151039601743917831479379632802609) (189510111982094312616613949565506730904268473462901389742442262514481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (189510111982094312616613949565506730904268473462901389742442262514481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (189510111982094312616613949565506730904268473462901389742442262514481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1906247636817759052614343651789151039601743917831479379632802609 : Int) * 189510111982094312616613949565506730904268473462901389742442262514481 = (1906247636817759052614343651789151039601743917831479379632802609 : Int) * 189510111982094312616613949565506730904268473462901389742442262514481 := rfl
  have hBridge19 : (q11EdgeS001G033082F04LogP2 * (q11EdgeS001G033082F04LogY ^ 2)) = q11EdgeS001G033082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082F04LogY ^ 2) 2 q11EdgeS001G033082F04LogP2 q11EdgeS001G033082F04LogP3 q11EdgeS001G033082F04LogP2_exact hBridge19
theorem q11EdgeS001G033082F04LogP4_exact : (q11EdgeS001G033082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G033082F04LogP4 := by
  have hBridge1 : q11EdgeS001G033082F04LogP4 = N3.frac (2363591526678170493826783080865271993906443559868424847985610616219863942939365664321) (10885369718582980041796607108092447753604546249482838163155127005357270190412812970992395841) := rfl
  have hBridge2 : q11EdgeS001G033082F04LogP3 = N3.frac (1906247636817759052614343651789151039601743917831479379632802609) (189510111982094312616613949565506730904268473462901389742442262514481) := rfl
  have hBridge3 : q11EdgeS001G033082F04LogY = N3.frac (-35212475113) (239665431831) := rfl
  have hInt4 : (239665431831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (239665431831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (57439519214739708012561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-35212475113 : Int) * (-35212475113 : Int) * (57439519214739708012561 : Int) = (1239918403583644362769 : Int) * 239665431831 * 239665431831 := rfl
  have hBridge8 : (q11EdgeS001G033082F04LogY * q11EdgeS001G033082F04LogY) = N3.frac (1239918403583644362769) (57439519214739708012561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082F04LogY ^ 2) = (q11EdgeS001G033082F04LogY * q11EdgeS001G033082F04LogY) := pow_two q11EdgeS001G033082F04LogY
  have hBridge10 : (q11EdgeS001G033082F04LogY ^ 2) = N3.frac (1239918403583644362769) (57439519214739708012561) := hBridge9.trans hBridge8
  have hInt11 : (189510111982094312616613949565506730904268473462901389742442262514481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57439519214739708012561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10885369718582980041796607108092447753604546249482838163155127005357270190412812970992395841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1906247636817759052614343651789151039601743917831479379632802609 : Int) * (1239918403583644362769 : Int) * (10885369718582980041796607108092447753604546249482838163155127005357270190412812970992395841 : Int) = (2363591526678170493826783080865271993906443559868424847985610616219863942939365664321 : Int) * 189510111982094312616613949565506730904268473462901389742442262514481 * 57439519214739708012561 := rfl
  have hBridge15 : (q11EdgeS001G033082F04LogP3 * (q11EdgeS001G033082F04LogY ^ 2)) = N3.frac (2363591526678170493826783080865271993906443559868424847985610616219863942939365664321) (10885369718582980041796607108092447753604546249482838163155127005357270190412812970992395841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10885369718582980041796607108092447753604546249482838163155127005357270190412812970992395841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (10885369718582980041796607108092447753604546249482838163155127005357270190412812970992395841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2363591526678170493826783080865271993906443559868424847985610616219863942939365664321 : Int) * 10885369718582980041796607108092447753604546249482838163155127005357270190412812970992395841 = (2363591526678170493826783080865271993906443559868424847985610616219863942939365664321 : Int) * 10885369718582980041796607108092447753604546249482838163155127005357270190412812970992395841 := rfl
  have hBridge19 : (q11EdgeS001G033082F04LogP3 * (q11EdgeS001G033082F04LogY ^ 2)) = q11EdgeS001G033082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082F04LogY ^ 2) 3 q11EdgeS001G033082F04LogP3 q11EdgeS001G033082F04LogP4 q11EdgeS001G033082F04LogP3_exact hBridge19
theorem q11EdgeS001G033082F04LogP5_exact : (q11EdgeS001G033082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G033082F04LogP5 := by
  have hBridge1 : q11EdgeS001G033082F04LogP5 = N3.frac (2930660632482625924101714917466158768341905500187080530142306804129506998391665306914654249320708404064849) (625250403110092850164679445101163224587179502282593668165940541178574284891076575171408697475935375845389912158801) := rfl
  have hBridge2 : q11EdgeS001G033082F04LogP4 = N3.frac (2363591526678170493826783080865271993906443559868424847985610616219863942939365664321) (10885369718582980041796607108092447753604546249482838163155127005357270190412812970992395841) := rfl
  have hBridge3 : q11EdgeS001G033082F04LogY = N3.frac (-35212475113) (239665431831) := rfl
  have hInt4 : (239665431831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (239665431831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (57439519214739708012561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-35212475113 : Int) * (-35212475113 : Int) * (57439519214739708012561 : Int) = (1239918403583644362769 : Int) * 239665431831 * 239665431831 := rfl
  have hBridge8 : (q11EdgeS001G033082F04LogY * q11EdgeS001G033082F04LogY) = N3.frac (1239918403583644362769) (57439519214739708012561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082F04LogY ^ 2) = (q11EdgeS001G033082F04LogY * q11EdgeS001G033082F04LogY) := pow_two q11EdgeS001G033082F04LogY
  have hBridge10 : (q11EdgeS001G033082F04LogY ^ 2) = N3.frac (1239918403583644362769) (57439519214739708012561) := hBridge9.trans hBridge8
  have hInt11 : (10885369718582980041796607108092447753604546249482838163155127005357270190412812970992395841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57439519214739708012561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (625250403110092850164679445101163224587179502282593668165940541178574284891076575171408697475935375845389912158801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2363591526678170493826783080865271993906443559868424847985610616219863942939365664321 : Int) * (1239918403583644362769 : Int) * (625250403110092850164679445101163224587179502282593668165940541178574284891076575171408697475935375845389912158801 : Int) = (2930660632482625924101714917466158768341905500187080530142306804129506998391665306914654249320708404064849 : Int) * 10885369718582980041796607108092447753604546249482838163155127005357270190412812970992395841 * 57439519214739708012561 := rfl
  have hBridge15 : (q11EdgeS001G033082F04LogP4 * (q11EdgeS001G033082F04LogY ^ 2)) = N3.frac (2930660632482625924101714917466158768341905500187080530142306804129506998391665306914654249320708404064849) (625250403110092850164679445101163224587179502282593668165940541178574284891076575171408697475935375845389912158801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (625250403110092850164679445101163224587179502282593668165940541178574284891076575171408697475935375845389912158801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (625250403110092850164679445101163224587179502282593668165940541178574284891076575171408697475935375845389912158801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2930660632482625924101714917466158768341905500187080530142306804129506998391665306914654249320708404064849 : Int) * 625250403110092850164679445101163224587179502282593668165940541178574284891076575171408697475935375845389912158801 = (2930660632482625924101714917466158768341905500187080530142306804129506998391665306914654249320708404064849 : Int) * 625250403110092850164679445101163224587179502282593668165940541178574284891076575171408697475935375845389912158801 := rfl
  have hBridge19 : (q11EdgeS001G033082F04LogP4 * (q11EdgeS001G033082F04LogY ^ 2)) = q11EdgeS001G033082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082F04LogY ^ 2) 4 q11EdgeS001G033082F04LogP4 q11EdgeS001G033082F04LogP5 q11EdgeS001G033082F04LogP4_exact hBridge19
theorem q11EdgeS001G033082F04LogP6_exact : (q11EdgeS001G033082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G033082F04LogP6 := by
  have hBridge1 : q11EdgeS001G033082F04LogP6 = N3.frac (3633780052873291018396114279962061548331580088239974418542347241613685474206976225686552360049824788009509188122238763957206881) (35914082543465926357395658926514614206320923995876640499686296380671626453793802801575725285899408569014179206758288195839519056734699361) := rfl
  have hBridge2 : q11EdgeS001G033082F04LogP5 = N3.frac (2930660632482625924101714917466158768341905500187080530142306804129506998391665306914654249320708404064849) (625250403110092850164679445101163224587179502282593668165940541178574284891076575171408697475935375845389912158801) := rfl
  have hBridge3 : q11EdgeS001G033082F04LogY = N3.frac (-35212475113) (239665431831) := rfl
  have hInt4 : (239665431831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (239665431831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (57439519214739708012561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-35212475113 : Int) * (-35212475113 : Int) * (57439519214739708012561 : Int) = (1239918403583644362769 : Int) * 239665431831 * 239665431831 := rfl
  have hBridge8 : (q11EdgeS001G033082F04LogY * q11EdgeS001G033082F04LogY) = N3.frac (1239918403583644362769) (57439519214739708012561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082F04LogY ^ 2) = (q11EdgeS001G033082F04LogY * q11EdgeS001G033082F04LogY) := pow_two q11EdgeS001G033082F04LogY
  have hBridge10 : (q11EdgeS001G033082F04LogY ^ 2) = N3.frac (1239918403583644362769) (57439519214739708012561) := hBridge9.trans hBridge8
  have hInt11 : (625250403110092850164679445101163224587179502282593668165940541178574284891076575171408697475935375845389912158801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57439519214739708012561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (35914082543465926357395658926514614206320923995876640499686296380671626453793802801575725285899408569014179206758288195839519056734699361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2930660632482625924101714917466158768341905500187080530142306804129506998391665306914654249320708404064849 : Int) * (1239918403583644362769 : Int) * (35914082543465926357395658926514614206320923995876640499686296380671626453793802801575725285899408569014179206758288195839519056734699361 : Int) = (3633780052873291018396114279962061548331580088239974418542347241613685474206976225686552360049824788009509188122238763957206881 : Int) * 625250403110092850164679445101163224587179502282593668165940541178574284891076575171408697475935375845389912158801 * 57439519214739708012561 := rfl
  have hBridge15 : (q11EdgeS001G033082F04LogP5 * (q11EdgeS001G033082F04LogY ^ 2)) = N3.frac (3633780052873291018396114279962061548331580088239974418542347241613685474206976225686552360049824788009509188122238763957206881) (35914082543465926357395658926514614206320923995876640499686296380671626453793802801575725285899408569014179206758288195839519056734699361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (35914082543465926357395658926514614206320923995876640499686296380671626453793802801575725285899408569014179206758288195839519056734699361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (35914082543465926357395658926514614206320923995876640499686296380671626453793802801575725285899408569014179206758288195839519056734699361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3633780052873291018396114279962061548331580088239974418542347241613685474206976225686552360049824788009509188122238763957206881 : Int) * 35914082543465926357395658926514614206320923995876640499686296380671626453793802801575725285899408569014179206758288195839519056734699361 = (3633780052873291018396114279962061548331580088239974418542347241613685474206976225686552360049824788009509188122238763957206881 : Int) * 35914082543465926357395658926514614206320923995876640499686296380671626453793802801575725285899408569014179206758288195839519056734699361 := rfl
  have hBridge19 : (q11EdgeS001G033082F04LogP5 * (q11EdgeS001G033082F04LogY ^ 2)) = q11EdgeS001G033082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082F04LogY ^ 2) 5 q11EdgeS001G033082F04LogP5 q11EdgeS001G033082F04LogP6 q11EdgeS001G033082F04LogP5_exact hBridge19
def q11EdgeS001G033082F04LogPositive : QI := ⟨((2123648417077 : Rat) / 549755813888), ((265456052139 : Rat) / 68719476736)⟩
theorem q11EdgeS001G033082F04LogPositive_exact : logPos q11EdgeS001G033082F04LogArgument q11EdgeS001G033082F04LogK = q11EdgeS001G033082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G033082F04LogArgument q11EdgeS001G033082F04LogK q11EdgeS001G033082F04LogDown q11EdgeS001G033082F04LogUp q11EdgeS001G033082F04LogY q11EdgeS001G033082F04LogH0 q11EdgeS001G033082F04LogP6 q11EdgeS001G033082F04LogPositive
    q11EdgeS001G033082F04LogDown_exact q11EdgeS001G033082F04LogUp_exact q11EdgeS001G033082F04LogY_exact q11EdgeS001G033082F04LogH0_exact q11EdgeS001G033082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G033082F04LogDown = N3.frac (102226478359) (137438953472) := rfl
  have hBridge5 : q11EdgeS001G033082F04LogUp = N3.frac (817811826873) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G033082F04LogY = N3.frac (-35212475113) (239665431831) := rfl
  have hBridge7 : q11EdgeS001G033082F04LogH0 = N3.frac (11546490587339609304192078110293789562009454557541904842937836810037521810234795967098283880066185933381251557912732) (11462924057018368919685789826854659117431624208514217249708909921607195223003070544809159453725481890498815056244685) := rfl
  have hBridge8 : q11EdgeS001G033082F04LogP6 = N3.frac (3633780052873291018396114279962061548331580088239974418542347241613685474206976225686552360049824788009509188122238763957206881) (35914082543465926357395658926514614206320923995876640499686296380671626453793802801575725285899408569014179206758288195839519056734699361) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (102226478359 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 102226478358 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G033082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (239665431831 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 239665431830 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-35212475113 : Int) * 1 < (0 : Int) * 239665431831 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35212475112 rfl
  have hBridge16 : q11EdgeS001G033082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G033082F04LogY) = N3.frac (35212475113) (239665431831) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-35212475113) (239665431831))
  have hInt18 : (239665431831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (11462924057018368919685789826854659117431624208514217249708909921607195223003070544809159453725481890498815056244685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2747266644171265853435763775687428597853551555549273464054435055410268800677751246760643635961253679014968766448686983723568235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-35212475113 : Int) * (11546490587339609304192078110293789562009454557541904842937836810037521810234795967098283880066185933381251557912732 : Int) * (2747266644171265853435763775687428597853551555549273464054435055410268800677751246760643635961253679014968766448686983723568235 : Int) = (-406580512449184745503006797030472134070717088878148750736562752479501545339087461678081087951839648972017996423794553775838716 : Int) * 239665431831 * 11462924057018368919685789826854659117431624208514217249708909921607195223003070544809159453725481890498815056244685 := rfl
  have hBridge22 : (q11EdgeS001G033082F04LogY * q11EdgeS001G033082F04LogH0) = N3.frac (-406580512449184745503006797030472134070717088878148750736562752479501545339087461678081087951839648972017996423794553775838716) (2747266644171265853435763775687428597853551555549273464054435055410268800677751246760643635961253679014968766448686983723568235) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2747266644171265853435763775687428597853551555549273464054435055410268800677751246760643635961253679014968766448686983723568235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2747266644171265853435763775687428597853551555549273464054435055410268800677751246760643635961253679014968766448686983723568235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-406580512449184745503006797030472134070717088878148750736562752479501545339087461678081087951839648972017996423794553775838716 : Int) * (2747266644171265853435763775687428597853551555549273464054435055410268800677751246760643635961253679014968766448686983723568235 : Int) = (-813161024898369491006013594060944268141434177756297501473125504959003090678174923356162175903679297944035992847589107551677432 : Int) * 1 * 2747266644171265853435763775687428597853551555549273464054435055410268800677751246760643635961253679014968766448686983723568235 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G033082F04LogY * q11EdgeS001G033082F04LogH0)) = N3.frac (-813161024898369491006013594060944268141434177756297501473125504959003090678174923356162175903679297944035992847589107551677432) (2747266644171265853435763775687428597853551555549273464054435055410268800677751246760643635961253679014968766448686983723568235) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (239665431831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (35914082543465926357395658926514614206320923995876640499686296380671626453793802801575725285899408569014179206758288195839519056734699361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8607364101593940067879675437147914909490271579242705108762859842106717715857614916671303807892107689920285025549746174094228232307675511156024759991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (35212475113 : Int) * (3633780052873291018396114279962061548331580088239974418542347241613685474206976225686552360049824788009509188122238763957206881 : Int) * (8607364101593940067879675437147914909490271579242705108762859842106717715857614916671303807892107689920285025549746174094228232307675511156024759991 : Int) = (127954389677916584127679599259068006854800010529116443184679047981926097720722753757970396317025870787795343094099167677687028694204852553 : Int) * 239665431831 * 35914082543465926357395658926514614206320923995876640499686296380671626453793802801575725285899408569014179206758288195839519056734699361 := rfl
  have hBridge32 : ((-q11EdgeS001G033082F04LogY) * q11EdgeS001G033082F04LogP6) = N3.frac (127954389677916584127679599259068006854800010529116443184679047981926097720722753757970396317025870787795343094099167677687028694204852553) (8607364101593940067879675437147914909490271579242705108762859842106717715857614916671303807892107689920285025549746174094228232307675511156024759991) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (239665431831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (239665431831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (57439519214739708012561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-35212475113 : Int) * (-35212475113 : Int) * (57439519214739708012561 : Int) = (1239918403583644362769 : Int) * 239665431831 * 239665431831 := rfl
  have hBridge37 : (q11EdgeS001G033082F04LogY * q11EdgeS001G033082F04LogY) = N3.frac (1239918403583644362769) (57439519214739708012561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G033082F04LogY ^ 2) = (q11EdgeS001G033082F04LogY * q11EdgeS001G033082F04LogY) := pow_two q11EdgeS001G033082F04LogY
  have hBridge39 : (q11EdgeS001G033082F04LogY ^ 2) = N3.frac (1239918403583644362769) (57439519214739708012561) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (57439519214739708012561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (57439519214739708012561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 57439519214739708012561 - (1239918403583644362769 : Int) * 1) * (57439519214739708012561 : Int) = (56199600811156063649792 : Int) * 1 * 57439519214739708012561 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G033082F04LogY ^ 2)) = N3.frac (56199600811156063649792) (57439519214739708012561) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (8607364101593940067879675437147914909490271579242705108762859842106717715857614916671303807892107689920285025549746174094228232307675511156024759991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (57439519214739708012561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (8421561203139789236677436974731685164452289346976164516025621800160509226247780143023379216142033026541684163608674305388130289335594673208926666752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (56199600811156063649792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (127954389677916584127679599259068006854800010529116443184679047981926097720722753757970396317025870787795343094099167677687028694204852553 : Int) * 57439519214739708012561 * (8421561203139789236677436974731685164452289346976164516025621800160509226247780143023379216142033026541684163608674305388130289335594673208926666752 : Int) = (127954389677916584127679599259068006854800010529116443184679047981926097720722753757970396317025870787795343094099167677687028694204852553 : Int) * 8607364101593940067879675437147914909490271579242705108762859842106717715857614916671303807892107689920285025549746174094228232307675511156024759991 * (56199600811156063649792 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G033082F04LogY) * q11EdgeS001G033082F04LogP6) / ((1 : Rat) - (q11EdgeS001G033082F04LogY ^ 2))) = N3.frac (127954389677916584127679599259068006854800010529116443184679047981926097720722753757970396317025870787795343094099167677687028694204852553) (8421561203139789236677436974731685164452289346976164516025621800160509226247780143023379216142033026541684163608674305388130289335594673208926666752) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (8421561203139789236677436974731685164452289346976164516025621800160509226247780143023379216142033026541684163608674305388130289335594673208926666752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (4210780601569894618338718487365842582226144673488082258012810900080254613123890071511689608071016513270842081804337152694065144667797336604463333376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (127954389677916584127679599259068006854800010529116443184679047981926097720722753757970396317025870787795343094099167677687028694204852553 : Int) * (4210780601569894618338718487365842582226144673488082258012810900080254613123890071511689608071016513270842081804337152694065144667797336604463333376 : Int) = (127954389677916584127679599259068006854800010529116443184679047981926097720722753757970396317025870787795343094099167677687028694204852553 : Int) * 1 * 8421561203139789236677436974731685164452289346976164516025621800160509226247780143023379216142033026541684163608674305388130289335594673208926666752 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G033082F04LogY) * q11EdgeS001G033082F04LogP6) / ((1 : Rat) - (q11EdgeS001G033082F04LogY ^ 2)))) = N3.frac (127954389677916584127679599259068006854800010529116443184679047981926097720722753757970396317025870787795343094099167677687028694204852553) (4210780601569894618338718487365842582226144673488082258012810900080254613123890071511689608071016513270842081804337152694065144667797336604463333376) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS001G033082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS001G033082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G033082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G033082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((817811826873 : Int) * 137438953472 - (102226478359 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge71 : (q11EdgeS001G033082F04LogUp - q11EdgeS001G033082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (817811826872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (102226478359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 137438953472 * (817811826872 : Int) = (1 : Int) * 1099511627776 * (102226478359 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G033082F04LogUp - q11EdgeS001G033082F04LogDown) / q11EdgeS001G033082F04LogDown) = N3.frac (1) (817811826872) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (2747266644171265853435763775687428597853551555549273464054435055410268800677751246760643635961253679014968766448686983723568235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (4210780601569894618338718487365842582226144673488082258012810900080254613123890071511689608071016513270842081804337152694065144667797336604463333376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (231592933086344204008629516805121342022437957041844524190704599504414003721813953933142928443905908229896314499238543398173582956728853513245483335680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-813161024898369491006013594060944268141434177756297501473125504959003090678174923356162175903679297944035992847589107551677432 : Int) * 4210780601569894618338718487365842582226144673488082258012810900080254613123890071511689608071016513270842081804337152694065144667797336604463333376 - (127954389677916584127679599259068006854800010529116443184679047981926097720722753757970396317025870787795343094099167677687028694204852553 : Int) * 2747266644171265853435763775687428597853551555549273464054435055410268800677751246760643635961253679014968766448686983723568235) * (231592933086344204008629516805121342022437957041844524190704599504414003721813953933142928443905908229896314499238543398173582956728853513245483335680 : Int) = (-68548987498755844607385604699973350071113736581469985204683878544344209258307311845101569917358840196023839378322510070613693814997870820115963731631 : Int) * 2747266644171265853435763775687428597853551555549273464054435055410268800677751246760643635961253679014968766448686983723568235 * 4210780601569894618338718487365842582226144673488082258012810900080254613123890071511689608071016513270842081804337152694065144667797336604463333376 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G033082F04LogY * q11EdgeS001G033082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G033082F04LogY) * q11EdgeS001G033082F04LogP6) / ((1 : Rat) - (q11EdgeS001G033082F04LogY ^ 2))))) = N3.frac (-68548987498755844607385604699973350071113736581469985204683878544344209258307311845101569917358840196023839378322510070613693814997870820115963731631) (231592933086344204008629516805121342022437957041844524190704599504414003721813953933142928443905908229896314499238543398173582956728853513245483335680) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G033082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (231592933086344204008629516805121342022437957041844524190704599504414003721813953933142928443905908229896314499238543398173582956728853513245483335680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (22086423214563770676482154541504034235233112053093388003416500044289970752889056580843251079931822607984191369937757816140516563103566504787968000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-68548987498755844607385604699973350071113736581469985204683878544344209258307311845101569917358840196023839378322510070613693814997870820115963731631 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 231592933086344204008629516805121342022437957041844524190704599504414003721813953933142928443905908229896314499238543398173582956728853513245483335680) * (22086423214563770676482154541504034235233112053093388003416500044289970752889056580843251079931822607984191369937757816140516563103566504787968000000000000000000000 : Int) = (85317510999649954219352088859108087135913247127869596187360199956795401291262316999723380143667562279336452276025918245746664124547411675663525239508244546895058561 : Int) * 231592933086344204008629516805121342022437957041844524190704599504414003721813953933142928443905908229896314499238543398173582956728853513245483335680 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G033082F04LogY * q11EdgeS001G033082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G033082F04LogY) * q11EdgeS001G033082F04LogP6) / ((1 : Rat) - (q11EdgeS001G033082F04LogY ^ 2))))) + ((q11EdgeS001G033082F04LogK : Rat) * L2.lo)) = N3.frac (85317510999649954219352088859108087135913247127869596187360199956795401291262316999723380143667562279336452276025918245746664124547411675663525239508244546895058561) (22086423214563770676482154541504034235233112053093388003416500044289970752889056580843251079931822607984191369937757816140516563103566504787968000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (2747266644171265853435763775687428597853551555549273464054435055410268800677751246760643635961253679014968766448686983723568235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (4210780601569894618338718487365842582226144673488082258012810900080254613123890071511689608071016513270842081804337152694065144667797336604463333376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (231592933086344204008629516805121342022437957041844524190704599504414003721813953933142928443905908229896314499238543398173582956728853513245483335680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-813161024898369491006013594060944268141434177756297501473125504959003090678174923356162175903679297944035992847589107551677432 : Int) * 4210780601569894618338718487365842582226144673488082258012810900080254613123890071511689608071016513270842081804337152694065144667797336604463333376 + (127954389677916584127679599259068006854800010529116443184679047981926097720722753757970396317025870787795343094099167677687028694204852553 : Int) * 2747266644171265853435763775687428597853551555549273464054435055410268800677751246760643635961253679014968766448686983723568235) * (231592933086344204008629516805121342022437957041844524190704599504414003721813953933142928443905908229896314499238543398173582956728853513245483335680 : Int) = (-68548987484680861742814780445928594152616255827441984046481069794029513980295441095822067003982096601150993591665022330262785370452297663753429950801 : Int) * 2747266644171265853435763775687428597853551555549273464054435055410268800677751246760643635961253679014968766448686983723568235 * 4210780601569894618338718487365842582226144673488082258012810900080254613123890071511689608071016513270842081804337152694065144667797336604463333376 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G033082F04LogY * q11EdgeS001G033082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G033082F04LogY) * q11EdgeS001G033082F04LogP6) / ((1 : Rat) - (q11EdgeS001G033082F04LogY ^ 2))))) = N3.frac (-68548987484680861742814780445928594152616255827441984046481069794029513980295441095822067003982096601150993591665022330262785370452297663753429950801) (231592933086344204008629516805121342022437957041844524190704599504414003721813953933142928443905908229896314499238543398173582956728853513245483335680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (231592933086344204008629516805121342022437957041844524190704599504414003721813953933142928443905908229896314499238543398173582956728853513245483335680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (817811826872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (231592933086344204008629516805121342022437957041844524190704599504414003721813953933142928443905908229896314499238543398173582956728853513245483335680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-68548987484680861742814780445928594152616255827441984046481069794029513980295441095822067003982096601150993591665022330262785370452297663753429950801 : Int) * 817811826872 + (1 : Int) * 231592933086344204008629516805121342022437957041844524190704599504414003721813953933142928443905908229896314499238543398173582956728853513245483335680) * (231592933086344204008629516805121342022437957041844524190704599504414003721813953933142928443905908229896314499238543398173582956728853513245483335680 : Int) = (-68548987484397675653452206305206318920935640169535196692996252429757327657253607839146544982230252032598254853876326993950179626678691026783443329361 : Int) * 231592933086344204008629516805121342022437957041844524190704599504414003721813953933142928443905908229896314499238543398173582956728853513245483335680 * 817811826872 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G033082F04LogY * q11EdgeS001G033082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G033082F04LogY) * q11EdgeS001G033082F04LogP6) / ((1 : Rat) - (q11EdgeS001G033082F04LogY ^ 2))))) + ((q11EdgeS001G033082F04LogUp - q11EdgeS001G033082F04LogDown) / q11EdgeS001G033082F04LogDown)) = N3.frac (-68548987484397675653452206305206318920935640169535196692996252429757327657253607839146544982230252032598254853876326993950179626678691026783443329361) (231592933086344204008629516805121342022437957041844524190704599504414003721813953933142928443905908229896314499238543398173582956728853513245483335680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G033082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (231592933086344204008629516805121342022437957041844524190704599504414003721813953933142928443905908229896314499238543398173582956728853513245483335680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (22086423214563770676482154541504034235233112053093388003416500044289970752889056580843251079931822607984191369937757816140516563103566504787968000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-68548987484397675653452206305206318920935640169535196692996252429757327657253607839146544982230252032598254853876326993950179626678691026783443329361 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 231592933086344204008629516805121342022437957041844524190704599504414003721813953933142928443905908229896314499238543398173582956728853513245483335680) * (22086423214563770676482154541504034235233112053093388003416500044289970752889056580843251079931822607984191369937757816140516563103566504787968000000000000000000000 : Int) = (85317511001019255915683394934517508710909229632978001926555284896450509623533695669746488526603989575691169730469813445144980705826652384369576293510088296998005119 : Int) * 231592933086344204008629516805121342022437957041844524190704599504414003721813953933142928443905908229896314499238543398173582956728853513245483335680 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G033082F04LogY * q11EdgeS001G033082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G033082F04LogY) * q11EdgeS001G033082F04LogP6) / ((1 : Rat) - (q11EdgeS001G033082F04LogY ^ 2))))) + ((q11EdgeS001G033082F04LogUp - q11EdgeS001G033082F04LogDown) / q11EdgeS001G033082F04LogDown)) + ((q11EdgeS001G033082F04LogK : Rat) * L2.hi)) = N3.frac (85317511001019255915683394934517508710909229632978001926555284896450509623533695669746488526603989575691169730469813445144980705826652384369576293510088296998005119) (22086423214563770676482154541504034235233112053093388003416500044289970752889056580843251079931822607984191369937757816140516563103566504787968000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (22086423214563770676482154541504034235233112053093388003416500044289970752889056580843251079931822607984191369937757816140516563103566504787968000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4247296834154 : Int) * 22086423214563770676482154541504034235233112053093388003416500044289970752889056580843251079931822607984191369937757816140516563103566504787968000000000000000000000 ≤ (85317510999649954219352088859108087135913247127869596187360199956795401291262316999723380143667562279336452276025918245746664124547411675663525239508244546895058561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19791069556180655736669605408790750588970489603353356933162982828020585167850167977386375312699641969870410223228258823087830184058831531511155528861405055954190336 rfl
  have hInt115 : (85317510999649954219352088859108087135913247127869596187360199956795401291262316999723380143667562279336452276025918245746664124547411675663525239508244546895058561 : Int) * 1099511627776 < ((4247296834154 : Int)+1) * 22086423214563770676482154541504034235233112053093388003416500044289970752889056580843251079931822607984191369937757816140516563103566504787968000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2295353658383114939812549132713283646262622449740031070253517216269385585038888603456875767232180638113781146709498993052686379044734973276812471138594944045809663 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G033082F04LogY * q11EdgeS001G033082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G033082F04LogY) * q11EdgeS001G033082F04LogP6) / ((1 : Rat) - (q11EdgeS001G033082F04LogY ^ 2))))) + ((q11EdgeS001G033082F04LogK : Rat) * L2.lo))) = N3.frac (4247296834154) 1099511627776 := root129_rdn_cert (4247296834154 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (22086423214563770676482154541504034235233112053093388003416500044289970752889056580843251079931822607984191369937757816140516563103566504787968000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4247296834224 : Int)-1) * 22086423214563770676482154541504034235233112053093388003416500044289970752889056580843251079931822607984191369937757816140516563103566504787968000000000000000000000 < (85317511001019255915683394934517508710909229632978001926555284896450509623533695669746488526603989575691169730469813445144980705826652384369576293510088296998005119 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1391004800952869420892263615458773210047187582557950716195374221336836071299137556904370138258021451127541253918129585901547356626791787669064109764342616470585343 rfl
  have hInt119 : (85317511001019255915683394934517508710909229632978001926555284896450509623533695669746488526603989575691169730469813445144980705826652384369576293510088296998005119 : Int) * 1099511627776 ≤ (4247296834224 : Int) * 22086423214563770676482154541504034235233112053093388003416500044289970752889056580843251079931822607984191369937757816140516563103566504787968000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20695418413610901255589890926045261025185924470535437287221125822953134681589919023938880941673801156856650116019628230238969206476774717118903890235657383529414656 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G033082F04LogY * q11EdgeS001G033082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G033082F04LogY) * q11EdgeS001G033082F04LogP6) / ((1 : Rat) - (q11EdgeS001G033082F04LogY ^ 2))))) + ((q11EdgeS001G033082F04LogUp - q11EdgeS001G033082F04LogDown) / q11EdgeS001G033082F04LogDown)) + ((q11EdgeS001G033082F04LogK : Rat) * L2.hi))) = N3.frac (4247296834224) 1099511627776 := root129_rup_cert (4247296834224 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G033082F04LogPositive.lo = N3.frac (2123648417077) (549755813888) := rfl
  have hBridge122 : q11EdgeS001G033082F04LogPositive.hi = N3.frac (265456052139) (68719476736) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4247296834154 : Int) * 549755813888 = (2123648417077 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G033082F04LogY * q11EdgeS001G033082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G033082F04LogY) * q11EdgeS001G033082F04LogP6) / ((1 : Rat) - (q11EdgeS001G033082F04LogY ^ 2))))) + ((q11EdgeS001G033082F04LogK : Rat) * L2.lo))) = q11EdgeS001G033082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4247296834224 : Int) * 68719476736 = (265456052139 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G033082F04LogY * q11EdgeS001G033082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G033082F04LogY) * q11EdgeS001G033082F04LogP6) / ((1 : Rat) - (q11EdgeS001G033082F04LogY ^ 2))))) + ((q11EdgeS001G033082F04LogUp - q11EdgeS001G033082F04LogDown) / q11EdgeS001G033082F04LogDown)) + ((q11EdgeS001G033082F04LogK : Rat) * L2.hi))) = q11EdgeS001G033082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G033082F04LogValue : QI := ⟨((2123648417077 : Rat) / 549755813888), ((265456052139 : Rat) / 68719476736)⟩
theorem q11EdgeS001G033082F04LogValue_exact : logI q11EdgeS001G033082F04LogArgument = q11EdgeS001G033082F04LogValue := by
  refine q11LogI082_exact q11EdgeS001G033082F04LogArgument q11EdgeS001G033082F04LogK q11EdgeS001G033082F04LogPositive q11EdgeS001G033082F04LogValue q11EdgeS001G033082F04LogK_exact q11EdgeS001G033082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G033082F04LogArgument = N3.frac (1197665077074417714941451567596157215658067241) (25159491064179920738934272409712206025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25159491064179920738934272409712206025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25159491064179920738934272409712206024999999 rfl
  have hInt7 : (0 : Int) * 25159491064179920738934272409712206025000000 < (1197665077074417714941451567596157215658067241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1197665077074417714941451567596157215658067240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G033082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G033082F04LogPositive.lo = N3.frac (2123648417077) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G033082F04LogPositive.hi = N3.frac (265456052139) (68719476736) := rfl
  have hBridge11 : q11EdgeS001G033082F04LogValue.lo = N3.frac (2123648417077) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G033082F04LogValue.hi = N3.frac (265456052139) (68719476736) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2123648417077 : Int) * 549755813888 = (2123648417077 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G033082F04LogPositive.lo = q11EdgeS001G033082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (265456052139 : Int) * 68719476736 = (265456052139 : Int) * 68719476736 := rfl
  have hBridge20 : q11EdgeS001G033082F04LogPositive.hi = q11EdgeS001G033082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G033082F04AtanMagnitude : Rat := ((34601265127041437610829 : Rat) / 646164594050000000000)
def q11EdgeS001G033082F04AtanReduced : Rat := ((646164594050000000000 : Rat) / 34601265127041437610829)
def q11EdgeS001G033082F04AtanRatio : Rat := ((646164594050000000000 : Rat) / 34601265127041437610829)
def q11EdgeS001G033082F04AtanDown : Rat := ((2566616719 : Rat) / 137438953472)
def q11EdgeS001G033082F04AtanUp : Rat := ((20532933753 : Rat) / 1099511627776)
def q11EdgeS001G033082F04AtanIndex : Nat := 0
theorem q11EdgeS001G033082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G033082F04AtanArgument = q11EdgeS001G033082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS001G033082F04AtanArgument = N3.frac (34601265127041437610829) (646164594050000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (646164594050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 646164594049999999999 rfl
  have hInt5 : (0 : Int) * 646164594050000000000 ≤ (34601265127041437610829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34601265127041437610829 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G033082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G033082F04AtanMagnitude = N3.frac (34601265127041437610829) (646164594050000000000) := rfl
  have hInt8 : (646164594050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (646164594050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (34601265127041437610829 : Int) * 646164594050000000000 = (34601265127041437610829 : Int) * 646164594050000000000 := rfl
  have hBridge11 : q11EdgeS001G033082F04AtanArgument = q11EdgeS001G033082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G033082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS001G033082F04AtanMagnitude = q11EdgeS001G033082F04AtanReduced := by
  have hBridge1 : q11EdgeS001G033082F04AtanMagnitude = N3.frac (34601265127041437610829) (646164594050000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (646164594050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 646164594049999999999 rfl
  have hInt5 : (1 : Int) * 646164594050000000000 < (34601265127041437610829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33955100532991437610828 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G033082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (646164594050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34601265127041437610829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (34601265127041437610829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 646164594050000000000 * (34601265127041437610829 : Int) = (646164594050000000000 : Int) * 1 * (34601265127041437610829 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G033082F04AtanMagnitude) = N3.frac (646164594050000000000) (34601265127041437610829) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G033082F04AtanReduced = N3.frac (646164594050000000000) (34601265127041437610829) := rfl
  have hInt14 : (34601265127041437610829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (34601265127041437610829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (646164594050000000000 : Int) * 34601265127041437610829 = (646164594050000000000 : Int) * 34601265127041437610829 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G033082F04AtanMagnitude) = q11EdgeS001G033082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G033082F04AtanIndex_exact : atIdx q11EdgeS001G033082F04AtanReduced = q11EdgeS001G033082F04AtanIndex := by
  have hBridge1 : q11EdgeS001G033082F04AtanReduced = N3.frac (646164594050000000000) (34601265127041437610829) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (34601265127041437610829 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34601265127041437610828 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (646164594050000000000 : Int) * 8 < (1 : Int) * 34601265127041437610829 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29431948374641437610828 rfl
  have hBridge13 : q11EdgeS001G033082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G033082F04AtanIndex]
theorem q11EdgeS001G033082F04AtanRatio_exact : (q11EdgeS001G033082F04AtanReduced - (q11EdgeS001G033082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS001G033082F04AtanReduced * ((q11EdgeS001G033082F04AtanIndex : Rat) / 4)) = q11EdgeS001G033082F04AtanRatio := by
  have hBridge1 : q11EdgeS001G033082F04AtanReduced = N3.frac (646164594050000000000) (34601265127041437610829) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G033082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G033082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G033082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G033082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (34601265127041437610829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34601265127041437610829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((646164594050000000000 : Int) * 1 - (0 : Int) * 34601265127041437610829) * (34601265127041437610829 : Int) = (646164594050000000000 : Int) * 34601265127041437610829 * 1 := rfl
  have hBridge16 : (q11EdgeS001G033082F04AtanReduced - ((q11EdgeS001G033082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (646164594050000000000) (34601265127041437610829) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (34601265127041437610829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (646164594050000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 34601265127041437610829 * 1 := rfl
  have hBridge22 : (q11EdgeS001G033082F04AtanReduced * ((q11EdgeS001G033082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G033082F04AtanReduced * ((q11EdgeS001G033082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (34601265127041437610829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34601265127041437610829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (646164594050000000000 : Int) * 1 * (34601265127041437610829 : Int) = (646164594050000000000 : Int) * 34601265127041437610829 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G033082F04AtanReduced - ((q11EdgeS001G033082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G033082F04AtanReduced * ((q11EdgeS001G033082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (646164594050000000000) (34601265127041437610829) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G033082F04AtanRatio = N3.frac (646164594050000000000) (34601265127041437610829) := rfl
  have hInt35 : (34601265127041437610829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (34601265127041437610829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (646164594050000000000 : Int) * 34601265127041437610829 = (646164594050000000000 : Int) * 34601265127041437610829 := rfl
  have hBridge38 : ((q11EdgeS001G033082F04AtanReduced - ((q11EdgeS001G033082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G033082F04AtanReduced * ((q11EdgeS001G033082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G033082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G033082F04AtanDown_exact : rdn q11EdgeS001G033082F04AtanRatio = q11EdgeS001G033082F04AtanDown := by
  have hBridge1 : q11EdgeS001G033082F04AtanRatio = N3.frac (646164594050000000000) (34601265127041437610829) := rfl
  have hInt2 : 0 < (34601265127041437610829 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (20532933752 : Int) * 34601265127041437610829 ≤ (646164594050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26204042110806985199592 rfl
  have hInt4 : (646164594050000000000 : Int) * 1099511627776 < ((20532933752 : Int)+1) * 34601265127041437610829 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8397223016234452411236 rfl
  have hBridge5 : (rdn q11EdgeS001G033082F04AtanRatio) = N3.frac (20532933752) 1099511627776 := root129_rdn_cert (20532933752 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G033082F04AtanDown = N3.frac (2566616719) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (20532933752 : Int) * 137438953472 = (2566616719 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G033082F04AtanRatio) = q11EdgeS001G033082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G033082F04AtanUp_exact : rup q11EdgeS001G033082F04AtanRatio = q11EdgeS001G033082F04AtanUp := by
  have hBridge1 : q11EdgeS001G033082F04AtanRatio = N3.frac (646164594050000000000) (34601265127041437610829) := rfl
  have hInt2 : 0 < (34601265127041437610829 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((20532933753 : Int)-1) * 34601265127041437610829 < (646164594050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26204042110806985199591 rfl
  have hInt4 : (646164594050000000000 : Int) * 1099511627776 ≤ (20532933753 : Int) * 34601265127041437610829 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8397223016234452411237 rfl
  have hBridge5 : (rup q11EdgeS001G033082F04AtanRatio) = N3.frac (20532933753) 1099511627776 := root129_rup_cert (20532933753 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G033082F04AtanUp = N3.frac (20532933753) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (20532933753 : Int) * 1099511627776 = (20532933753 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G033082F04AtanRatio) = q11EdgeS001G033082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G033082F04AtanH0 : Rat := ((8332036367770684083963504906371856880600788054632955084994806201044302087997200660857440862997516765687181757452197 : Rat) / (3465 * 2 ^ 370))
def q11EdgeS001G033082F04AtanH1 : Rat := ((147017773138397638146351855867981274038057925808314331355535830722009635139100674718622948283 : Rat) / (3465 * 2 ^ 296))
def q11EdgeS001G033082F04AtanH2 : Rat := ((4669647575028892225683619352302924734893070674361523310320569633819877 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS001G033082F04AtanH3 : Rat := ((35314801651809435013685147571946521521088341119 : Rat) / (693 * 2 ^ 148))
def q11EdgeS001G033082F04AtanH4 : Rat := ((207724837553824136477975 : Rat) / (99 * 2 ^ 74))
def q11EdgeS001G033082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G033082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G033082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G033082F04AtanP1 : Rat := ((6587521382250324961 : Rat) / (1 * 2 ^ 74))
def q11EdgeS001G033082F04AtanP2 : Rat := ((43395437961605231990134294790099651521 : Rat) / (1 * 2 ^ 148))
def q11EdgeS001G033082F04AtanP3 : Rat := ((285868375464191922093396829176598976033430520475107915681 : Rat) / (1 * 2 ^ 222))
def q11EdgeS001G033082F04AtanP4 : Rat := ((1883164035879528452081137013006391808280684901229370623040181681605637613441 : Rat) / (1 * 2 ^ 296))
def q11EdgeS001G033082F04AtanP5 : Rat := ((12405383352641211817999998032516819131335137966611618990633389726008933051166883748426751400801 : Rat) / (1 * 2 ^ 370))
def q11EdgeS001G033082F04AtanP6 : Rat := ((81720728090536206129406040110496065907786737043869564479856385369200130646029333594754494892391499782744205693761 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS001G033082F04AtanH6_exact : hsum (-q11EdgeS001G033082F04AtanDown ^ 2) 6 0 = q11EdgeS001G033082F04AtanH6 := by
  have hBridge1 : q11EdgeS001G033082F04AtanDown = N3.frac (2566616719) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2566616719 : Int) * (2566616719 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (6587521382250324961 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G033082F04AtanDown * q11EdgeS001G033082F04AtanDown) = N3.frac (6587521382250324961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082F04AtanDown ^ 2) = (q11EdgeS001G033082F04AtanDown * q11EdgeS001G033082F04AtanDown) := pow_two q11EdgeS001G033082F04AtanDown
  have hBridge8 : (q11EdgeS001G033082F04AtanDown ^ 2) = N3.frac (6587521382250324961) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G033082F04AtanDown ^ 2)) = N3.frac (-6587521382250324961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6587521382250324961) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G033082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G033082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G033082F04AtanH5_exact : hsum (-q11EdgeS001G033082F04AtanDown ^ 2) 5 1 = q11EdgeS001G033082F04AtanH5 := by
  have hBridge1 : q11EdgeS001G033082F04AtanDown = N3.frac (2566616719) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2566616719 : Int) * (2566616719 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (6587521382250324961 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G033082F04AtanDown * q11EdgeS001G033082F04AtanDown) = N3.frac (6587521382250324961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082F04AtanDown ^ 2) = (q11EdgeS001G033082F04AtanDown * q11EdgeS001G033082F04AtanDown) := pow_two q11EdgeS001G033082F04AtanDown
  have hBridge8 : (q11EdgeS001G033082F04AtanDown ^ 2) = N3.frac (6587521382250324961) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G033082F04AtanDown ^ 2)) = N3.frac (-6587521382250324961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6587521382250324961) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G033082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G033082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-6587521382250324961 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G033082F04AtanDown ^ 2)) * q11EdgeS001G033082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G033082F04AtanDown ^ 2)) * q11EdgeS001G033082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G033082F04AtanDown ^ 2)) * q11EdgeS001G033082F04AtanH6)) = q11EdgeS001G033082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G033082F04AtanDown ^ 2) 5 0 q11EdgeS001G033082F04AtanH6 q11EdgeS001G033082F04AtanH5 q11EdgeS001G033082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_3509141bdc22d489 : q11EdgeS001G033082F04AtanH4 = N3.frac (207724837553824136477975) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS001G033082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082F04AtanH4_exact : hsum (-q11EdgeS001G033082F04AtanDown ^ 2) 4 2 = q11EdgeS001G033082F04AtanH4 := by
  have hBridge1 : q11EdgeS001G033082F04AtanDown = N3.frac (2566616719) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2566616719 : Int) * (2566616719 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (6587521382250324961 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G033082F04AtanDown * q11EdgeS001G033082F04AtanDown) = N3.frac (6587521382250324961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082F04AtanDown ^ 2) = (q11EdgeS001G033082F04AtanDown * q11EdgeS001G033082F04AtanDown) := pow_two q11EdgeS001G033082F04AtanDown
  have hBridge8 : (q11EdgeS001G033082F04AtanDown ^ 2) = N3.frac (6587521382250324961) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G033082F04AtanDown ^ 2)) = N3.frac (-6587521382250324961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6587521382250324961) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G033082F04AtanH4 = N3.frac (207724837553824136477975) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_3509141bdc22d489
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G033082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-6587521382250324961 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-6587521382250324961 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G033082F04AtanDown ^ 2)) * q11EdgeS001G033082F04AtanH5) = N3.frac (-6587521382250324961) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-6587521382250324961 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207724837553824136477975 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G033082F04AtanDown ^ 2)) * q11EdgeS001G033082F04AtanH5)) = N3.frac (207724837553824136477975) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207724837553824136477975 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207724837553824136477975 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G033082F04AtanDown ^ 2)) * q11EdgeS001G033082F04AtanH5)) = q11EdgeS001G033082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G033082F04AtanDown ^ 2) 4 1 q11EdgeS001G033082F04AtanH5 q11EdgeS001G033082F04AtanH4 q11EdgeS001G033082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_05e84c95b3fe379d : q11EdgeS001G033082F04AtanH3 = N3.frac (35314801651809435013685147571946521521088341119) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS001G033082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082F04AtanH3_exact : hsum (-q11EdgeS001G033082F04AtanDown ^ 2) 3 3 = q11EdgeS001G033082F04AtanH3 := by
  have hBridge1 : q11EdgeS001G033082F04AtanDown = N3.frac (2566616719) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2566616719 : Int) * (2566616719 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (6587521382250324961 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G033082F04AtanDown * q11EdgeS001G033082F04AtanDown) = N3.frac (6587521382250324961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082F04AtanDown ^ 2) = (q11EdgeS001G033082F04AtanDown * q11EdgeS001G033082F04AtanDown) := pow_two q11EdgeS001G033082F04AtanDown
  have hBridge8 : (q11EdgeS001G033082F04AtanDown ^ 2) = N3.frac (6587521382250324961) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G033082F04AtanDown ^ 2)) = N3.frac (-6587521382250324961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6587521382250324961) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G033082F04AtanH3 = N3.frac (35314801651809435013685147571946521521088341119) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_05e84c95b3fe379d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G033082F04AtanH4 = N3.frac (207724837553824136477975) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_3509141bdc22d489
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-6587521382250324961 : Int) * (207724837553824136477975 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-1368391809010291786775738846926157769233975 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G033082F04AtanDown ^ 2)) * q11EdgeS001G033082F04AtanH4) = N3.frac (-1368391809010291786775738846926157769233975) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-1368391809010291786775738846926157769233975 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35314801651809435013685147571946521521088341119 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G033082F04AtanDown ^ 2)) * q11EdgeS001G033082F04AtanH4)) = N3.frac (35314801651809435013685147571946521521088341119) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35314801651809435013685147571946521521088341119 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35314801651809435013685147571946521521088341119 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G033082F04AtanDown ^ 2)) * q11EdgeS001G033082F04AtanH4)) = q11EdgeS001G033082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G033082F04AtanDown ^ 2) 3 2 q11EdgeS001G033082F04AtanH4 q11EdgeS001G033082F04AtanH3 q11EdgeS001G033082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_741d083e2f80d26d : q11EdgeS001G033082F04AtanH2 = N3.frac (4669647575028892225683619352302924734893070674361523310320569633819877) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS001G033082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082F04AtanH2_exact : hsum (-q11EdgeS001G033082F04AtanDown ^ 2) 2 4 = q11EdgeS001G033082F04AtanH2 := by
  have hBridge1 : q11EdgeS001G033082F04AtanDown = N3.frac (2566616719) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2566616719 : Int) * (2566616719 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (6587521382250324961 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G033082F04AtanDown * q11EdgeS001G033082F04AtanDown) = N3.frac (6587521382250324961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082F04AtanDown ^ 2) = (q11EdgeS001G033082F04AtanDown * q11EdgeS001G033082F04AtanDown) := pow_two q11EdgeS001G033082F04AtanDown
  have hBridge8 : (q11EdgeS001G033082F04AtanDown ^ 2) = N3.frac (6587521382250324961) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G033082F04AtanDown ^ 2)) = N3.frac (-6587521382250324961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6587521382250324961) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G033082F04AtanH2 = N3.frac (4669647575028892225683619352302924734893070674361523310320569633819877) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_741d083e2f80d26d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G033082F04AtanH3 = N3.frac (35314801651809435013685147571946521521088341119) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_05e84c95b3fe379d
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-6587521382250324961 : Int) * (35314801651809435013685147571946521521088341119 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-232637010991223748488202304645255862912919368726174406126168371359 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G033082F04AtanDown ^ 2)) * q11EdgeS001G033082F04AtanH3) = N3.frac (-232637010991223748488202304645255862912919368726174406126168371359) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-232637010991223748488202304645255862912919368726174406126168371359 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4669647575028892225683619352302924734893070674361523310320569633819877 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G033082F04AtanDown ^ 2)) * q11EdgeS001G033082F04AtanH3)) = N3.frac (4669647575028892225683619352302924734893070674361523310320569633819877) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4669647575028892225683619352302924734893070674361523310320569633819877 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4669647575028892225683619352302924734893070674361523310320569633819877 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G033082F04AtanDown ^ 2)) * q11EdgeS001G033082F04AtanH3)) = q11EdgeS001G033082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G033082F04AtanDown ^ 2) 2 3 q11EdgeS001G033082F04AtanH3 q11EdgeS001G033082F04AtanH2 q11EdgeS001G033082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_abcb00d0d6d660d5 : q11EdgeS001G033082F04AtanH1 = N3.frac (147017773138397638146351855867981274038057925808314331355535830722009635139100674718622948283) (((3465 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS001G033082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082F04AtanH1_exact : hsum (-q11EdgeS001G033082F04AtanDown ^ 2) 1 5 = q11EdgeS001G033082F04AtanH1 := by
  have hBridge1 : q11EdgeS001G033082F04AtanDown = N3.frac (2566616719) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2566616719 : Int) * (2566616719 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (6587521382250324961 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G033082F04AtanDown * q11EdgeS001G033082F04AtanDown) = N3.frac (6587521382250324961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082F04AtanDown ^ 2) = (q11EdgeS001G033082F04AtanDown * q11EdgeS001G033082F04AtanDown) := pow_two q11EdgeS001G033082F04AtanDown
  have hBridge8 : (q11EdgeS001G033082F04AtanDown ^ 2) = N3.frac (6587521382250324961) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G033082F04AtanDown ^ 2)) = N3.frac (-6587521382250324961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6587521382250324961) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G033082F04AtanH1 = N3.frac (147017773138397638146351855867981274038057925808314331355535830722009635139100674718622948283) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_abcb00d0d6d660d5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G033082F04AtanH2 = N3.frac (4669647575028892225683619352302924734893070674361523310320569633819877) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_741d083e2f80d26d
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-6587521382250324961 : Int) * (4669647575028892225683619352302924734893070674361523310320569633819877 : Int) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (-30761403248076206151567264070711962844948859445441737260557965759764937565193758991049797 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G033082F04AtanDown ^ 2)) * q11EdgeS001G033082F04AtanH2) = N3.frac (-30761403248076206151567264070711962844948859445441737260557965759764937565193758991049797) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) + (-30761403248076206151567264070711962844948859445441737260557965759764937565193758991049797 : Int) * 3) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (147017773138397638146351855867981274038057925808314331355535830722009635139100674718622948283 : Int) * 3 * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G033082F04AtanDown ^ 2)) * q11EdgeS001G033082F04AtanH2)) = N3.frac (147017773138397638146351855867981274038057925808314331355535830722009635139100674718622948283) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (147017773138397638146351855867981274038057925808314331355535830722009635139100674718622948283 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) = (147017773138397638146351855867981274038057925808314331355535830722009635139100674718622948283 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G033082F04AtanDown ^ 2)) * q11EdgeS001G033082F04AtanH2)) = q11EdgeS001G033082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G033082F04AtanDown ^ 2) 1 4 q11EdgeS001G033082F04AtanH2 q11EdgeS001G033082F04AtanH1 q11EdgeS001G033082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_86333a38672e6bbc : q11EdgeS001G033082F04AtanH0 = N3.frac (8332036367770684083963504906371856880600788054632955084994806201044302087997200660857440862997516765687181757452197) (((3465 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS001G033082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082F04AtanH0_exact : hsum (-q11EdgeS001G033082F04AtanDown ^ 2) 0 6 = q11EdgeS001G033082F04AtanH0 := by
  have hBridge1 : q11EdgeS001G033082F04AtanDown = N3.frac (2566616719) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2566616719 : Int) * (2566616719 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (6587521382250324961 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G033082F04AtanDown * q11EdgeS001G033082F04AtanDown) = N3.frac (6587521382250324961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082F04AtanDown ^ 2) = (q11EdgeS001G033082F04AtanDown * q11EdgeS001G033082F04AtanDown) := pow_two q11EdgeS001G033082F04AtanDown
  have hBridge8 : (q11EdgeS001G033082F04AtanDown ^ 2) = N3.frac (6587521382250324961) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G033082F04AtanDown ^ 2)) = N3.frac (-6587521382250324961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6587521382250324961) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G033082F04AtanH0 = N3.frac (8332036367770684083963504906371856880600788054632955084994806201044302087997200660857440862997516765687181757452197) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_86333a38672e6bbc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G033082F04AtanH1 = N3.frac (147017773138397638146351855867981274038057925808314331355535830722009635139100674718622948283) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_abcb00d0d6d660d5
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-6587521382250324961 : Int) * (147017773138397638146351855867981274038057925808314331355535830722009635139100674718622948283 : Int) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (-968482724120021904834567932197186452513738101589147453975332507420686553448433902717375111384155662608646991963 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G033082F04AtanDown ^ 2)) * q11EdgeS001G033082F04AtanH1) = N3.frac (-968482724120021904834567932197186452513738101589147453975332507420686553448433902717375111384155662608646991963) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) + (-968482724120021904834567932197186452513738101589147453975332507420686553448433902717375111384155662608646991963 : Int) * 1) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (8332036367770684083963504906371856880600788054632955084994806201044302087997200660857440862997516765687181757452197 : Int) * 1 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G033082F04AtanDown ^ 2)) * q11EdgeS001G033082F04AtanH1)) = N3.frac (8332036367770684083963504906371856880600788054632955084994806201044302087997200660857440862997516765687181757452197) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8332036367770684083963504906371856880600788054632955084994806201044302087997200660857440862997516765687181757452197 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) = (8332036367770684083963504906371856880600788054632955084994806201044302087997200660857440862997516765687181757452197 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G033082F04AtanDown ^ 2)) * q11EdgeS001G033082F04AtanH1)) = q11EdgeS001G033082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G033082F04AtanDown ^ 2) 0 5 q11EdgeS001G033082F04AtanH1 q11EdgeS001G033082F04AtanH0 q11EdgeS001G033082F04AtanH1_exact hBridge33
theorem q11EdgeS001G033082F04AtanP0_exact : (q11EdgeS001G033082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G033082F04AtanP0 := by
  have hBridge1 : q11EdgeS001G033082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G033082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_463536b696b35cc3 : q11EdgeS001G033082F04AtanP1 = N3.frac (6587521382250324961) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS001G033082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082F04AtanP1_exact : (q11EdgeS001G033082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G033082F04AtanP1 := by
  have hBridge1 : q11EdgeS001G033082F04AtanP1 = N3.frac (6587521382250324961) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_463536b696b35cc3
  have hBridge2 : q11EdgeS001G033082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G033082F04AtanDown = N3.frac (2566616719) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2566616719 : Int) * (2566616719 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (6587521382250324961 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G033082F04AtanDown * q11EdgeS001G033082F04AtanDown) = N3.frac (6587521382250324961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082F04AtanDown ^ 2) = (q11EdgeS001G033082F04AtanDown * q11EdgeS001G033082F04AtanDown) := pow_two q11EdgeS001G033082F04AtanDown
  have hBridge10 : (q11EdgeS001G033082F04AtanDown ^ 2) = N3.frac (6587521382250324961) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (6587521382250324961 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (6587521382250324961 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G033082F04AtanP0 * (q11EdgeS001G033082F04AtanDown ^ 2)) = N3.frac (6587521382250324961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6587521382250324961 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (6587521382250324961 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G033082F04AtanP0 * (q11EdgeS001G033082F04AtanDown ^ 2)) = q11EdgeS001G033082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082F04AtanDown ^ 2) 0 q11EdgeS001G033082F04AtanP0 q11EdgeS001G033082F04AtanP1 q11EdgeS001G033082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_0256e733f4a6564b : q11EdgeS001G033082F04AtanP2 = N3.frac (43395437961605231990134294790099651521) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS001G033082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082F04AtanP2_exact : (q11EdgeS001G033082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G033082F04AtanP2 := by
  have hBridge1 : q11EdgeS001G033082F04AtanP2 = N3.frac (43395437961605231990134294790099651521) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_0256e733f4a6564b
  have hBridge2 : q11EdgeS001G033082F04AtanP1 = N3.frac (6587521382250324961) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_463536b696b35cc3
  have hBridge3 : q11EdgeS001G033082F04AtanDown = N3.frac (2566616719) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2566616719 : Int) * (2566616719 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (6587521382250324961 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G033082F04AtanDown * q11EdgeS001G033082F04AtanDown) = N3.frac (6587521382250324961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082F04AtanDown ^ 2) = (q11EdgeS001G033082F04AtanDown * q11EdgeS001G033082F04AtanDown) := pow_two q11EdgeS001G033082F04AtanDown
  have hBridge10 : (q11EdgeS001G033082F04AtanDown ^ 2) = N3.frac (6587521382250324961) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6587521382250324961 : Int) * (6587521382250324961 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (43395437961605231990134294790099651521 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G033082F04AtanP1 * (q11EdgeS001G033082F04AtanDown ^ 2)) = N3.frac (43395437961605231990134294790099651521) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (43395437961605231990134294790099651521 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (43395437961605231990134294790099651521 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G033082F04AtanP1 * (q11EdgeS001G033082F04AtanDown ^ 2)) = q11EdgeS001G033082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082F04AtanDown ^ 2) 1 q11EdgeS001G033082F04AtanP1 q11EdgeS001G033082F04AtanP2 q11EdgeS001G033082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_4af4e689b45e2e50 : q11EdgeS001G033082F04AtanP3 = N3.frac (285868375464191922093396829176598976033430520475107915681) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS001G033082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082F04AtanP3_exact : (q11EdgeS001G033082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G033082F04AtanP3 := by
  have hBridge1 : q11EdgeS001G033082F04AtanP3 = N3.frac (285868375464191922093396829176598976033430520475107915681) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_4af4e689b45e2e50
  have hBridge2 : q11EdgeS001G033082F04AtanP2 = N3.frac (43395437961605231990134294790099651521) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_0256e733f4a6564b
  have hBridge3 : q11EdgeS001G033082F04AtanDown = N3.frac (2566616719) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2566616719 : Int) * (2566616719 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (6587521382250324961 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G033082F04AtanDown * q11EdgeS001G033082F04AtanDown) = N3.frac (6587521382250324961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082F04AtanDown ^ 2) = (q11EdgeS001G033082F04AtanDown * q11EdgeS001G033082F04AtanDown) := pow_two q11EdgeS001G033082F04AtanDown
  have hBridge10 : (q11EdgeS001G033082F04AtanDown ^ 2) = N3.frac (6587521382250324961) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (43395437961605231990134294790099651521 : Int) * (6587521382250324961 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (285868375464191922093396829176598976033430520475107915681 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G033082F04AtanP2 * (q11EdgeS001G033082F04AtanDown ^ 2)) = N3.frac (285868375464191922093396829176598976033430520475107915681) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (285868375464191922093396829176598976033430520475107915681 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (285868375464191922093396829176598976033430520475107915681 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G033082F04AtanP2 * (q11EdgeS001G033082F04AtanDown ^ 2)) = q11EdgeS001G033082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082F04AtanDown ^ 2) 2 q11EdgeS001G033082F04AtanP2 q11EdgeS001G033082F04AtanP3 q11EdgeS001G033082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d4c575714b1e26ab : q11EdgeS001G033082F04AtanP4 = N3.frac (1883164035879528452081137013006391808280684901229370623040181681605637613441) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS001G033082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082F04AtanP4_exact : (q11EdgeS001G033082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G033082F04AtanP4 := by
  have hBridge1 : q11EdgeS001G033082F04AtanP4 = N3.frac (1883164035879528452081137013006391808280684901229370623040181681605637613441) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_d4c575714b1e26ab
  have hBridge2 : q11EdgeS001G033082F04AtanP3 = N3.frac (285868375464191922093396829176598976033430520475107915681) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_4af4e689b45e2e50
  have hBridge3 : q11EdgeS001G033082F04AtanDown = N3.frac (2566616719) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2566616719 : Int) * (2566616719 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (6587521382250324961 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G033082F04AtanDown * q11EdgeS001G033082F04AtanDown) = N3.frac (6587521382250324961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082F04AtanDown ^ 2) = (q11EdgeS001G033082F04AtanDown * q11EdgeS001G033082F04AtanDown) := pow_two q11EdgeS001G033082F04AtanDown
  have hBridge10 : (q11EdgeS001G033082F04AtanDown ^ 2) = N3.frac (6587521382250324961) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (285868375464191922093396829176598976033430520475107915681 : Int) * (6587521382250324961 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (1883164035879528452081137013006391808280684901229370623040181681605637613441 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G033082F04AtanP3 * (q11EdgeS001G033082F04AtanDown ^ 2)) = N3.frac (1883164035879528452081137013006391808280684901229370623040181681605637613441) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1883164035879528452081137013006391808280684901229370623040181681605637613441 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (1883164035879528452081137013006391808280684901229370623040181681605637613441 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G033082F04AtanP3 * (q11EdgeS001G033082F04AtanDown ^ 2)) = q11EdgeS001G033082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082F04AtanDown ^ 2) 3 q11EdgeS001G033082F04AtanP3 q11EdgeS001G033082F04AtanP4 q11EdgeS001G033082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_0527fdfc7485da41 : q11EdgeS001G033082F04AtanP5 = N3.frac (12405383352641211817999998032516819131335137966611618990633389726008933051166883748426751400801) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS001G033082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082F04AtanP5_exact : (q11EdgeS001G033082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G033082F04AtanP5 := by
  have hBridge1 : q11EdgeS001G033082F04AtanP5 = N3.frac (12405383352641211817999998032516819131335137966611618990633389726008933051166883748426751400801) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_0527fdfc7485da41
  have hBridge2 : q11EdgeS001G033082F04AtanP4 = N3.frac (1883164035879528452081137013006391808280684901229370623040181681605637613441) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_d4c575714b1e26ab
  have hBridge3 : q11EdgeS001G033082F04AtanDown = N3.frac (2566616719) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2566616719 : Int) * (2566616719 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (6587521382250324961 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G033082F04AtanDown * q11EdgeS001G033082F04AtanDown) = N3.frac (6587521382250324961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082F04AtanDown ^ 2) = (q11EdgeS001G033082F04AtanDown * q11EdgeS001G033082F04AtanDown) := pow_two q11EdgeS001G033082F04AtanDown
  have hBridge10 : (q11EdgeS001G033082F04AtanDown ^ 2) = N3.frac (6587521382250324961) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1883164035879528452081137013006391808280684901229370623040181681605637613441 : Int) * (6587521382250324961 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (12405383352641211817999998032516819131335137966611618990633389726008933051166883748426751400801 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G033082F04AtanP4 * (q11EdgeS001G033082F04AtanDown ^ 2)) = N3.frac (12405383352641211817999998032516819131335137966611618990633389726008933051166883748426751400801) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12405383352641211817999998032516819131335137966611618990633389726008933051166883748426751400801 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (12405383352641211817999998032516819131335137966611618990633389726008933051166883748426751400801 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G033082F04AtanP4 * (q11EdgeS001G033082F04AtanDown ^ 2)) = q11EdgeS001G033082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082F04AtanDown ^ 2) 4 q11EdgeS001G033082F04AtanP4 q11EdgeS001G033082F04AtanP5 q11EdgeS001G033082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_6ace013ac57f55fa : q11EdgeS001G033082F04AtanP6 = N3.frac (81720728090536206129406040110496065907786737043869564479856385369200130646029333594754494892391499782744205693761) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS001G033082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082F04AtanP6_exact : (q11EdgeS001G033082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G033082F04AtanP6 := by
  have hBridge1 : q11EdgeS001G033082F04AtanP6 = N3.frac (81720728090536206129406040110496065907786737043869564479856385369200130646029333594754494892391499782744205693761) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_6ace013ac57f55fa
  have hBridge2 : q11EdgeS001G033082F04AtanP5 = N3.frac (12405383352641211817999998032516819131335137966611618990633389726008933051166883748426751400801) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_0527fdfc7485da41
  have hBridge3 : q11EdgeS001G033082F04AtanDown = N3.frac (2566616719) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2566616719 : Int) * (2566616719 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (6587521382250324961 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G033082F04AtanDown * q11EdgeS001G033082F04AtanDown) = N3.frac (6587521382250324961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082F04AtanDown ^ 2) = (q11EdgeS001G033082F04AtanDown * q11EdgeS001G033082F04AtanDown) := pow_two q11EdgeS001G033082F04AtanDown
  have hBridge10 : (q11EdgeS001G033082F04AtanDown ^ 2) = N3.frac (6587521382250324961) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12405383352641211817999998032516819131335137966611618990633389726008933051166883748426751400801 : Int) * (6587521382250324961 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (81720728090536206129406040110496065907786737043869564479856385369200130646029333594754494892391499782744205693761 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G033082F04AtanP5 * (q11EdgeS001G033082F04AtanDown ^ 2)) = N3.frac (81720728090536206129406040110496065907786737043869564479856385369200130646029333594754494892391499782744205693761) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (81720728090536206129406040110496065907786737043869564479856385369200130646029333594754494892391499782744205693761 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (81720728090536206129406040110496065907786737043869564479856385369200130646029333594754494892391499782744205693761 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G033082F04AtanP5 * (q11EdgeS001G033082F04AtanDown ^ 2)) = q11EdgeS001G033082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082F04AtanDown ^ 2) 5 q11EdgeS001G033082F04AtanP5 q11EdgeS001G033082F04AtanP6 q11EdgeS001G033082F04AtanP5_exact hBridge19
def q11EdgeS001G033082F04AtanSeries : QI := ⟨((5251401299258446836816445349043121129798482191478579746177021109129479265536525494161624710625244869054055951408042582146110010492435240688740590521 : Rat) / (45045 * 2 ^ 481)), ((5251401299514231605067083359103278268244542499454594672888811573819230313250417725594952482079831740650761278462043711777919788317388752429955292231 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS001G033082F04AtanShifted : QI := ⟨((5251401299258446836816445349043121129798482191478579746177021109129479265536525494161624710625244869054055951408042582146110010492435240688740590521 : Rat) / (45045 * 2 ^ 481)), ((5251401299514231605067083359103278268244542499454594672888811573819230313250417725594952482079831740650761278462043711777919788317388752429955292231 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS001G033082F04AtanPositive : QI := ⟨((8325895872988812765105550180250300218634690588855490752285488052596033773420406997231815076886931008310947142702069794560581436403298497310499126598476974811450389 : Rat) / (859165191650390625 * 2 ^ 481)), ((8325895872993691472412542322823656767689254126074277882434113359642031150865978886801985984311971258997209220246834334051104847561833331695884053248614597799506923 : Rat) / (859165191650390625 * 2 ^ 481))⟩
def q11EdgeS001G033082F04AtanValue : QI := ⟨((853289139407 : Rat) / 549755813888), ((53330571213 : Rat) / 34359738368)⟩
private theorem root158SharedFracBridge_915ad526ba80df5a : q11EdgeS001G033082F04AtanSeries.lo = N3.frac (5251401299258446836816445349043121129798482191478579746177021109129479265536525494161624710625244869054055951408042582146110010492435240688740590521) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G033082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cfafb6d1f7ac198e : q11EdgeS001G033082F04AtanSeries.hi = N3.frac (5251401299514231605067083359103278268244542499454594672888811573819230313250417725594952482079831740650761278462043711777919788317388752429955292231) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G033082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082F04AtanSeries_exact : atser q11EdgeS001G033082F04AtanRatio = q11EdgeS001G033082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G033082F04AtanRatio q11EdgeS001G033082F04AtanDown q11EdgeS001G033082F04AtanUp q11EdgeS001G033082F04AtanH0 q11EdgeS001G033082F04AtanP6 q11EdgeS001G033082F04AtanSeries
    q11EdgeS001G033082F04AtanDown_exact q11EdgeS001G033082F04AtanUp_exact q11EdgeS001G033082F04AtanH0_exact q11EdgeS001G033082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G033082F04AtanDown = N3.frac (2566616719) (137438953472) := rfl
  have hBridge5 : q11EdgeS001G033082F04AtanUp = N3.frac (20532933753) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G033082F04AtanH0 = N3.frac (8332036367770684083963504906371856880600788054632955084994806201044302087997200660857440862997516765687181757452197) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_86333a38672e6bbc
  have hBridge7 : q11EdgeS001G033082F04AtanP6 = N3.frac (81720728090536206129406040110496065907786737043869564479856385369200130646029333594754494892391499782744205693761) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_6ace013ac57f55fa
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (2566616719 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2566616719 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G033082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (2566616719 : Int) * (8332036367770684083963504906371856880600788054632955084994806201044302087997200660857440862997516765687181757452197 : Int) * (((3465 * 2 ^ 407 : Nat) : Int) : Int) = (21385143844836270527967931478532537500825169385596427929523735623765180998740224441354556594523214986295526222668611663481643 : Int) * 137438953472 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G033082F04AtanDown * q11EdgeS001G033082F04AtanH0) = N3.frac (21385143844836270527967931478532537500825169385596427929523735623765180998740224441354556594523214986295526222668611663481643) (((3465 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (2566616719 : Int) * (81720728090536206129406040110496065907786737043869564479856385369200130646029333594754494892391499782744205693761 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (209745787006023172326563820087183810142651351583252260649247937407496042973083158568725257291212129235876146033981976590159 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G033082F04AtanDown * q11EdgeS001G033082F04AtanP6) = N3.frac (209745787006023172326563820087183810142651351583252260649247937407496042973083158568725257291212129235876146033981976590159) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (209745787006023172326563820087183810142651351583252260649247937407496042973083158568725257291212129235876146033981976590159 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (209745787006023172326563820087183810142651351583252260649247937407496042973083158568725257291212129235876146033981976590159 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G033082F04AtanDown * q11EdgeS001G033082F04AtanP6) / (13 : Rat)) = N3.frac (209745787006023172326563820087183810142651351583252260649247937407496042973083158568725257291212129235876146033981976590159) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((21385143844836270527967931478532537500825169385596427929523735623765180998740224441354556594523214986295526222668611663481643 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (209745787006023172326563820087183810142651351583252260649247937407496042973083158568725257291212129235876146033981976590159 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (5251401299258446836816445349043121129798482191478579746177021109129479265536525494161624710625244869054055951408042582146110010492435240688740590521 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G033082F04AtanDown * q11EdgeS001G033082F04AtanH0) - ((q11EdgeS001G033082F04AtanDown * q11EdgeS001G033082F04AtanP6) / (13 : Rat))) = N3.frac (5251401299258446836816445349043121129798482191478579746177021109129479265536525494161624710625244869054055951408042582146110010492435240688740590521) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((21385143844836270527967931478532537500825169385596427929523735623765180998740224441354556594523214986295526222668611663481643 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (209745787006023172326563820087183810142651351583252260649247937407496042973083158568725257291212129235876146033981976590159 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (5251401299258446836817898887347072870382705278751783929981309682995951203702824782367858658203048335342937217441070682201714632184450735786510392391 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G033082F04AtanDown * q11EdgeS001G033082F04AtanH0) + ((q11EdgeS001G033082F04AtanDown * q11EdgeS001G033082F04AtanP6) / (13 : Rat))) = N3.frac (5251401299258446836817898887347072870382705278751783929981309682995951203702824782367858658203048335342937217441070682201714632184450735786510392391) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((20532933753 : Int) * 137438953472 - (2566616719 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS001G033082F04AtanUp - q11EdgeS001G033082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((5251401299258446836817898887347072870382705278751783929981309682995951203702824782367858658203048335342937217441070682201714632184450735786510392391 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 481 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (5251401299514231605067083359103278268244542499454594672888811573819230313250417725594952482079831740650761278462043711777919788317388752429955292231 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G033082F04AtanDown * q11EdgeS001G033082F04AtanH0) + ((q11EdgeS001G033082F04AtanDown * q11EdgeS001G033082F04AtanP6) / (13 : Rat))) + (q11EdgeS001G033082F04AtanUp - q11EdgeS001G033082F04AtanDown)) = N3.frac (5251401299514231605067083359103278268244542499454594672888811573819230313250417725594952482079831740650761278462043711777919788317388752429955292231) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G033082F04AtanSeries.lo = N3.frac (5251401299258446836816445349043121129798482191478579746177021109129479265536525494161624710625244869054055951408042582146110010492435240688740590521) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_915ad526ba80df5a
  have hBridge52 : q11EdgeS001G033082F04AtanSeries.hi = N3.frac (5251401299514231605067083359103278268244542499454594672888811573819230313250417725594952482079831740650761278462043711777919788317388752429955292231) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_cfafb6d1f7ac198e
  have hInt53 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (5251401299258446836816445349043121129798482191478579746177021109129479265536525494161624710625244869054055951408042582146110010492435240688740590521 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (5251401299258446836816445349043121129798482191478579746177021109129479265536525494161624710625244869054055951408042582146110010492435240688740590521 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G033082F04AtanDown * q11EdgeS001G033082F04AtanH0) - ((q11EdgeS001G033082F04AtanDown * q11EdgeS001G033082F04AtanP6) / (13 : Rat))) = q11EdgeS001G033082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (5251401299514231605067083359103278268244542499454594672888811573819230313250417725594952482079831740650761278462043711777919788317388752429955292231 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (5251401299514231605067083359103278268244542499454594672888811573819230313250417725594952482079831740650761278462043711777919788317388752429955292231 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G033082F04AtanDown * q11EdgeS001G033082F04AtanH0) + ((q11EdgeS001G033082F04AtanDown * q11EdgeS001G033082F04AtanP6) / (13 : Rat))) + (q11EdgeS001G033082F04AtanUp - q11EdgeS001G033082F04AtanDown)) = q11EdgeS001G033082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_666c9e0f49f8e6c8 : q11EdgeS001G033082F04AtanShifted.lo = N3.frac (5251401299258446836816445349043121129798482191478579746177021109129479265536525494161624710625244869054055951408042582146110010492435240688740590521) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G033082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f83dc1067a737ba6 : q11EdgeS001G033082F04AtanShifted.hi = N3.frac (5251401299514231605067083359103278268244542499454594672888811573819230313250417725594952482079831740650761278462043711777919788317388752429955292231) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G033082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082F04AtanShifted_exact : atanS q11EdgeS001G033082F04AtanReduced = q11EdgeS001G033082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G033082F04AtanReduced q11EdgeS001G033082F04AtanRatio q11EdgeS001G033082F04AtanIndex q11EdgeS001G033082F04AtanSeries q11EdgeS001G033082F04AtanShifted
    q11EdgeS001G033082F04AtanIndex_exact q11EdgeS001G033082F04AtanRatio_exact q11EdgeS001G033082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G033082F04AtanSeries.lo = N3.frac (5251401299258446836816445349043121129798482191478579746177021109129479265536525494161624710625244869054055951408042582146110010492435240688740590521) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_915ad526ba80df5a
  have hBridge5 : q11EdgeS001G033082F04AtanSeries.hi = N3.frac (5251401299514231605067083359103278268244542499454594672888811573819230313250417725594952482079831740650761278462043711777919788317388752429955292231) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_cfafb6d1f7ac198e
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (5251401299258446836816445349043121129798482191478579746177021109129479265536525494161624710625244869054055951408042582146110010492435240688740590521 : Int) * 1) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (5251401299258446836816445349043121129798482191478579746177021109129479265536525494161624710625244869054055951408042582146110010492435240688740590521 : Int) * 1 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G033082F04AtanSeries.lo) = N3.frac (5251401299258446836816445349043121129798482191478579746177021109129479265536525494161624710625244869054055951408042582146110010492435240688740590521) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (5251401299514231605067083359103278268244542499454594672888811573819230313250417725594952482079831740650761278462043711777919788317388752429955292231 : Int) * 1) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (5251401299514231605067083359103278268244542499454594672888811573819230313250417725594952482079831740650761278462043711777919788317388752429955292231 : Int) * 1 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G033082F04AtanSeries.hi) = N3.frac (5251401299514231605067083359103278268244542499454594672888811573819230313250417725594952482079831740650761278462043711777919788317388752429955292231) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G033082F04AtanShifted.lo = N3.frac (5251401299258446836816445349043121129798482191478579746177021109129479265536525494161624710625244869054055951408042582146110010492435240688740590521) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_666c9e0f49f8e6c8
  have hBridge17 : q11EdgeS001G033082F04AtanShifted.hi = N3.frac (5251401299514231605067083359103278268244542499454594672888811573819230313250417725594952482079831740650761278462043711777919788317388752429955292231) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_f83dc1067a737ba6
  have hInt18 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (5251401299258446836816445349043121129798482191478579746177021109129479265536525494161624710625244869054055951408042582146110010492435240688740590521 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (5251401299258446836816445349043121129798482191478579746177021109129479265536525494161624710625244869054055951408042582146110010492435240688740590521 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G033082F04AtanSeries.lo) = q11EdgeS001G033082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (5251401299514231605067083359103278268244542499454594672888811573819230313250417725594952482079831740650761278462043711777919788317388752429955292231 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (5251401299514231605067083359103278268244542499454594672888811573819230313250417725594952482079831740650761278462043711777919788317388752429955292231 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G033082F04AtanSeries.hi) = q11EdgeS001G033082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G033082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_77432d10c0eda7a6 : q11EdgeS001G033082F04AtanPositive.lo = N3.frac (8325895872988812765105550180250300218634690588855490752285488052596033773420406997231815076886931008310947142702069794560581436403298497310499126598476974811450389) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G033082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9007f0931e00436d : q11EdgeS001G033082F04AtanPositive.hi = N3.frac (8325895872993691472412542322823656767689254126074277882434113359642031150865978886801985984311971258997209220246834334051104847561833331695884053248614597799506923) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G033082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082F04AtanPositive_exact : atanP q11EdgeS001G033082F04AtanMagnitude = q11EdgeS001G033082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G033082F04AtanMagnitude q11EdgeS001G033082F04AtanReduced q11EdgeS001G033082F04AtanShifted q11EdgeS001G033082F04AtanPositive
    q11EdgeS001G033082F04AtanReduced_exact q11EdgeS001G033082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G033082F04AtanMagnitude = N3.frac (34601265127041437610829) (646164594050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (646164594050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 646164594049999999999 rfl
  have hInt7 : (1 : Int) * 646164594050000000000 < (34601265127041437610829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33955100532991437610828 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G033082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G033082F04AtanShifted.lo = N3.frac (5251401299258446836816445349043121129798482191478579746177021109129479265536525494161624710625244869054055951408042582146110010492435240688740590521) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_666c9e0f49f8e6c8
  have hBridge24 : q11EdgeS001G033082F04AtanShifted.hi = N3.frac (5251401299514231605067083359103278268244542499454594672888811573819230313250417725594952482079831740650761278462043711777919788317388752429955292231) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_f83dc1067a737ba6
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) - (5251401299514231605067083359103278268244542499454594672888811573819230313250417725594952482079831740650761278462043711777919788317388752429955292231 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (8325895872988812765105550180250300218634690588855490752285488052596033773420406997231815076886931008310947142702069794560581436403298497310499126598476974811450389 : Int) * 100000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G033082F04AtanShifted.hi) = N3.frac (8325895872988812765105550180250300218634690588855490752285488052596033773420406997231815076886931008310947142702069794560581436403298497310499126598476974811450389) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) - (5251401299258446836816445349043121129798482191478579746177021109129479265536525494161624710625244869054055951408042582146110010492435240688740590521 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (8325895872993691472412542322823656767689254126074277882434113359642031150865978886801985984311971258997209220246834334051104847561833331695884053248614597799506923 : Int) * 200000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G033082F04AtanShifted.lo) = N3.frac (8325895872993691472412542322823656767689254126074277882434113359642031150865978886801985984311971258997209220246834334051104847561833331695884053248614597799506923) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G033082F04AtanPositive.lo = N3.frac (8325895872988812765105550180250300218634690588855490752285488052596033773420406997231815076886931008310947142702069794560581436403298497310499126598476974811450389) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_77432d10c0eda7a6
  have hBridge46 : q11EdgeS001G033082F04AtanPositive.hi = N3.frac (8325895872993691472412542322823656767689254126074277882434113359642031150865978886801985984311971258997209220246834334051104847561833331695884053248614597799506923) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_9007f0931e00436d
  have hInt47 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (8325895872988812765105550180250300218634690588855490752285488052596033773420406997231815076886931008310947142702069794560581436403298497310499126598476974811450389 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (8325895872988812765105550180250300218634690588855490752285488052596033773420406997231815076886931008310947142702069794560581436403298497310499126598476974811450389 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G033082F04AtanShifted.hi) = q11EdgeS001G033082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (8325895872993691472412542322823656767689254126074277882434113359642031150865978886801985984311971258997209220246834334051104847561833331695884053248614597799506923 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (8325895872993691472412542322823656767689254126074277882434113359642031150865978886801985984311971258997209220246834334051104847561833331695884053248614597799506923 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G033082F04AtanShifted.lo) = q11EdgeS001G033082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G033082F04AtanValue_exact : atanI q11EdgeS001G033082F04AtanArgument = q11EdgeS001G033082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G033082F04AtanArgument q11EdgeS001G033082F04AtanMagnitude q11EdgeS001G033082F04AtanPositive q11EdgeS001G033082F04AtanValue
    q11EdgeS001G033082F04AtanMagnitude_exact q11EdgeS001G033082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G033082F04AtanArgument = N3.frac (34601265127041437610829) (646164594050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (646164594050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 646164594049999999999 rfl
  have hInt7 : (0 : Int) * 646164594050000000000 ≤ (34601265127041437610829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34601265127041437610829 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G033082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G033082F04AtanPositive.lo = N3.frac (8325895872988812765105550180250300218634690588855490752285488052596033773420406997231815076886931008310947142702069794560581436403298497310499126598476974811450389) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_77432d10c0eda7a6
  have hBridge10 : q11EdgeS001G033082F04AtanPositive.hi = N3.frac (8325895872993691472412542322823656767689254126074277882434113359642031150865978886801985984311971258997209220246834334051104847561833331695884053248614597799506923) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_9007f0931e00436d
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1706578278814 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) ≤ (8325895872988812765105550180250300218634690588855490752285488052596033773420406997231815076886931008310947142702069794560581436403298497310499126598476974811450389 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4713446224115858583515566595852434709697395766763282428187718046819553242758893444748081497639489332795736419599707465772927312438181103586081337393967892858404864 rfl
  have hInt13 : (8325895872988812765105550180250300218634690588855490752285488052596033773420406997231815076886931008310947142702069794560581436403298497310499126598476974811450389 : Int) * 1099511627776 < ((1706578278814 : Int)+1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 650749158917278549609130029515041801016013784336251625250496264639983117986969224560359222441649119386819889618270490172104962360156482306475462606032107141595135 rfl
  have hBridge14 : (rdn q11EdgeS001G033082F04AtanPositive.lo) = N3.frac (1706578278814) 1099511627776 := root129_rdn_cert (1706578278814 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1706578278816 : Int)-1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) < (8325895872993691472412542322823656767689254126074277882434113359642031150865978886801985984311971258997209220246834334051104847561833331695884053248614597799506923 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4713446253636317477663998709498106847628983533818324533601882315967834026539762172864651511929468842796776432250159038984652787913000723120705243411404597911093247 rfl
  have hInt17 : (8325895872993691472412542322823656767689254126074277882434113359642031150865978886801985984311971258997209220246834334051104847561833331695884053248614597799506923 : Int) * 1099511627776 ≤ (1706578278816 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 650749129396819655460697915869369663084426017281209519836331995491702334206100496443789208151669609385779876967818916960379486885336862771851556588595402088906752 rfl
  have hBridge18 : (rup q11EdgeS001G033082F04AtanPositive.hi) = N3.frac (1706578278816) 1099511627776 := root129_rup_cert (1706578278816 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G033082F04AtanValue.lo = N3.frac (853289139407) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G033082F04AtanValue.hi = N3.frac (53330571213) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1706578278814 : Int) * 549755813888 = (853289139407 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G033082F04AtanPositive.lo) = q11EdgeS001G033082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1706578278816 : Int) * 34359738368 = (53330571213 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G033082F04AtanPositive.hi) = q11EdgeS001G033082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G033082F04 : EV := ⟨⟨((7284632074977 : Rat) / 1099511627776), ((1821158018805 : Rat) / 274877906944)⟩, ⟨((2123648417077 : Rat) / 1099511627776), ((265456052139 : Rat) / 137438953472)⟩, ⟨((853289139407 : Rat) / 549755813888), ((53330571213 : Rat) / 34359738368)⟩⟩
theorem q11EdgeS001G033082F04AtU_exact : edge q11EdgeS001G033082F04U q11EdgeS001G033082Y = q11EdgeS001G033082F04 := by
  refine q11Edge082_exact q11EdgeS001G033082F04U q11EdgeS001G033082Y q11EdgeS001G033082F04LogArgument q11EdgeS001G033082F04AtanArgument q11EdgeS001G033082F04LogValue q11EdgeS001G033082F04AtanValue q11EdgeS001G033082F04
    q11EdgeS001G033082F04LogArgument_exact q11EdgeS001G033082F04AtanArgument_exact q11EdgeS001G033082F04LogValue_exact q11EdgeS001G033082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G033082F04U = N3.frac (34601265127041437610829) (5015923749837104605000) := rfl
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
  have hInt18 : (0 : Int) * 5015923749837104605000 ≤ (34601265127041437610829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34601265127041437610829 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G033082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1003184749967420921 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1003184749967420920 rfl
  have hInt22 : (0 : Int) * 1003184749967420921 ≤ (129232918810000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 129232918810000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G033082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G033082F04LogValue.lo = N3.frac (2123648417077) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G033082F04LogValue.hi = N3.frac (265456052139) (68719476736) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2123648417077 : Int) * (1099511627776 : Int) = (2123648417077 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082F04LogValue.lo) = N3.frac (2123648417077) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (265456052139 : Int) * (137438953472 : Int) = (265456052139 : Int) * 2 * 68719476736 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082F04LogValue.hi) = N3.frac (265456052139) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G033082F04AtanValue.lo = N3.frac (853289139407) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G033082F04AtanValue.hi = N3.frac (53330571213) (34359738368) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2123648417077 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1024136789301 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082F04LogValue.lo) - (1 : Rat)) = N3.frac (1024136789301) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5015923749837104605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5515066486983692699086335508480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (34601265127041437610829 : Int) * (1024136789301 : Int) * (5515066486983692699086335508480000 : Int) = (35436428572960875787937716408940529 : Int) * 5015923749837104605000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G033082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082F04LogValue.lo) - (1 : Rat))) = N3.frac (35436428572960875787937716408940529) (5515066486983692699086335508480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1003184749967420921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4308645692956009921161199616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (129232918810000000 : Int) * (853289139407 : Int) * (4308645692956009921161199616 : Int) = (861508172456559394888046875 : Int) * 1003184749967420921 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G033082Y * q11EdgeS001G033082F04AtanValue.lo) = N3.frac (861508172456559394888046875) (4308645692956009921161199616) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5515066486983692699086335508480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4308645692956009921161199616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5515066486983692699086335508480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((35436428572960875787937716408940529 : Int) * 4308645692956009921161199616 + (861508172456559394888046875 : Int) * 5515066486983692699086335508480000) * (5515066486983692699086335508480000 : Int) = (36539159033705271813394416408940529 : Int) * 5515066486983692699086335508480000 * 4308645692956009921161199616 := rfl
  have hBridge57 : ((q11EdgeS001G033082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G033082Y * q11EdgeS001G033082F04AtanValue.lo)) = N3.frac (36539159033705271813394416408940529) (5515066486983692699086335508480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((265456052139 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (128017098667 : Int) * 137438953472 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082F04LogValue.hi) - (1 : Rat)) = N3.frac (128017098667) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5015923749837104605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (689383310872961587385791938560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (34601265127041437610829 : Int) * (128017098667 : Int) * (689383310872961587385791938560000 : Int) = (4429553571771490008423020840664943 : Int) * 5015923749837104605000 * 137438953472 := rfl
  have hBridge67 : (q11EdgeS001G033082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082F04LogValue.hi) - (1 : Rat))) = N3.frac (4429553571771490008423020840664943) (689383310872961587385791938560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1003184749967420921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (269290355809750620072574976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (129232918810000000 : Int) * (53330571213 : Int) * (269290355809750620072574976 : Int) = (53844260778598064191640625 : Int) * 1003184749967420921 * 34359738368 := rfl
  have hBridge72 : (q11EdgeS001G033082Y * q11EdgeS001G033082F04AtanValue.hi) = N3.frac (53844260778598064191640625) (269290355809750620072574976) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (689383310872961587385791938560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (269290355809750620072574976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (689383310872961587385791938560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((4429553571771490008423020840664943 : Int) * 269290355809750620072574976 + (53844260778598064191640625 : Int) * 689383310872961587385791938560000) * (689383310872961587385791938560000 : Int) = (4567394879364701052753620840664943 : Int) * 689383310872961587385791938560000 * 269290355809750620072574976 := rfl
  have hBridge77 : ((q11EdgeS001G033082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G033082Y * q11EdgeS001G033082F04AtanValue.hi)) = N3.frac (4567394879364701052753620840664943) (689383310872961587385791938560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5515066486983692699086335508480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7284632074977 : Int) * 5515066486983692699086335508480000 ≤ (36539159033705271813394416408940529 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3287351670808198497908741063573504 rfl
  have hInt80 : (36539159033705271813394416408940529 : Int) * 1099511627776 < ((7284632074977 : Int)+1) * 5515066486983692699086335508480000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2227714816175494201177594444906495 rfl
  have hBridge81 : (rdn ((q11EdgeS001G033082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G033082Y * q11EdgeS001G033082F04AtanValue.lo))) = N3.frac (7284632074977) 1099511627776 := root129_rdn_cert (7284632074977 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (689383310872961587385791938560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7284632075220 : Int)-1) * 689383310872961587385791938560000 < (4567394879364701052753620840664943 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 202432474120555049335265603616767 rfl
  have hInt84 : (4567394879364701052753620840664943 : Int) * 1099511627776 ≤ (7284632075220 : Int) * 689383310872961587385791938560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 486950836752406538050526334943232 rfl
  have hBridge85 : (rup ((q11EdgeS001G033082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G033082Y * q11EdgeS001G033082F04AtanValue.hi))) = N3.frac (7284632075220) 1099511627776 := root129_rup_cert (7284632075220 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G033082F04.g.lo = N3.frac (7284632074977) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7284632074977 : Int) * 1099511627776 = (7284632074977 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G033082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G033082Y * q11EdgeS001G033082F04AtanValue.lo))) = q11EdgeS001G033082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G033082F04.g.hi = N3.frac (1821158018805) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7284632075220 : Int) * 274877906944 = (1821158018805 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G033082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G033082Y * q11EdgeS001G033082F04AtanValue.hi))) = q11EdgeS001G033082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G033082F04.l.lo = N3.frac (2123648417077) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2123648417077 : Int) * 1099511627776 = (2123648417077 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082F04LogValue.lo) = q11EdgeS001G033082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G033082F04.l.hi = N3.frac (265456052139) (137438953472) := rfl
  have hInt102 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (265456052139 : Int) * 137438953472 = (265456052139 : Int) * 137438953472 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082F04LogValue.hi) = q11EdgeS001G033082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G033082F04.a.lo = N3.frac (853289139407) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (853289139407 : Int) * 549755813888 = (853289139407 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G033082F04AtanValue.lo = q11EdgeS001G033082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G033082F04.a.hi = N3.frac (53330571213) (34359738368) := rfl
  have hInt112 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (53330571213 : Int) * 34359738368 = (53330571213 : Int) * 34359738368 := rfl
  have hBridge115 : q11EdgeS001G033082F04AtanValue.hi = q11EdgeS001G033082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G033082F04_exact : edge (q11EdgeS001G033082X + frequencyEdge 4) q11EdgeS001G033082Y = q11EdgeS001G033082F04 := by
  rw [q11EdgeS001G033082F04U_exact]
  exact q11EdgeS001G033082F04AtU_exact

end Li2Lean.P0.Q11Data
end
